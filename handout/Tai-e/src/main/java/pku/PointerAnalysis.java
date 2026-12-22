package pku;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.function.IntConsumer;
import pascal.taie.World;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.FieldRef;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

/**
 * Flow-insensitive, precisely field-sensitive Andersen pointer analysis with
 * interprocedural support (A3 + A4).
 *
 * <p>Methods are cloned by their two most recent call sites; local variables are
 * therefore keyed by (context, IR variable). Objects are allocation sites and
 * are global (not cloned): instance fields, static fields and smashed array
 * elements live in one global namespace, so writes performed in any clone are
 * visible everywhere. Instance call targets are resolved with CHA over the
 * application class hierarchy; static and special (constructor / super) calls
 * are resolved directly.
 *
 * <p>Complex field/array constraints are instantiated lazily as objects flow
 * into their base variable, and all propagation is differential, so cycles in
 * the object graph terminate.
 */
public final class PointerAnalysis {

    /** The two most recent call sites; -1 stands for bottom. */
    private record Ctx(int older, int newer) {}

    private static final Ctx ROOT = new Ctx(-1, -1);

    private interface Loc {}

    private record VarLoc(Ctx ctx, Var var) implements Loc {}

    private record FieldLoc(int obj, String field) implements Loc {}

    private record StaticLoc(String field) implements Loc {}

    private record ArrayLoc(int obj) implements Loc {}

    private record Clone(JMethod method, Ctx ctx) {}

    private final Map<Loc, Set<Integer>> pts = new HashMap<>();
    private final Map<Loc, List<Loc>> edges = new HashMap<>();
    private final Map<Loc, List<IntConsumer>> onNew = new HashMap<>();
    private final Map<Integer, Set<Loc>> queries = new TreeMap<>();
    private final Set<Integer> allocIds = new HashSet<>();
    private final Map<Invoke, Integer> callSites = new IdentityHashMap<>();
    private final Map<JMethod, List<Var>> returnVars = new IdentityHashMap<>();
    private final Set<Clone> processed = new HashSet<>();
    private final ArrayDeque<Clone> worklist = new ArrayDeque<>();
    private List<JClass> appClasses = List.of();
    private int nextSite;
    private int synthetic = -1;

    public CourseResult solve() {
        CourseResult result = new CourseResult();
        JMethod main = World.get().getMainMethod();
        if (main == null || main.getIR() == null) {
            return result;
        }
        appClasses = World.get().getClassHierarchy().applicationClasses().toList();
        // A query may sit in a callee that has not been reached yet; register
        // every marker id up front so the answer file always has a row for it.
        scanMarkers();
        enqueue(main, ROOT);
        while (!worklist.isEmpty()) {
            Clone clone = worklist.poll();
            if (processed.add(clone)) {
                build(clone);
            }
        }
        queries.forEach((id, locs) -> {
            Set<Integer> answer = new TreeSet<>();
            for (Loc loc : locs) {
                for (int obj : pts.getOrDefault(loc, Set.of())) {
                    if (allocIds.contains(obj)) {
                        answer.add(obj);
                    }
                }
            }
            result.pointsTo(id, answer);
        });
        return result;
    }

    /** Registers all alloc/test ids, including those in library helper methods. */
    private void scanMarkers() {
        for (JClass cls : appClasses) {
            for (JMethod method : cls.getDeclaredMethods()) {
                if (method.isAbstract() || method.isNative()) {
                    continue;
                }
                IR ir;
                try {
                    ir = method.getIR();
                } catch (RuntimeException e) {
                    continue;
                }
                for (Stmt stmt : ir) {
                    if (!(stmt instanceof Invoke call) || !isBenchmark(call.getMethodRef())) {
                        continue;
                    }
                    if (call.getInvokeExp().getArgCount() == 0) {
                        continue;
                    }
                    int value = id(call.getInvokeExp().getArg(0));
                    if (value < 0) {
                        continue;
                    }
                    String name = call.getMethodRef().getName();
                    if (name.equals("alloc")) {
                        allocIds.add(value);
                    } else if (name.equals("test")) {
                        queries.computeIfAbsent(value, k -> new LinkedHashSet<>());
                    }
                }
            }
        }
    }

    private void enqueue(JMethod method, Ctx ctx) {
        if (!method.isApplication() || method.isAbstract() || method.isNative()
                || method.getDeclaringClass().isPhantom()) {
            return;
        }
        worklist.add(new Clone(method, ctx));
    }

    /** Builds the inclusion constraints of a single (method, context) clone. */
    private void build(Clone clone) {
        Ctx ctx = clone.ctx();
        IR ir = clone.method().getIR();
        int pending = -1;
        for (Stmt stmt : ir) {
            if (stmt instanceof Invoke call) {
                MethodRef ref = call.getMethodRef();
                if (isBenchmark(ref)) {
                    if (call.getInvokeExp().getArgCount() < 1) {
                        continue;
                    }
                    int value = id(call.getInvokeExp().getArg(0));
                    if (value < 0) {
                        continue;
                    }
                    if (ref.getName().equals("alloc")) {
                        pending = value;
                        allocIds.add(value);
                    } else if (ref.getName().equals("test")
                            && call.getInvokeExp().getArgCount() >= 2) {
                        queries.computeIfAbsent(value, k -> new LinkedHashSet<>())
                                .add(var(ctx, call.getInvokeExp().getArg(1)));
                    }
                    continue;
                }
                handleCall(clone, call);
                continue;
            }
            if (stmt instanceof New allocation) {
                int obj = pending >= 0 ? pending : synthetic--;
                pending = -1;
                addTo(var(ctx, allocation.getLValue()), obj);
                continue;
            }
            if (stmt instanceof Copy copy) {
                addEdge(var(ctx, copy.getRValue()), var(ctx, copy.getLValue()));
            } else if (stmt instanceof Cast cast) {
                addEdge(var(ctx, cast.getRValue().getValue()), var(ctx, cast.getLValue()));
            } else if (stmt instanceof LoadField load) {
                Var lv = load.getLValue();
                if (load.getFieldAccess() instanceof InstanceFieldAccess ifa) {
                    String field = fieldKey(ifa.getFieldRef());
                    onNew(var(ctx, ifa.getBase()),
                            h -> addEdge(new FieldLoc(h, field), var(ctx, lv)));
                } else {
                    addEdge(new StaticLoc(fieldKey(load.getFieldAccess().getFieldRef())),
                            var(ctx, lv));
                }
            } else if (stmt instanceof StoreField store) {
                Var rv = store.getRValue();
                if (store.getFieldAccess() instanceof InstanceFieldAccess ifa) {
                    String field = fieldKey(ifa.getFieldRef());
                    onNew(var(ctx, ifa.getBase()),
                            h -> addEdge(var(ctx, rv), new FieldLoc(h, field)));
                } else {
                    addEdge(var(ctx, rv),
                            new StaticLoc(fieldKey(store.getFieldAccess().getFieldRef())));
                }
            } else if (stmt instanceof LoadArray load) {
                Var lv = load.getLValue();
                onNew(var(ctx, load.getArrayAccess().getBase()),
                        h -> addEdge(new ArrayLoc(h), var(ctx, lv)));
            } else if (stmt instanceof StoreArray store) {
                Var rv = store.getRValue();
                onNew(var(ctx, store.getArrayAccess().getBase()),
                        h -> addEdge(var(ctx, rv), new ArrayLoc(h)));
            }
        }
    }

    /** Connects actuals/this/returns of one call site to every CHA target clone. */
    private void handleCall(Clone caller, Invoke call) {
        int site = callSites.computeIfAbsent(call, k -> nextSite++);
        Ctx calleeCtx = new Ctx(caller.ctx().newer(), site);
        Var result = call.getResult();
        List<Var> args = call.getInvokeExp().getArgs();
        for (JMethod target : targets(call)) {
            IR tir = target.getIR();
            enqueue(target, calleeCtx);
            List<Var> params = tir.getParams();
            for (int i = 0; i < Math.min(params.size(), args.size()); i++) {
                addEdge(var(caller.ctx(), args.get(i)), var(calleeCtx, params.get(i)));
            }
            if (call.getInvokeExp() instanceof InvokeInstanceExp instance
                    && tir.getThis() != null) {
                addEdge(var(caller.ctx(), instance.getBase()),
                        var(calleeCtx, tir.getThis()));
            }
            if (result != null) {
                for (Var returned : returns(target)) {
                    addEdge(var(calleeCtx, returned), var(caller.ctx(), result));
                }
            }
        }
    }

    /**
     * Class hierarchy analysis: for a class receiver take it and all its
     * non-abstract subclasses, for an interface take every (direct or indirect)
     * implementor; then look up the full subsignature, walking up superclasses
     * until the first implementation. Static and special calls are exact.
     */
    private List<JMethod> targets(Invoke call) {
        MethodRef ref = call.getMethodRef();
        JClass decl = ref.getDeclaringClass();
        Subsignature sub = ref.getSubsignature();
        if (call.isStatic() || call.isSpecial()) {
            JMethod exact = lookup(decl, sub, ref.getName());
            return exact != null && exact.isApplication() ? List.of(exact) : List.of();
        }
        Set<JMethod> found = new LinkedHashSet<>();
        for (JClass cls : appClasses) {
            if (cls.isInterface() || cls.isAbstract() || cls.isPhantom()) {
                continue;
            }
            boolean candidate = decl.isInterface()
                    ? implementsInterface(cls, decl)
                    : isSubclassOf(cls, decl);
            if (!candidate) {
                continue;
            }
            JMethod method = lookup(cls, sub, ref.getName());
            if (method != null && method.isApplication()
                    && !method.isAbstract() && !method.isNative()) {
                found.add(method);
            }
        }
        return new ArrayList<>(found);
    }

    private static JMethod lookup(JClass start, Subsignature sub, String name) {
        boolean exactOnly = name.startsWith("<"); // constructors are not inherited
        for (JClass cls = start; cls != null; cls = cls.getSuperClass()) {
            JMethod method = cls.getDeclaredMethod(sub);
            if (method != null && !method.isAbstract() && !method.isNative()) {
                return method;
            }
            if (exactOnly) {
                break;
            }
        }
        return null;
    }

    private static boolean implementsInterface(JClass cls, JClass iface) {
        for (JClass c = cls; c != null; c = c.getSuperClass()) {
            if (hasInterface(c.getInterfaces(), iface, new HashSet<>())) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasInterface(Collection<JClass> ifaces, JClass target,
                                        Set<String> seen) {
        for (JClass i : ifaces) {
            if (!seen.add(i.getName())) {
                continue;
            }
            if (i.getName().equals(target.getName())
                    || hasInterface(i.getInterfaces(), target, seen)) {
                return true;
            }
        }
        return false;
    }

    private static boolean isSubclassOf(JClass cls, JClass base) {
        for (JClass c = cls; c != null; c = c.getSuperClass()) {
            if (c.getName().equals(base.getName())) {
                return true;
            }
        }
        return false;
    }

    /** All variables returned by any return statement of a method. */
    private List<Var> returns(JMethod method) {
        return returnVars.computeIfAbsent(method, m -> {
            List<Var> vars = new ArrayList<>();
            Set<Var> seen = Collections.newSetFromMap(new IdentityHashMap<>());
            for (Stmt stmt : m.getIR()) {
                if (stmt instanceof Return ret && ret.getValue() != null
                        && seen.add(ret.getValue())) {
                    vars.add(ret.getValue());
                }
            }
            return vars;
        });
    }

    /**
     * Field references carry the static type of the receiver (e.g. T.p vs R.p),
     * so normalize them to the field that actually declares the member.
     */
    private static String fieldKey(FieldRef ref) {
        JField field = ref.resolveNullable();
        return field == null ? ref.toString() : field.getSignature();
    }

    private static VarLoc var(Ctx ctx, Var v) {
        return new VarLoc(ctx, v);
    }

    private static boolean isBenchmark(MethodRef ref) {
        return ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark");
    }

    private static int id(Var arg) {
        return arg != null && arg.isConst()
                && arg.getConstValue() instanceof IntLiteral literal
                ? literal.getValue() : -1;
    }

    private Set<Integer> ptsOf(Loc loc) {
        return pts.computeIfAbsent(loc, k -> new LinkedHashSet<>());
    }

    private void addTo(Loc loc, int obj) {
        if (!ptsOf(loc).add(obj)) {
            return;
        }
        for (Loc dst : new ArrayList<>(edges.getOrDefault(loc, List.of()))) {
            addTo(dst, obj);
        }
        for (IntConsumer action : new ArrayList<>(onNew.getOrDefault(loc, List.of()))) {
            action.accept(obj);
        }
    }

    private void addEdge(Loc src, Loc dst) {
        edges.computeIfAbsent(src, k -> new ArrayList<>()).add(dst);
        for (int obj : new ArrayList<>(ptsOf(src))) {
            addTo(dst, obj);
        }
    }

    private void onNew(Loc loc, IntConsumer action) {
        onNew.computeIfAbsent(loc, k -> new ArrayList<>()).add(action);
        for (int obj : new ArrayList<>(ptsOf(loc))) {
            action.accept(obj);
        }
    }
}
