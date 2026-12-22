package pku;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import pascal.taie.World;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.ArrayAccess;
import pascal.taie.ir.exp.ArrayLengthExp;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.Exp;
import pascal.taie.ir.exp.Exps;
import pascal.taie.ir.exp.FieldAccess;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.NegExp;
import pascal.taie.ir.exp.NewInstance;
import pascal.taie.ir.exp.NewMultiArray;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.FieldRef;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ClassType;

/**
 * A5: a combined sign / pointer analysis.
 *
 * <p>A single monotone interprocedural fixpoint carries, for every program
 * point, both the sign of every int location and the points-to set of every
 * reference location.  Locations are either local variables (scoped to one
 * method clone) or heap slots: {@code (object, field)}, static fields and
 * array elements.  Array elements are split into the first slot {@code a0}
 * and the remaining slots {@code a>0}; an access selects its slots from the
 * sign of the index at that very program point.
 *
 * <p>The two analyses therefore feed each other automatically: sign values
 * decide which CFG edges are feasible (condition compression) and which
 * array slots an access touches, while points-to sets decide which objects'
 * int fields a load merges and which objects a store updates.  Methods are
 * cloned by their most recent call sites; a callee receives a copy of the
 * caller's heap at the call and returns its own heap/return value to the
 * caller.  Strong updates are used for locals and for must-alias heap slots,
 * which also implements the "definitely overwritten before the read" rule
 * for the default zero of int fields.
 *
 * <p>Instance calls are dispatched on the receiver's points-to set (precise
 * CFA); class hierarchy analysis is only a fallback while the receiver is
 * still unknown.  Constructors are ordinary special calls, so {@code <init>}
 * writes to {@code this} are handled by the same rules.
 */
public final class CombinedAnalysis {

    private static final int CONTEXT_LIMIT = 3;
    private static final String BENCHMARK = "benchmark.internal.Benchmark";

    private interface Loc {}

    /** A local variable of one method clone. */
    private record VarLoc(Var var) implements Loc {}

    /** An instance field of one abstract object. */
    private record FieldLoc(int obj, String field) implements Loc {}

    /** A static field (globally shared). */
    private record StaticLoc(String field) implements Loc {}

    /** An array element slot: {@code first} is a[0], otherwise a[>0]. */
    private record ArrayLoc(int obj, boolean first) implements Loc {}

    private record Key(JMethod method, List<Stmt> sites) {}

    private record InnerKey(int obj, boolean first, int dims) {}

    private static boolean isHeap(Loc loc) {
        return !(loc instanceof VarLoc);
    }

    private static Sign intValue(State state, Loc loc) {
        return state.ints.getOrDefault(loc, isHeap(loc) ? Sign.ZERO : Sign.BOTTOM);
    }

    private static Set<Integer> refsValue(State state, Loc loc) {
        return state.refs.getOrDefault(loc, Set.of());
    }

    /** An abstract state: signs of int locations and points-to sets of ref locations. */
    private static final class State {
        final Map<Loc, Sign> ints = new HashMap<>();
        final Map<Loc, Set<Integer>> refs = new HashMap<>();

        State copy() {
            State s = new State();
            s.ints.putAll(ints);
            for (Map.Entry<Loc, Set<Integer>> e : refs.entrySet()) {
                s.refs.put(e.getKey(), new LinkedHashSet<>(e.getValue()));
            }
            return s;
        }

        State heapOnly() {
            State s = new State();
            for (Map.Entry<Loc, Sign> e : ints.entrySet()) {
                if (isHeap(e.getKey())) {
                    s.ints.put(e.getKey(), e.getValue());
                }
            }
            for (Map.Entry<Loc, Set<Integer>> e : refs.entrySet()) {
                if (isHeap(e.getKey())) {
                    s.refs.put(e.getKey(), new LinkedHashSet<>(e.getValue()));
                }
            }
            return s;
        }

        /** Joins another path; a missing int heap location means its default zero. */
        boolean joinFrom(State other) {
            boolean modified = false;
            Set<Loc> intKeys = new HashSet<>(ints.keySet());
            intKeys.addAll(other.ints.keySet());
            for (Loc key : intKeys) {
                Sign before = intValue(this, key);
                Sign after = before.join(intValue(other, key));
                if (after != before) {
                    ints.put(key, after);
                    modified = true;
                }
            }
            Set<Loc> refKeys = new HashSet<>(refs.keySet());
            refKeys.addAll(other.refs.keySet());
            for (Loc key : refKeys) {
                Set<Integer> before = refsValue(this, key);
                Set<Integer> extra = refsValue(other, key);
                if (!before.containsAll(extra)) {
                    Set<Integer> merged = new LinkedHashSet<>(before);
                    merged.addAll(extra);
                    refs.put(key, merged);
                    modified = true;
                }
            }
            return modified;
        }

        boolean same(State other) {
            if (other == null) {
                return false;
            }
            return ints.equals(other.ints) && refs.equals(other.refs);
        }
    }

    /** A (method, call-string context) clone. */
    private static final class Instance {
        final JMethod method;
        final List<Stmt> context;
        final IR ir;
        State entry = new State();
        State[] inputs;
        Sign retInt = Sign.BOTTOM;
        Set<Integer> retRefs = new LinkedHashSet<>();
        State exitHeap;
        Map<Integer, Set<Instance>> targets = new HashMap<>();
        Map<Integer, Sign> signQueries = new TreeMap<>();
        Map<Integer, Set<Integer>> pointQueries = new TreeMap<>();

        Instance(JMethod method, List<Stmt> context) {
            this.method = method;
            this.context = context;
            this.ir = method.getIR();
        }
    }

    private final Map<Key, Instance> instances = new LinkedHashMap<>();
    private final List<Instance> order = new ArrayList<>();
    private final Map<Integer, String> queryKinds = new TreeMap<>();
    private final Set<Integer> allocIds = new TreeSet<>();
    private final Map<New, Integer> newIds = new IdentityHashMap<>();
    private final Map<Var, Integer> literalOfVar = new IdentityHashMap<>();
    private final Map<Integer, JClass> objClasses = new HashMap<>();
    private final Map<Integer, Integer> objDims = new HashMap<>();
    private final Map<InnerKey, Integer> innerIds = new HashMap<>();
    private final Map<Instance, List<State>> nextEntries = new LinkedHashMap<>();
    private List<JClass> appClasses = List.of();
    private int synthetic = -1;
    private boolean changed;
    private Instance main;

    public CourseResult solve() {
        CourseResult result = new CourseResult();
        JMethod mainMethod = World.get().getMainMethod();
        if (mainMethod == null || mainMethod.getIR() == null) {
            return result;
        }
        appClasses = World.get().getClassHierarchy().applicationClasses().toList();
        scanLiterals();
        scanMarkers();
        main = obtain(mainMethod, List.of());

        while (true) {
            changed = false;
            nextEntries.clear();
            List<Instance> snapshot = new ArrayList<>(order);
            for (Instance inst : snapshot) {
                analyze(inst);
            }
            boolean entryChanged = false;
            for (Map.Entry<Instance, List<State>> e : nextEntries.entrySet()) {
                State merged = merge(e.getValue());
                if (!merged.same(e.getKey().entry)) {
                    e.getKey().entry = merged;
                    entryChanged = true;
                }
            }
            for (Instance inst : order) {
                if (inst != main && !nextEntries.containsKey(inst)
                        && (!inst.entry.ints.isEmpty() || !inst.entry.refs.isEmpty())) {
                    inst.entry = new State();
                    entryChanged = true;
                }
            }
            if (!changed && !entryChanged && snapshot.size() == order.size()) {
                break;
            }
        }
        return emit(result);
    }

    /** Literal ids may be materialised in ordinary IR variables, not just const vars. */
    private void scanLiterals() {
        for (Stmt stmt : allStatements()) {
            if (stmt instanceof AssignLiteral assign
                    && assign.getRValue() instanceof IntLiteral literal) {
                literalOfVar.put(assign.getLValue(), literal.getValue());
            }
        }
        for (int pass = 0; pass < 4; pass++) {
            boolean progress = false;
            for (Stmt stmt : allStatements()) {
                if (stmt instanceof Copy copy
                        && !literalOfVar.containsKey(copy.getLValue())) {
                    Integer value = valueOf(copy.getRValue());
                    if (value != null) {
                        literalOfVar.put(copy.getLValue(), value);
                        progress = true;
                    }
                }
            }
            if (!progress) {
                break;
            }
        }
    }

    private List<Stmt> allStatements() {
        List<Stmt> statements = new ArrayList<>();
        for (JClass cls : appClasses) {
            for (JMethod method : cls.getDeclaredMethods()) {
                if (method.isAbstract() || method.isNative() || method.getDeclaringClass().isPhantom()) {
                    continue;
                }
                IR ir;
                try {
                    ir = method.getIR();
                } catch (RuntimeException e) {
                    continue;
                }
                statements.addAll(ir.getStmts());
            }
        }
        return statements;
    }

    /** Registers query / allocation ids and links each annotated new to its alloc id. */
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
                int pending = -1;
                for (Stmt stmt : ir) {
                    if (stmt instanceof New allocation) {
                        newIds.put(allocation, pending >= 0 ? pending : synthetic--);
                        pending = -1;
                        continue;
                    }
                    if (!(stmt instanceof Invoke call) || !isBenchmark(call.getMethodRef())) {
                        continue;
                    }
                    if (call.getInvokeExp().getArgCount() < 1) {
                        continue;
                    }
                    int id = valueOf(call.getInvokeExp().getArg(0));
                    if (id < 0) {
                        continue;
                    }
                    switch (call.getMethodRef().getName()) {
                        case "alloc" -> {
                            allocIds.add(id);
                            pending = id;
                        }
                        case "test" -> queryKinds.put(id, "points");
                        case "testSign" -> queryKinds.put(id, "sign");
                        default -> { }
                    }
                }
            }
        }
    }

    private int valueOf(Var var) {
        if (var == null) {
            return -1;
        }
        if (var.isConst() && var.getConstValue() instanceof IntLiteral literal) {
            return literal.getValue();
        }
        Integer value = literalOfVar.get(var);
        return value == null ? -1 : value;
    }

    private Instance obtain(JMethod method, List<Stmt> context) {
        Key key = new Key(method, context);
        Instance inst = instances.get(key);
        if (inst == null) {
            inst = new Instance(method, context);
            instances.put(key, inst);
            order.add(inst);
            changed = true;
        }
        return inst;
    }

    // ------------------------------------------------------------------
    // Intra-procedural dataflow of one clone
    // ------------------------------------------------------------------

    private void analyze(Instance inst) {
        IR ir = inst.ir;
        int size = ir.getStmts().size();
        State[] inputs = new State[size];
        inst.targets = new HashMap<>();
        Map<Integer, Sign> signs = new TreeMap<>();
        Map<Integer, Set<Integer>> points = new TreeMap<>();
        if (size > 0) {
            inputs[0] = inst.entry.copy();
            ArrayDeque<Integer> work = new ArrayDeque<>();
            boolean[] queued = new boolean[size];
            work.add(0);
            queued[0] = true;
            while (!work.isEmpty()) {
                int index = work.removeFirst();
                queued[index] = false;
                Stmt stmt = ir.getStmt(index);
                State out = transfer(inst, index, inputs[index]);
                if (stmt instanceof Goto jump) {
                    propagate(jump.getTarget().getIndex(), out, inputs, work, queued);
                } else if (stmt instanceof If branch) {
                    State taken = narrow(out, branch.getCondition(), true);
                    if (taken != null) {
                        propagate(branch.getTarget().getIndex(), taken, inputs, work, queued);
                    }
                    State skipped = narrow(out, branch.getCondition(), false);
                    if (skipped != null && branch.canFallThrough()) {
                        propagate(index + 1, skipped, inputs, work, queued);
                    }
                } else if (stmt instanceof SwitchStmt table) {
                    for (Stmt target : table.getTargets()) {
                        propagate(target.getIndex(), out, inputs, work, queued);
                    }
                    if (table.canFallThrough()) {
                        propagate(index + 1, out, inputs, work, queued);
                    }
                } else if (stmt.canFallThrough()) {
                    propagate(index + 1, out, inputs, work, queued);
                }
            }
        }
        inst.inputs = inputs;

        State exit = null;
        Sign retInt = Sign.BOTTOM;
        Set<Integer> retRefs = new LinkedHashSet<>();
        for (int index = 0; index < size; index++) {
            State in = inputs[index];
            if (in == null) {
                continue;
            }
            Stmt stmt = ir.getStmt(index);
            if (stmt instanceof Return ret) {
                if (exit == null) {
                    exit = in.heapOnly();
                } else {
                    exit.joinFrom(in.heapOnly());
                }
                Var value = ret.getValue();
                if (value != null && Exps.holdsInt(value)) {
                    retInt = retInt.join(intOf(in, value));
                } else if (value != null && Exps.holdsReference(value)) {
                    retRefs.addAll(refsOf(in, value));
                }
            }
            collectQuery(inst, stmt, in, signs, points);
        }
        if (retInt != inst.retInt || !retRefs.equals(inst.retRefs)
                || (exit == null ? inst.exitHeap != null : !exit.same(inst.exitHeap))) {
            changed = true;
        }
        inst.retInt = retInt;
        inst.retRefs = retRefs;
        inst.exitHeap = exit;
        inst.signQueries = signs;
        inst.pointQueries = points;
    }

    private static void propagate(int target, State out, State[] inputs,
                                  ArrayDeque<Integer> work, boolean[] queued) {
        if (target < 0 || target >= inputs.length) {
            return;
        }
        boolean modified;
        if (inputs[target] == null) {
            inputs[target] = out.copy();
            modified = true;
        } else {
            modified = inputs[target].joinFrom(out);
        }
        if (modified && !queued[target]) {
            work.addLast(target);
            queued[target] = true;
        }
    }

    private void collectQuery(Instance inst, Stmt stmt, State in,
                              Map<Integer, Sign> signs, Map<Integer, Set<Integer>> points) {
        if (!(stmt instanceof Invoke call) || !isBenchmark(call.getMethodRef())) {
            return;
        }
        String name = call.getMethodRef().getName();
        if (!name.equals("test") && !name.equals("testSign")) {
            return;
        }
        if (call.getInvokeExp().getArgCount() < 2) {
            return;
        }
        int id = valueOf(call.getInvokeExp().getArg(0));
        if (id < 0) {
            return;
        }
        Var value = call.getInvokeExp().getArg(1);
        if (name.equals("testSign")) {
            Sign sign = evaluateInt(value, in);
            if (sign == Sign.BOTTOM) {
                sign = Sign.TOP;
            }
            signs.merge(id, sign, Sign::join);
        } else {
            points.computeIfAbsent(id, k -> new LinkedHashSet<>()).addAll(labelled(refsOf(in, value)));
        }
    }

    private Set<Integer> labelled(Set<Integer> objects) {
        Set<Integer> result = new TreeSet<>();
        for (int obj : objects) {
            if (allocIds.contains(obj)) {
                result.add(obj);
            }
        }
        return result;
    }

    // ------------------------------------------------------------------
    // Statement transfer functions
    // ------------------------------------------------------------------

    private State transfer(Instance inst, int index, State in) {
        Stmt stmt = inst.ir.getStmt(index);
        State out = in.copy();
        if (stmt instanceof Invoke call) {
            handleCall(inst, index, call, in, out);
        } else if (stmt instanceof New allocation) {
            handleNew(allocation, out);
        } else if (stmt instanceof StoreField store) {
            writeField(store, in, out);
        } else if (stmt instanceof StoreArray store) {
            writeArray(store, in, out);
        } else if (stmt instanceof DefinitionStmt<?, ?> def
                && def.getLValue() instanceof Var lhs) {
            if (Exps.holdsInt(lhs)) {
                Sign value;
                if (def instanceof LoadField load) {
                    value = readFieldInt(load, out);
                } else if (def instanceof LoadArray load) {
                    value = readArrayInt(load, out);
                } else {
                    value = evaluateInt(def.getRValue(), in);
                }
                out.ints.put(new VarLoc(lhs), value);
            } else if (Exps.holdsReference(lhs)) {
                Set<Integer> value;
                if (def instanceof LoadField load) {
                    value = readFieldRef(load, out);
                } else if (def instanceof LoadArray load) {
                    value = readArrayRef(load, out);
                } else {
                    value = evaluateRef(def.getRValue(), in);
                }
                out.refs.put(new VarLoc(lhs), new LinkedHashSet<>(value));
            }
        }
        return out;
    }

    private void handleNew(New allocation, State out) {
        Integer annotated = newIds.get(allocation);
        int obj = annotated != null ? annotated : synthetic--;
        Var lhs = allocation.getLValue();
        if (lhs == null) {
            return;
        }
        Set<Integer> points = new LinkedHashSet<>();
        points.add(obj);
        out.refs.put(new VarLoc(lhs), points);
        if (allocation.getRValue() instanceof NewInstance instance) {
            JClass cls = ((ClassType) instance.getType()).getJClass();
            objClasses.put(obj, cls);
        } else if (allocation.getRValue() instanceof NewMultiArray multi) {
            int dims = Math.max(multi.getLengthCount(), 1);
            objDims.put(obj, dims);
            ensureInner(out, obj, dims);
        }
    }

    /** Multi-dimensional arrays need abstract objects for their inner arrays. */
    private void ensureInner(State state, int obj, int dims) {
        if (dims <= 1) {
            return;
        }
        for (boolean first : new boolean[] {true, false}) {
            InnerKey key = new InnerKey(obj, first, dims - 1);
            int child = innerIds.computeIfAbsent(key, k -> synthetic--);
            objDims.put(child, dims - 1);
            Loc loc = new ArrayLoc(obj, first);
            Set<Integer> values = new LinkedHashSet<>(refsValue(state, loc));
            if (values.add(child)) {
                state.refs.put(loc, values);
            }
            ensureInner(state, child, dims - 1);
        }
    }

    private List<Loc> arraySlots(State state, ArrayAccess access) {
        List<Loc> slots = new ArrayList<>();
        Sign index = intOf(state, access.getIndex());
        if (index == Sign.BOTTOM) {
            return slots;
        }
        boolean first = index.contains(0);
        boolean rest = index.contains(1);
        if (!first && !rest) {
            return slots;
        }
        Set<Integer> bases = refsOf(state, access.getBase());
        for (int obj : bases) {
            Integer dims = objDims.get(obj);
            if (dims != null && dims > 1) {
                ensureInner(state, obj, dims);
            }
            if (first) {
                slots.add(new ArrayLoc(obj, true));
            }
            if (rest) {
                slots.add(new ArrayLoc(obj, false));
            }
        }
        return slots;
    }

    private Sign readArrayInt(LoadArray load, State state) {
        Sign value = Sign.BOTTOM;
        for (Loc slot : arraySlots(state, load.getArrayAccess())) {
            value = value.join(intValue(state, slot));
        }
        return value;
    }

    private Set<Integer> readArrayRef(LoadArray load, State state) {
        Set<Integer> value = new LinkedHashSet<>();
        for (Loc slot : arraySlots(state, load.getArrayAccess())) {
            value.addAll(refsValue(state, slot));
        }
        return value;
    }

    private void writeArray(StoreArray store, State in, State out) {
        ArrayAccess access = store.getArrayAccess();
        List<Loc> slots = arraySlots(out, access);
        if (slots.isEmpty()) {
            return;
        }
        Var rhs = store.getRValue();
        boolean strong = slots.size() == 1 && refsOf(in, access.getBase()).size() == 1;
        if (Exps.holdsInt(rhs)) {
            Sign value = intOf(in, rhs);
            if (value == Sign.BOTTOM) {
                return;
            }
            for (Loc slot : slots) {
                out.ints.put(slot, strong ? value : intValue(in, slot).join(value));
            }
        } else if (Exps.holdsReference(rhs)) {
            Set<Integer> value = refsOf(in, rhs);
            if (value.isEmpty()) {
                return;
            }
            for (Loc slot : slots) {
                Set<Integer> merged = new LinkedHashSet<>(value);
                if (!strong) {
                    merged.addAll(refsValue(in, slot));
                }
                out.refs.put(slot, merged);
            }
        }
    }

    private Sign readFieldInt(LoadField load, State state) {
        FieldAccess access = load.getFieldAccess();
        String key = fieldKey(access.getFieldRef());
        Sign value = Sign.BOTTOM;
        if (access instanceof InstanceFieldAccess ifa) {
            for (int obj : refsOf(state, ifa.getBase())) {
                value = value.join(intValue(state, new FieldLoc(obj, key)));
            }
        } else {
            value = intValue(state, new StaticLoc(key));
        }
        return value;
    }

    private Set<Integer> readFieldRef(LoadField load, State state) {
        FieldAccess access = load.getFieldAccess();
        String key = fieldKey(access.getFieldRef());
        Set<Integer> value = new LinkedHashSet<>();
        if (access instanceof InstanceFieldAccess ifa) {
            for (int obj : refsOf(state, ifa.getBase())) {
                value.addAll(refsValue(state, new FieldLoc(obj, key)));
            }
        } else {
            value.addAll(refsValue(state, new StaticLoc(key)));
        }
        return value;
    }

    private void writeField(StoreField store, State in, State out) {
        FieldAccess access = store.getFieldAccess();
        String key = fieldKey(access.getFieldRef());
        Var rhs = store.getRValue();
        List<Loc> locations = new ArrayList<>();
        boolean strong = true;
        if (access instanceof InstanceFieldAccess ifa) {
            Set<Integer> bases = refsOf(in, ifa.getBase());
            strong = bases.size() == 1;
            for (int obj : bases) {
                locations.add(new FieldLoc(obj, key));
            }
        } else {
            locations.add(new StaticLoc(key));
        }
        if (locations.isEmpty()) {
            return;
        }
        if (Exps.holdsInt(rhs)) {
            Sign value = intOf(in, rhs);
            if (value == Sign.BOTTOM) {
                return;
            }
            for (Loc loc : locations) {
                out.ints.put(loc, strong ? value : intValue(in, loc).join(value));
            }
        } else if (Exps.holdsReference(rhs)) {
            Set<Integer> value = refsOf(in, rhs);
            if (value.isEmpty()) {
                return;
            }
            for (Loc loc : locations) {
                Set<Integer> merged = new LinkedHashSet<>(value);
                if (!strong) {
                    merged.addAll(refsValue(in, loc));
                }
                out.refs.put(loc, merged);
            }
        }
    }

    // ------------------------------------------------------------------
    // Calls
    // ------------------------------------------------------------------

    private void handleCall(Instance caller, int index, Invoke call, State in, State out) {
        MethodRef ref = call.getMethodRef();
        if (isBenchmark(ref)) {
            return;
        }
        List<JMethod> methods = targets(call, in);
        List<Instance> callees = new ArrayList<>();
        List<Stmt> context = context(caller, call);
        for (JMethod method : methods) {
            Instance callee = obtain(method, context);
            State contribution = entryContribution(call, in, callee);
            if (contribution == null) {
                continue;
            }
            callees.add(callee);
            nextEntries.computeIfAbsent(callee, k -> new ArrayList<>()).add(contribution);
        }
        caller.targets.computeIfAbsent(index, k -> new LinkedHashSet<>()).addAll(callees);

        Var result = call.getResult();
        if (result != null && Exps.holdsInt(result)) {
            Sign value = Sign.BOTTOM;
            for (Instance callee : callees) {
                value = value.join(callee.retInt);
            }
            if (value == Sign.BOTTOM && methods.isEmpty() && !call.isSpecial()) {
                value = Sign.TOP;
            }
            if (value != Sign.BOTTOM) {
                out.ints.put(new VarLoc(result), value);
            }
        } else if (result != null && Exps.holdsReference(result)) {
            Set<Integer> value = new LinkedHashSet<>();
            for (Instance callee : callees) {
                value.addAll(callee.retRefs);
            }
            if (!value.isEmpty()) {
                out.refs.put(new VarLoc(result), value);
            }
        }
        applyExit(out, callees);
    }

    /** Merges the post-call heaps of all (context-sensitive) callees. */
    private void applyExit(State out, List<Instance> callees) {
        List<Instance> returned = new ArrayList<>();
        for (Instance callee : callees) {
            if (callee.exitHeap != null) {
                returned.add(callee);
            }
        }
        if (returned.isEmpty()) {
            return;
        }
        State before = out.heapOnly();
        Set<Loc> intLocs = new HashSet<>(before.ints.keySet());
        Set<Loc> refLocs = new HashSet<>(before.refs.keySet());
        for (Instance callee : returned) {
            intLocs.addAll(callee.exitHeap.ints.keySet());
            refLocs.addAll(callee.exitHeap.refs.keySet());
        }
        for (Loc loc : intLocs) {
            if (!isHeap(loc)) {
                continue;
            }
            Sign value = Sign.BOTTOM;
            for (Instance callee : returned) {
                Sign part = callee.exitHeap.ints.containsKey(loc)
                        ? callee.exitHeap.ints.get(loc) : intValue(before, loc);
                value = value.join(part);
            }
            if (value != Sign.BOTTOM) {
                out.ints.put(loc, value);
            }
        }
        for (Loc loc : refLocs) {
            if (!isHeap(loc)) {
                continue;
            }
            Set<Integer> value = new LinkedHashSet<>();
            for (Instance callee : returned) {
                value.addAll(callee.exitHeap.refs.getOrDefault(loc,
                        before.refs.getOrDefault(loc, Set.of())));
            }
            out.refs.put(loc, value);
        }
    }

    private State entryContribution(Invoke call, State in, Instance callee) {
        State entry = in.heapOnly();
        Set<Integer> receiver = null;
        if (call.getInvokeExp() instanceof InvokeInstanceExp instance
                && callee.ir.getThis() != null) {
            receiver = refsOf(in, instance.getBase());
            if (!call.isSpecial() && !call.isDynamic() && !receiver.isEmpty()) {
                Set<Integer> compatible = new LinkedHashSet<>();
                for (int obj : receiver) {
                    JClass cls = objClasses.get(obj);
                    if (cls == null) {
                        compatible.add(obj);
                        continue;
                    }
                    MethodRef ref = call.getMethodRef();
                    JMethod target = lookup(cls, ref.getSubsignature(), ref.getName());
                    if (callee.method.equals(target)) {
                        compatible.add(obj);
                    }
                }
                if (compatible.isEmpty()) {
                    return null;
                }
                receiver = compatible;
            }
        }
        List<Var> args = call.getInvokeExp().getArgs();
        List<Var> params = callee.ir.getParams();
        for (int i = 0; i < Math.min(args.size(), params.size()); i++) {
            Var arg = args.get(i);
            Var param = params.get(i);
            if (Exps.holdsInt(param) && Exps.holdsInt(arg)) {
                Sign value = evaluateInt(arg, in);
                if (value != Sign.BOTTOM) {
                    entry.ints.put(new VarLoc(param), value);
                }
            } else if (Exps.holdsReference(param) && Exps.holdsReference(arg)) {
                Set<Integer> value = refsOf(in, arg);
                if (!value.isEmpty()) {
                    entry.refs.put(new VarLoc(param), new LinkedHashSet<>(value));
                }
            }
        }
        if (receiver != null && !receiver.isEmpty()) {
            entry.refs.put(new VarLoc(callee.ir.getThis()), new LinkedHashSet<>(receiver));
        }
        return entry;
    }

    private List<Stmt> context(Instance caller, Invoke call) {
        List<Stmt> sites = new ArrayList<>(caller.context);
        sites.add(call);
        if (sites.size() > CONTEXT_LIMIT) {
            sites = new ArrayList<>(sites.subList(sites.size() - CONTEXT_LIMIT, sites.size()));
        }
        return List.copyOf(sites);
    }

    private List<JMethod> targets(Invoke call, State in) {
        MethodRef ref = call.getMethodRef();
        if (call.isStatic() || call.isSpecial() || call.isDynamic()) {
            JMethod exact;
            try {
                exact = ref.resolveNullable();
            } catch (RuntimeException e) {
                exact = null;
            }
            if (exact != null && exact.isApplication() && !exact.isAbstract()
                    && !exact.isNative()) {
                return List.of(exact);
            }
            return List.of();
        }
        Var base = call.getInvokeExp() instanceof InvokeInstanceExp instance
                ? instance.getBase() : null;
        if (base == null) {
            return chaTargets(call);
        }
        Set<Integer> receiver = refsOf(in, base);
        if (receiver.isEmpty()) {
            return chaTargets(call);
        }
        Set<JMethod> resolved = new LinkedHashSet<>();
        for (int obj : receiver) {
            JClass cls = objClasses.get(obj);
            if (cls == null) {
                return chaTargets(call);
            }
            JMethod method = lookup(cls, ref.getSubsignature(), ref.getName());
            if (method != null && method.isApplication() && !method.isAbstract()
                    && !method.isNative()) {
                resolved.add(method);
            }
        }
        return resolved.isEmpty() ? chaTargets(call) : new ArrayList<>(resolved);
    }

    private List<JMethod> chaTargets(Invoke call) {
        MethodRef ref = call.getMethodRef();
        JClass decl = ref.getDeclaringClass();
        Subsignature sub = ref.getSubsignature();
        Set<JMethod> found = new LinkedHashSet<>();
        for (JClass cls : appClasses) {
            if (cls.isInterface() || cls.isAbstract() || cls.isPhantom()) {
                continue;
            }
            boolean candidate = decl.isInterface()
                    ? implementsInterface(cls, decl) : isSubclassOf(cls, decl);
            if (!candidate) {
                continue;
            }
            JMethod method = lookup(cls, sub, ref.getName());
            if (method != null && method.isApplication() && !method.isAbstract()
                    && !method.isNative()) {
                found.add(method);
            }
        }
        return new ArrayList<>(found);
    }

    private static JMethod lookup(JClass start, Subsignature sub, String name) {
        boolean exactOnly = name.startsWith("<");
        for (JClass cls = start; cls != null; cls = cls.getSuperClass()) {
            JMethod method = cls.getDeclaredMethod(sub);
            if (method != null && !method.isAbstract() && !method.isNative()) {
                return method;
            }
            if (exactOnly) {
                break;
            }
        }
        if (exactOnly) {
            return null;
        }
        // Class declarations win over interface defaults, so only look at
        // interfaces after the whole superclass chain has been checked.
        Set<String> seen = new HashSet<>();
        for (JClass cls = start; cls != null; cls = cls.getSuperClass()) {
            JMethod inherited = lookupInterfaces(cls.getInterfaces(), sub, seen);
            if (inherited != null) {
                return inherited;
            }
        }
        return null;
    }

    /** Interface default methods are inherited without a superclass declaration. */
    private static JMethod lookupInterfaces(Collection<JClass> ifaces, Subsignature sub,
                                            Set<String> seen) {
        for (JClass i : ifaces) {
            if (!seen.add(i.getName())) {
                continue;
            }
            JMethod method = i.getDeclaredMethod(sub);
            if (method != null && !method.isAbstract() && !method.isNative()) {
                return method;
            }
            JMethod inherited = lookupInterfaces(i.getInterfaces(), sub, seen);
            if (inherited != null) {
                return inherited;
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

    // ------------------------------------------------------------------
    // Expressions and condition compression
    // ------------------------------------------------------------------

    private Sign intOf(State state, Var var) {
        if (var.isConst()) {
            return evaluateInt(var.getConstValue(), state);
        }
        return intValue(state, new VarLoc(var));
    }

    private static Set<Integer> refsOf(State state, Var var) {
        if (var.isConst()) {
            return Set.of();
        }
        return new LinkedHashSet<>(refsValue(state, new VarLoc(var)));
    }

    private Sign evaluateInt(Exp exp, State state) {
        if (exp instanceof IntLiteral literal) {
            return Sign.of(literal.getValue());
        }
        if (exp instanceof Var var) {
            return intOf(state, var);
        }
        if (exp instanceof ArrayLengthExp) {
            return Sign.NONNEGATIVE;
        }
        if (exp instanceof ConditionExp) {
            return Sign.NONNEGATIVE;
        }
        if (exp instanceof NegExp neg) {
            return evaluateInt(neg.getOperand(), state).negate();
        }
        if (exp instanceof CastExp cast) {
            return evaluateInt(cast.getValue(), state);
        }
        if (exp instanceof ArithmeticExp arithmetic) {
            return evaluateInt(arithmetic.getOperand1(), state).arithmetic(
                    arithmetic.getOperator(), evaluateInt(arithmetic.getOperand2(), state));
        }
        return Sign.TOP;
    }

    private Set<Integer> evaluateRef(Exp exp, State state) {
        if (exp instanceof Var var) {
            return refsOf(state, var);
        }
        if (exp instanceof CastExp cast) {
            return evaluateRef(cast.getValue(), state);
        }
        return Set.of();
    }

    /** Condition compression; null means the branch is infeasible. */
    private State narrow(State fact, ConditionExp cond, boolean truth) {
        Var v1 = cond.getOperand1();
        Var v2 = cond.getOperand2();
        if (!Exps.holdsInt(v1) || !Exps.holdsInt(v2)) {
            return fact.copy();
        }
        Sign s1 = intOf(fact, v1);
        Sign s2 = intOf(fact, v2);
        if (s1 == Sign.BOTTOM || s2 == Sign.BOTTOM) {
            return null;
        }
        ConditionExp.Op op = cond.getOperator();
        if (op == ConditionExp.Op.EQ || op == ConditionExp.Op.NE) {
            boolean wantEqual = (op == ConditionExp.Op.EQ) == truth;
            Sign overlap = s1.meet(s2);
            if (wantEqual && overlap == Sign.BOTTOM) {
                return null;
            }
            if (!wantEqual && s1 == Sign.ZERO && s2 == Sign.ZERO) {
                return null;
            }
            State out = fact.copy();
            if (wantEqual) {
                if (!v1.isConst()) {
                    out.ints.put(new VarLoc(v1), overlap);
                }
                if (!v2.isConst()) {
                    out.ints.put(new VarLoc(v2), overlap);
                }
            }
            return out;
        }
        Sign n1 = narrowOperand(op, truth, s2);
        Sign n2 = narrowOperand(mirror(op), truth, s1);
        if (n1 == Sign.BOTTOM || n2 == Sign.BOTTOM) {
            return null;
        }
        Sign m1 = s1.meet(n1);
        Sign m2 = s2.meet(n2);
        if (m1 == Sign.BOTTOM || m2 == Sign.BOTTOM) {
            return null;
        }
        State out = fact.copy();
        if (!v1.isConst()) {
            out.ints.put(new VarLoc(v1), m1);
        }
        if (!v2.isConst()) {
            out.ints.put(new VarLoc(v2), m2);
        }
        return out;
    }

    private static Sign narrowOperand(ConditionExp.Op op, boolean truth, Sign other) {
        Sign result = Sign.BOTTOM;
        for (int sb = -1; sb <= 1; sb++) {
            if (other.contains(sb)) {
                result = result.join(allowed(op, truth, sb));
            }
        }
        return result;
    }

    private static Sign allowed(ConditionExp.Op op, boolean truth, int sb) {
        Sign result = Sign.BOTTOM;
        for (int s = -1; s <= 1; s++) {
            if (compare(op, s, sb) == truth) {
                result = result.join(Sign.of(s));
            }
        }
        // Equal nonzero signs still permit either ordering of their concrete values.
        if (sb != 0) {
            result = result.join(Sign.of(sb));
        }
        return result;
    }

    private static boolean compare(ConditionExp.Op op, int a, int b) {
        return switch (op) {
            case EQ -> a == b;
            case NE -> a != b;
            case LT -> a < b;
            case GT -> a > b;
            case LE -> a <= b;
            case GE -> a >= b;
        };
    }

    private static ConditionExp.Op mirror(ConditionExp.Op op) {
        return switch (op) {
            case GT -> ConditionExp.Op.LT;
            case LT -> ConditionExp.Op.GT;
            case GE -> ConditionExp.Op.LE;
            case LE -> ConditionExp.Op.GE;
            case EQ -> ConditionExp.Op.EQ;
            case NE -> ConditionExp.Op.NE;
        };
    }

    // ------------------------------------------------------------------
    // Result
    // ------------------------------------------------------------------

    private static State merge(List<State> states) {
        if (states.isEmpty()) {
            return new State();
        }
        State result = states.get(0).copy();
        for (int i = 1; i < states.size(); i++) {
            result.joinFrom(states.get(i));
        }
        return result;
    }

    private CourseResult emit(CourseResult result) {
        for (Map.Entry<Integer, String> e : queryKinds.entrySet()) {
            if (e.getValue().equals("sign")) {
                result.sign(e.getKey(), Sign.TOP.toString());
            } else {
                result.pointsTo(e.getKey(), allocIds);
            }
        }
        Set<Instance> active = new LinkedHashSet<>();
        ArrayDeque<Instance> pending = new ArrayDeque<>();
        if (main != null) {
            active.add(main);
            pending.add(main);
        }
        while (!pending.isEmpty()) {
            Instance inst = pending.removeFirst();
            for (Set<Instance> callees : inst.targets.values()) {
                for (Instance callee : callees) {
                    if (active.add(callee)) {
                        pending.add(callee);
                    }
                }
            }
        }
        Map<Integer, Sign> signs = new TreeMap<>();
        Map<Integer, Set<Integer>> points = new TreeMap<>();
        for (Instance inst : active) {
            for (Map.Entry<Integer, Sign> e : inst.signQueries.entrySet()) {
                signs.merge(e.getKey(), e.getValue(), Sign::join);
            }
            for (Map.Entry<Integer, Set<Integer>> e : inst.pointQueries.entrySet()) {
                points.computeIfAbsent(e.getKey(), k -> new TreeSet<>()).addAll(e.getValue());
            }
        }
        for (Map.Entry<Integer, Sign> e : signs.entrySet()) {
            result.sign(e.getKey(), (e.getValue() == Sign.BOTTOM
                    ? Sign.TOP : e.getValue()).toString());
        }
        for (Map.Entry<Integer, Set<Integer>> e : points.entrySet()) {
            result.pointsTo(e.getKey(), e.getValue());
        }
        return result;
    }

    private static String fieldKey(FieldRef ref) {
        JField field = ref.resolveNullable();
        return field == null ? ref.toString() : field.getSignature();
    }

    private static boolean isBenchmark(MethodRef ref) {
        return ref.getDeclaringClass().getName().equals(BENCHMARK);
    }
}
