package pku;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.stream.Collectors;
import pascal.taie.World;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.ArrayLengthExp;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.Exp;
import pascal.taie.ir.exp.Exps;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NegExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

/**
 * Context-sensitive interprocedural sign analysis. A context is the chain of
 * the most recent 3 call sites; each (method, context) instance monotonically
 * joins the abstract values of incoming arguments into its parameters, and
 * exposes the join of its return positions as a summary to its callers.
 */
public final class SignAnalysis {

    private static final int CONTEXT_LIMIT = 3;

    private record Key(JMethod method, List<Stmt> sites) {}

    private final Map<Key, Instance> instances = new HashMap<>();
    private final ArrayDeque<Instance> worklist = new ArrayDeque<>();
    private final Set<Instance> queued = new HashSet<>();
    private Set<JClass> applicationClasses;

    private static final class Instance {
        final JMethod method;
        final List<Stmt> context;
        final IR ir;
        final Sign[] params;
        Sign[][] inputs;
        Sign summary = Sign.BOTTOM;
        final Set<Instance> callers = new HashSet<>();

        Instance(JMethod method, List<Stmt> context) {
            this.method = method;
            this.context = context;
            this.ir = method.getIR();
            this.params = new Sign[ir.getParams().size()];
            Arrays.fill(params, Sign.BOTTOM);
        }
    }

    public CourseResult solve() {
        JMethod main = World.get().getMainMethod();
        CourseResult result = new CourseResult();
        if (main == null || main.getIR().getStmts().isEmpty()) return result;
        applicationClasses = World.get().getClassHierarchy().applicationClasses()
                .collect(Collectors.toSet());

        Instance entry = new Instance(main, List.of());
        instances.put(new Key(main, List.of()), entry);
        enqueue(entry);
        while (!worklist.isEmpty()) {
            Instance inst = worklist.removeFirst();
            queued.remove(inst);
            analyze(inst);
        }

        Map<Integer, Sign> queries = new TreeMap<>();
        for (Instance inst : instances.values()) {
            for (Stmt stmt : inst.ir) {
                if (!(stmt instanceof Invoke call)) continue;
                var exp = call.getInvokeExp();
                var ref = exp.getMethodRef();
                if (!ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark")
                        || !ref.getName().equals("testSign")) continue;
                Sign[] in = inst.inputs[stmt.getIndex()];
                if (in == null) continue;
                int id = ((IntLiteral) exp.getArg(0).getConstValue()).getValue();
                Sign sign = evaluate(exp.getArg(1), in);
                if (sign == Sign.BOTTOM) sign = Sign.TOP;
                queries.merge(id, sign, Sign::join);
            }
        }
        queries.forEach((id, sign) -> result.sign(id, sign.toString()));
        return result;
    }

    private void enqueue(Instance inst) {
        if (queued.add(inst)) worklist.addLast(inst);
    }

    /** One flow-sensitive pass over the instance, reading current callee summaries. */
    private void analyze(Instance inst) {
        IR ir = inst.ir;
        int size = ir.getStmts().size();
        Sign[][] inputs = new Sign[size][];
        Sign[] entry = new Sign[ir.getVars().size()];
        Arrays.fill(entry, Sign.BOTTOM);
        List<Var> params = ir.getParams();
        for (int i = 0; i < params.size(); i++) {
            Var param = params.get(i);
            if (Exps.holdsInt(param)) entry[param.getIndex()] = inst.params[i];
        }

        var work = new ArrayDeque<Integer>();
        boolean[] inQueue = new boolean[size];
        inputs[0] = entry;
        work.add(0);
        inQueue[0] = true;
        while (!work.isEmpty()) {
            int index = work.removeFirst();
            inQueue[index] = false;
            Stmt stmt = ir.getStmt(index);
            Sign[] out = inputs[index].clone();
            if (stmt instanceof Invoke call) {
                handleCall(inst, call, inputs[index], out);
            } else if (stmt instanceof DefinitionStmt<?, ?> def
                    && def.getLValue() instanceof Var lhs
                    && Exps.holdsInt(lhs) && !lhs.isConst()) {
                // Strong update, including inside loops.
                out[lhs.getIndex()] = evaluate(def.getRValue(), inputs[index]);
            }

            if (stmt instanceof Goto jump) {
                propagate(jump.getTarget().getIndex(), out, inputs, work, inQueue);
            } else {
                if (stmt instanceof If branch) {
                    Sign[] trueFact = narrow(out, branch.getCondition(), true);
                    if (trueFact != null) {
                        propagate(branch.getTarget().getIndex(), trueFact, inputs, work, inQueue);
                    }
                    Sign[] falseFact = narrow(out, branch.getCondition(), false);
                    if (falseFact != null && branch.canFallThrough() && index + 1 < size) {
                        propagate(index + 1, falseFact, inputs, work, inQueue);
                    }
                } else if (stmt.canFallThrough() && index + 1 < size) {
                    propagate(index + 1, out, inputs, work, inQueue);
                }
            }
        }
        inst.inputs = inputs;

        Sign summary = Sign.BOTTOM;
        for (Stmt stmt : ir) {
            if (!(stmt instanceof Return ret) || ret.getValue() == null) continue;
            Sign[] in = inputs[stmt.getIndex()];
            if (in == null) continue;
            Var value = ret.getValue();
            if (!Exps.holdsInt(value)) continue;
            summary = summary.join(evaluate(value, in));
        }
        if (summary != inst.summary) {
            inst.summary = summary;
            for (Instance caller : inst.callers) enqueue(caller);
        }
    }

    private void handleCall(Instance inst, Invoke call, Sign[] in, Sign[] out) {
        var exp = call.getInvokeExp();
        MethodRef ref = exp.getMethodRef();
        if (ref.getDeclaringClass().getName().equals("benchmark.internal.Benchmark")) return;
        Var result = call.getResult();
        JMethod callee = resolve(ref);
        if (callee == null) {
            if (result != null && Exps.holdsInt(result) && !result.isConst()) {
                out[result.getIndex()] = Sign.TOP;
            }
            return;
        }
        List<Stmt> context = new ArrayList<>(inst.context);
        context.add(call);
        if (context.size() > CONTEXT_LIMIT) {
            context = new ArrayList<>(context.subList(context.size() - CONTEXT_LIMIT, context.size()));
        }
        Key key = new Key(callee, context);
        Instance target = instances.get(key);
        if (target == null) {
            target = new Instance(callee, context);
            instances.put(key, target);
            enqueue(target);
        }
        List<Var> args = exp.getArgs();
        List<Var> calleeParams = target.ir.getParams();
        boolean changed = false;
        for (int i = 0; i < calleeParams.size() && i < args.size(); i++) {
            if (!Exps.holdsInt(calleeParams.get(i))) continue;
            Sign arg = evaluate(args.get(i), in);
            if (arg == Sign.BOTTOM) arg = Sign.TOP;
            Sign joined = target.params[i].join(arg);
            if (joined != target.params[i]) {
                target.params[i] = joined;
                changed = true;
            }
        }
        if (changed) enqueue(target);
        target.callers.add(inst);
        if (result != null && Exps.holdsInt(result) && !result.isConst()) {
            out[result.getIndex()] = target.summary;
        }
    }

    /** Returns the callee for a static call, or null for unresolved/non-application targets. */
    private JMethod resolve(MethodRef ref) {
        try {
            JMethod method = ref.resolve();
            if (method == null || method.isAbstract() || method.isNative()
                    || !applicationClasses.contains(method.getDeclaringClass())
                    || method.getName().equals("<init>")) {
                return null;
            }
            return method;
        } catch (RuntimeException e) {
            return null;
        }
    }

    private static void propagate(int target, Sign[] out, Sign[][] inputs,
                                  ArrayDeque<Integer> work, boolean[] inQueue) {
        boolean changed = false;
        if (inputs[target] == null) {
            inputs[target] = out.clone();
            changed = true;
        } else {
            for (int i = 0; i < out.length; i++) {
                Sign joined = inputs[target][i].join(out[i]);
                if (joined != inputs[target][i]) {
                    inputs[target][i] = joined;
                    changed = true;
                }
            }
        }
        if (changed && !inQueue[target]) {
            work.addLast(target);
            inQueue[target] = true;
        }
    }

    /**
     * Condition compression: for the given branch direction, narrow both
     * operands of the condition; null means the branch is unreachable.
     */
    private static Sign[] narrow(Sign[] fact, ConditionExp cond, boolean truth) {
        Var v1 = cond.getOperand1();
        Var v2 = cond.getOperand2();
        Sign s1 = evaluate(v1, fact);
        Sign s2 = evaluate(v2, fact);
        if (s1 == Sign.BOTTOM) s1 = Sign.TOP;
        if (s2 == Sign.BOTTOM) s2 = Sign.TOP;
        Sign n1 = narrowOperand(cond.getOperator(), truth, s2);
        Sign n2 = narrowOperand(mirror(cond.getOperator()), truth, s1);
        if (n1 == Sign.BOTTOM || n2 == Sign.BOTTOM) return null;
        Sign m1 = s1.meet(n1);
        Sign m2 = s2.meet(n2);
        if (m1 == Sign.BOTTOM || m2 == Sign.BOTTOM) return null;
        Sign[] out = fact.clone();
        if (!v1.isConst() && Exps.holdsInt(v1) && fact[v1.getIndex()] != Sign.BOTTOM) {
            out[v1.getIndex()] = m1;
        }
        if (!v2.isConst() && Exps.holdsInt(v2) && fact[v2.getIndex()] != Sign.BOTTOM) {
            out[v2.getIndex()] = m2;
        }
        return out;
    }

    /** Abstract values of the left operand admitted by (left op right) == truth. */
    private static Sign narrowOperand(ConditionExp.Op op, boolean truth, Sign other) {
        if (op == ConditionExp.Op.EQ || op == ConditionExp.Op.NE) return Sign.TOP;
        Sign result = Sign.BOTTOM;
        for (int sb = -1; sb <= 1; sb++) {
            if (other.contains(sb)) result = result.join(allowed(op, truth, sb));
        }
        return result;
    }

    private static Sign allowed(ConditionExp.Op op, boolean truth, int sb) {
        Sign result = Sign.BOTTOM;
        for (int s = -1; s <= 1; s++) {
            if (compare(op, s, sb) == truth) result = result.join(Sign.of(s));
        }
        // Equal nonzero signs still permit either ordering of their concrete values.
        if (sb != 0) result = result.join(Sign.of(sb));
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

    private static Sign evaluate(Exp exp, Sign[] fact) {
        if (exp instanceof IntLiteral literal) return Sign.of(literal.getValue());
        if (exp instanceof Var var) {
            return var.isConst() ? evaluate(var.getConstValue(), fact) : fact[var.getIndex()];
        }
        if (exp instanceof ArrayLengthExp) return Sign.NONNEGATIVE;
        if (exp instanceof NegExp neg) return evaluate(neg.getOperand(), fact).negate();
        if (exp instanceof ArithmeticExp arithmetic) {
            return evaluate(arithmetic.getOperand1(), fact).arithmetic(
                    arithmetic.getOperator(), evaluate(arithmetic.getOperand2(), fact));
        }
        return Sign.TOP;
    }
}
