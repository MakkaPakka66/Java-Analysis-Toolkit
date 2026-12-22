package pku;

import java.math.BigInteger;
import java.nio.file.Files;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.TreeSet;
import org.sosy_lab.java_smt.SolverContextFactory;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.ArrayFormula;
import org.sosy_lab.java_smt.api.ArrayFormulaManager;
import org.sosy_lab.java_smt.api.BooleanFormula;
import org.sosy_lab.java_smt.api.BooleanFormulaManager;
import org.sosy_lab.java_smt.api.FormulaType;
import org.sosy_lab.java_smt.api.IntegerFormulaManager;
import org.sosy_lab.java_smt.api.Model;
import org.sosy_lab.java_smt.api.NumeralFormula.IntegerFormula;
import org.sosy_lab.java_smt.api.ProverEnvironment;
import org.sosy_lab.java_smt.api.SolverContext;
import org.sosy_lab.java_smt.api.SolverContext.ProverOptions;
import org.sosy_lab.java_smt.api.SolverException;
import pascal.taie.World;
import pascal.taie.analysis.ProgramAnalysis;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArithmeticExp;
import pascal.taie.ir.exp.ArrayAccess;
import pascal.taie.ir.exp.ArrayLengthExp;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.ConditionExp;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NegExp;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.RValue;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignStmt;
import pascal.taie.ir.stmt.Goto;
import pascal.taie.ir.stmt.If;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.IntType;

/**
 * B1/B2: symbolic execution with integers and one-dimensional int arrays.
 * Each path keeps a call stack, a symbolic heap (array identity -&gt; length
 * + SMT array formula) and the set of visited reach targets. B1 keeps an
 * input at a reachable target but prefers witnesses that also return normally;
 * B2 requires normal entry return so that
 * negative-length allocation and out-of-bounds access cannot invalidate the
 * witness. Optional entry/target options select an arbitrary static method and
 * source line without benchmark markers. The analyzer prints a concrete entry
 * input or {@code unreachable} for every selected target.
 */
public class SymbolicExecution extends ProgramAnalysis<Void> {

    public static final String ID = "pku-se";

    private static final String BENCHMARK = "benchmark.internal.Benchmark";
    private static final int MIN = -10000;
    private static final int MAX = 10000;
    private static final int MAX_ARRAY_LENGTH = 20;
    /** Callee frames allowed above the entry frame; deeper calls drop the path. */
    private static final int MAX_CALL_DEPTH = 4;
    /** Back-edge traversals allowed per loop per path (data needs at most 64). */
    private static final int LOOP_LIMIT = 128;

    /** Thrown to abandon a path once its constraints become unsatisfiable. */
    private static final class Pruned extends RuntimeException {
        private static final long serialVersionUID = 1L;
        static final Pruned INSTANCE = new Pruned();
    }

    private final boolean requireNormalReturn;
    private final String entryName;
    private final int targetLine;

    public SymbolicExecution(AnalysisConfig config) {
        super(config);
        String task = getOptions().getString("task");
        if (!"b1".equals(task) && !"b2".equals(task)) {
            throw new IllegalArgumentException("task must be b1 or b2");
        }
        requireNormalReturn = "b2".equals(task);
        String configuredEntry = getOptions().getString("entry");
        entryName = configuredEntry == null || configuredEntry.isBlank()
                ? null : configuredEntry;
        Object targetOption = getOptions().get("target");
        String target = targetOption == null ? null : String.valueOf(targetOption);
        if (target == null || target.isBlank()) {
            targetLine = -1;
        } else {
            try {
                targetLine = Integer.parseInt(target);
            } catch (NumberFormatException e) {
                throw new IllegalArgumentException("target must be a positive line number", e);
            }
            if (targetLine <= 0) {
                throw new IllegalArgumentException("target must be a positive line number");
            }
        }
    }

    private IntegerFormulaManager integers;
    private BooleanFormulaManager booleans;
    private ArrayFormulaManager arrays;
    private ProverEnvironment prover;
    /** Constraint layers pushed by the current path that are still on the stack. */
    private int pushCount;

    private final List<IntegerFormula> entrySymbols = new ArrayList<>();
    private final List<IntegerFormula> entryArrayLengths = new ArrayList<>();
    private final List<ArrayFormula<IntegerFormula, IntegerFormula>> entryArrays =
            new ArrayList<>();
    private final List<Boolean> entryParamIsArray = new ArrayList<>();
    private final Map<Integer, List<Object>> inputs = new TreeMap<>();
    private final Map<Integer, List<Object>> reachInputs = new TreeMap<>();
    private int fresh;
    private int freshArray;

    /** Mutable per-path heap cell: array length and element formulas. */
    private static final class ArrayCell {
        IntegerFormula length;
        ArrayFormula<IntegerFormula, IntegerFormula> elements;

        ArrayCell(IntegerFormula length,
                  ArrayFormula<IntegerFormula, IntegerFormula> elements) {
            this.length = length;
            this.elements = elements;
        }
    }

    /** One method activation: IR, environment, resume point and result slot. */
    private static final class Frame {
        final IR ir;
        /** Maps int vars to integer formulas and int[] vars to array identities. */
        final Map<Var, Object> env;
        /** Caller's variable receiving the return value, or null. */
        final Var result;
        Object retValue;
        int pc;

        Frame(IR ir, Map<Var, Object> env, Var result, int pc) {
            this.ir = ir;
            this.env = env;
            this.result = result;
            this.pc = pc;
        }

        Frame copy() {
            Frame frame = new Frame(ir, new HashMap<>(env), result, pc);
            frame.retValue = retValue;
            return frame;
        }
    }

    @Override
    public Void analyze() {
        TreeSet<Integer> ids = collectIds();
        JMethod entry = entryMethod();
        if (entry == null && (entryName != null || targetLine > 0)) {
            throw new IllegalArgumentException("static entry method not found: " + entryName);
        }
        if (entry != null) {
            validateEntry(entry);
            entrySymbols.clear();
            entryArrayLengths.clear();
            entryArrays.clear();
            entryParamIsArray.clear();
            inputs.clear();
            reachInputs.clear();
            fresh = 0;
            freshArray = 0;
            try (SolverContext context = SolverContextFactory.createSolverContext(Solvers.Z3)) {
                integers = context.getFormulaManager().getIntegerFormulaManager();
                booleans = context.getFormulaManager().getBooleanFormulaManager();
                arrays = context.getFormulaManager().getArrayFormulaManager();
                try (ProverEnvironment env =
                        context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
                    prover = env;
                    pushCount = 0;
                    Map<Integer, ArrayCell> heap = new HashMap<>();
                    ArrayDeque<Frame> stack = initialStack(entry, heap);
                    for (IntegerFormula alpha : entrySymbols) {
                        prover.addConstraint(integers.greaterOrEquals(alpha,
                                integers.makeNumber(MIN)));
                        prover.addConstraint(integers.lessOrEquals(alpha,
                                integers.makeNumber(MAX)));
                    }
                    for (int i = 0; i < entryArrayLengths.size(); i++) {
                        IntegerFormula length = entryArrayLengths.get(i);
                        prover.addConstraint(integers.greaterOrEquals(length,
                                integers.makeNumber(0)));
                        prover.addConstraint(integers.lessOrEquals(length,
                                integers.makeNumber(MAX_ARRAY_LENGTH)));
                        for (int j = 0; j < MAX_ARRAY_LENGTH; j++) {
                            IntegerFormula element = arrays.select(entryArrays.get(i),
                                    integers.makeNumber(j));
                            prover.addConstraint(integers.greaterOrEquals(element,
                                    integers.makeNumber(MIN)));
                            prover.addConstraint(integers.lessOrEquals(element,
                                    integers.makeNumber(MAX)));
                        }
                    }
                    try {
                        step(stack, heap, new TreeSet<>(), new IdentityHashMap<>());
                    } catch (Pruned ignore) {
                        // The initial path was pruned by an unsatisfiable constraint.
                    }
                }
            } catch (Exception e) {
                throw new RuntimeException("symbolic execution failed", e);
            }
        }
        write(ids);
        return null;
    }

    private void validateEntry(JMethod entry) {
        for (Var param : entry.getIR().getParams()) {
            boolean validInt = param.getType() == IntType.INT;
            boolean validArray = requireNormalReturn
                    && param.getType() instanceof ArrayType array
                    && array.dimensions() == 1 && array.elementType() == IntType.INT;
            if (!validInt && !validArray) {
                throw new IllegalArgumentException(
                        "entry parameters must be int" + (requireNormalReturn ? " or int[]" : ""));
            }
        }
    }

    private TreeSet<Integer> collectIds() {
        TreeSet<Integer> ids = new TreeSet<>();
        if (targetLine > 0) {
            boolean found = false;
            for (JClass cls : World.get().getClassHierarchy().applicationClasses().toList()) {
                if (cls.getName().startsWith("benchmark.")) {
                    continue;
                }
                for (JMethod method : cls.getDeclaredMethods()) {
                    if (method.isAbstract() || method.isNative()) {
                        continue;
                    }
                    for (Stmt stmt : method.getIR()) {
                        if (stmt.getLineNumber() == targetLine) {
                            found = true;
                        }
                    }
                }
            }
            if (!found) {
                throw new IllegalArgumentException("target line not found: " + targetLine);
            }
            ids.add(1);
            return ids;
        }
        World.get().getClassHierarchy().applicationClasses().forEach(c -> {
            if (!c.getName().startsWith("benchmark.")) {
                c.getDeclaredMethods().forEach(m -> {
                    if (!m.isAbstract() && !m.isNative()) {
                        for (Stmt stmt : m.getIR()) {
                            if (stmt instanceof Invoke invoke) {
                                var exp = invoke.getInvokeExp();
                                if (exp.getMethodRef().getDeclaringClass().getName()
                                        .equals(BENCHMARK)
                                        && exp.getMethodRef().getName().equals("reach")
                                        && exp.getArgCount() > 0
                                        && exp.getArg(0).isConst()
                                        && exp.getArg(0).getConstValue()
                                                instanceof IntLiteral literal) {
                                    ids.add(literal.getValue());
                                }
                            }
                        }
                    }
                });
            }
        });
        return ids;
    }

    private JMethod entryMethod() {
        List<String> names = World.get().getOptions().getInputClasses();
        if (names.isEmpty()) {
            return null;
        }
        String className = names.get(0);
        String simple = className.substring(className.lastIndexOf('.') + 1);
        String methodName = entryName == null ? simple : entryName;
        try {
            JClass cls = World.get().getClassHierarchy().getClass(className);
            if (cls == null) {
                return null;
            }
            for (JMethod method : cls.getDeclaredMethods()) {
                if (method.getName().equals(methodName) && method.isStatic()) {
                    return method;
                }
            }
        } catch (RuntimeException e) {
            return null;
        }
        return null;
    }

    private ArrayDeque<Frame> initialStack(JMethod entry, Map<Integer, ArrayCell> heap) {
        IR ir = entry.getIR();
        Map<Var, Object> env = new HashMap<>();
        for (Var param : ir.getParams()) {
            if (isArray(param)) {
                int id = allocArray(heap);
                env.put(param, id);
                entryParamIsArray.add(true);
                entryArrayLengths.add(heap.get(id).length);
                entryArrays.add(heap.get(id).elements);
            } else {
                IntegerFormula alpha = integers.makeVariable("e" + entrySymbols.size());
                entrySymbols.add(alpha);
                env.put(param, alpha);
                entryParamIsArray.add(false);
            }
        }
        ArrayDeque<Frame> stack = new ArrayDeque<>();
        stack.push(new Frame(ir, env, null, 0));
        return stack;
    }

    /**
     * Executes the current path.  Path constraints live on the shared
     * prover's constraint stack, so forks push/pop around their branch and
     * every layer pushed inside this call is popped before returning.
     */
    private void step(ArrayDeque<Frame> stack, Map<Integer, ArrayCell> heap,
                      TreeSet<Integer> reached, IdentityHashMap<Stmt, Integer> iters)
            throws InterruptedException, SolverException {
        int saved = pushCount;
        try {
            while (true) {
                if (stack.isEmpty()) {
                    return;
                }
                Frame frame = stack.peek();
                if (frame.pc >= frame.ir.getStmts().size()) {
                    if (popFrame(stack, heap)) {
                        finalizePath(reached);
                        return;
                    }
                    continue;
                }
                Stmt stmt = frame.ir.getStmt(frame.pc);
                if (targetLine > 0 && stmt.getLineNumber() == targetLine) {
                    reached.add(1);
                    if (!requireNormalReturn) {
                        finalizePath(reached, reachInputs);
                    }
                }
                if (stmt instanceof Invoke invoke) {
                    if (!handleInvoke(stack, heap, reached, invoke)) {
                        return;
                    }
                } else if (stmt instanceof AssignStmt<?, ?> assign) {
                    handleAssign(frame, heap, assign);
                } else if (stmt instanceof Return ret) {
                    frame.retValue = ret.getValue() == null
                            ? null : evalRValue(ret.getValue(), frame.env, heap);
                    if (popFrame(stack, heap)) {
                        finalizePath(reached);
                        return;
                    }
                } else if (stmt instanceof If branch) {
                    forkIf(stack, heap, reached, iters, branch);
                    return;
                } else if (stmt instanceof SwitchStmt table) {
                    forkSwitch(stack, heap, reached, iters, table);
                    return;
                } else if (stmt instanceof Goto jump) {
                    int target = jump.getTarget().getIndex();
                    if (target <= frame.pc && !enterBackEdge(iters, stmt)) {
                        return;
                    }
                    frame.pc = target;
                } else if (stmt.canFallThrough()) {
                    frame.pc++;
                } else {
                    return;
                }
            }
        } finally {
            while (pushCount > saved) {
                prover.pop();
                pushCount--;
            }
        }
    }

    /**
     * Runs a forked path on copies of the heap, the reached set and the
     * back-edge counters; a pruned branch only kills that branch.
     */
    private void explore(ArrayDeque<Frame> stack, Map<Integer, ArrayCell> heap,
                         TreeSet<Integer> reached, IdentityHashMap<Stmt, Integer> iters)
            throws InterruptedException, SolverException {
        try {
            step(stack, copyHeap(heap), new TreeSet<>(reached),
                    new IdentityHashMap<>(iters));
        } catch (Pruned ignore) {
            // Dead branch: its constraints became unsatisfiable.
        }
    }

    private void forkIf(ArrayDeque<Frame> stack, Map<Integer, ArrayCell> heap,
                        TreeSet<Integer> reached, IdentityHashMap<Stmt, Integer> iters,
                        If branch) throws InterruptedException, SolverException {
        Frame frame = stack.peek();
        BooleanFormula cond = evalCondition(branch.getCondition(), frame.env, heap);
        int target = branch.getTarget().getIndex();
        IdentityHashMap<Stmt, Integer> next = iters;
        if (target <= frame.pc) {
            next = consumeBackEdge(iters, branch);
        }
        if (next != null) {
            prover.push(cond);
            pushCount++;
            if (!prover.isUnsat()) {
                ArrayDeque<Frame> copy = copyStack(stack);
                copy.peek().pc = target;
                explore(copy, heap, reached, next);
            }
            prover.pop();
            pushCount--;
        }
        if (branch.canFallThrough()) {
            prover.push(booleans.not(cond));
            pushCount++;
            if (!prover.isUnsat()) {
                ArrayDeque<Frame> copy = copyStack(stack);
                copy.peek().pc = frame.pc + 1;
                explore(copy, heap, reached, iters);
            }
            prover.pop();
            pushCount--;
        }
    }

    private void forkSwitch(ArrayDeque<Frame> stack, Map<Integer, ArrayCell> heap,
                            TreeSet<Integer> reached, IdentityHashMap<Stmt, Integer> iters,
                            SwitchStmt table) throws InterruptedException, SolverException {
        Frame frame = stack.peek();
        IntegerFormula value = evalInt(table.getVar(), frame.env, heap);
        BooleanFormula defaultCond = booleans.makeTrue();
        List<Integer> caseValues = table.getCaseValues();
        for (int i = 0; i < caseValues.size(); i++) {
            BooleanFormula cond = integers.equal(value,
                    integers.makeNumber(caseValues.get(i)));
            defaultCond = booleans.and(defaultCond, booleans.not(cond));
            forkSwitchBranch(stack, heap, reached, iters, table.getTarget(i), cond);
        }
        forkSwitchBranch(stack, heap, reached, iters, table.getDefaultTarget(), defaultCond);
    }

    private void forkSwitchBranch(ArrayDeque<Frame> stack, Map<Integer, ArrayCell> heap,
                                  TreeSet<Integer> reached,
                                  IdentityHashMap<Stmt, Integer> iters, Stmt target,
                                  BooleanFormula cond)
            throws InterruptedException, SolverException {
        Frame frame = stack.peek();
        IdentityHashMap<Stmt, Integer> next = iters;
        if (target.getIndex() <= frame.pc) {
            next = consumeBackEdge(iters, frame.ir.getStmt(frame.pc));
        }
        if (next == null) {
            return;
        }
        prover.push(cond);
        pushCount++;
        if (!prover.isUnsat()) {
            ArrayDeque<Frame> copy = copyStack(stack);
            copy.peek().pc = target.getIndex();
            explore(copy, heap, reached, next);
        }
        prover.pop();
        pushCount--;
    }

    /** Returns a copy with one more traversal, or null once the loop is truncated. */
    private IdentityHashMap<Stmt, Integer> consumeBackEdge(
            IdentityHashMap<Stmt, Integer> iters, Stmt stmt) {
        int count = iters.getOrDefault(stmt, 0);
        if (count >= LOOP_LIMIT) {
            return null;
        }
        IdentityHashMap<Stmt, Integer> next = new IdentityHashMap<>(iters);
        next.put(stmt, count + 1);
        return next;
    }

    private boolean enterBackEdge(IdentityHashMap<Stmt, Integer> iters, Stmt stmt) {
        int count = iters.getOrDefault(stmt, 0);
        if (count >= LOOP_LIMIT) {
            return false;
        }
        iters.put(stmt, count + 1);
        return true;
    }

    private void handleAssign(Frame frame, Map<Integer, ArrayCell> heap,
                              AssignStmt<?, ?> assign)
            throws InterruptedException, SolverException {
        if (assign.getLValue() instanceof Var lhs) {
            RValue rvalue = assign.getRValue();
            if (rvalue instanceof NewArray array) {
                IntegerFormula length = evalInt(array.getLength(), frame.env, heap);
                checkConstraint(integers.greaterOrEquals(length, integers.makeNumber(0)));
                frame.env.put(lhs, newArray(heap, length));
            } else {
                frame.env.put(lhs, evalRValue(rvalue, frame.env, heap));
            }
        } else if (assign.getLValue() instanceof ArrayAccess access) {
            int id = evalArrayId(access.getBase(), frame.env, heap);
            ArrayCell cell = heap.get(id);
            IntegerFormula index = evalInt(access.getIndex(), frame.env, heap);
            checkConstraint(boundsConstraint(index, cell.length));
            cell.elements = arrays.store(cell.elements, index,
                    evalInt(assign.getRValue(), frame.env, heap));
        }
        frame.pc++;
    }

    private boolean handleInvoke(ArrayDeque<Frame> stack, Map<Integer, ArrayCell> heap,
                                 TreeSet<Integer> reached, Invoke invoke)
            throws InterruptedException, SolverException {
        MethodRef ref = invoke.getMethodRef();
        Frame frame = stack.peek();
        if (ref.getDeclaringClass().getName().equals(BENCHMARK)) {
            if (ref.getName().equals("reach")) {
                recordReach(reached, invoke);
                if (!requireNormalReturn) {
                    finalizePath(reached, reachInputs);
                }
            }
            frame.pc++;
            return true;
        }
        JMethod callee = resolveCallee(invoke);
        if (callee == null || !callee.isApplication()
                || callee.isAbstract() || callee.isNative()) {
            Var result = invoke.getResult();
            if (result != null) {
                frame.env.put(result,
                        isArray(result) ? allocArray(heap) : freshSymbol());
            }
            frame.pc++;
            return true;
        }
        if (stack.size() - 1 >= MAX_CALL_DEPTH) {
            return false;
        }
        frame.pc++;
        IR ir = callee.getIR();
        Map<Var, Object> env = new HashMap<>();
        List<Var> params = ir.getParams();
        List<Var> args = invoke.getInvokeExp().getArgs();
        for (int i = 0; i < params.size() && i < args.size(); i++) {
            env.put(params.get(i), evalRValue(args.get(i), frame.env, heap));
        }
        stack.push(new Frame(ir, env, invoke.getResult(), 0));
        return true;
    }

    private void recordReach(TreeSet<Integer> reached, Invoke invoke) {
        Var arg = invoke.getInvokeExp().getArg(0);
        if (arg.isConst() && arg.getConstValue() instanceof IntLiteral literal) {
            reached.add(literal.getValue());
        }
    }

    /** Extracts model-backed entry inputs for targets visited on this path. */
    private void finalizePath(TreeSet<Integer> reached)
            throws InterruptedException, SolverException {
        finalizePath(reached, inputs);
    }

    private void finalizePath(TreeSet<Integer> reached,
                              Map<Integer, List<Object>> destination)
            throws InterruptedException, SolverException {
        if (reached.isEmpty() || prover.isUnsat()) {
            return;
        }
        try (Model model = prover.getModel()) {
            List<Object> value = new ArrayList<>();
            int sym = 0;
            int arr = 0;
            for (boolean isArray : entryParamIsArray) {
                if (isArray) {
                    int length = evaluate(entryArrayLengths.get(arr), model);
                    List<Integer> elements = new ArrayList<>(length);
                    for (int j = 0; j < length; j++) {
                        elements.add(evaluate(arrays.select(entryArrays.get(arr),
                                integers.makeNumber(j)), model));
                    }
                    value.add(elements);
                    arr++;
                } else {
                    value.add(evaluate(entrySymbols.get(sym), model));
                    sym++;
                }
            }
            for (int id : reached) {
                destination.putIfAbsent(id, value);
            }
        }
    }

    private int evaluate(IntegerFormula formula, Model model) {
        return new BigInteger(model.evaluate(formula).toString()).intValueExact();
    }

    private JMethod resolveCallee(Invoke invoke) {
        try {
            return invoke.getInvokeExp().getMethodRef().resolveNullable();
        } catch (RuntimeException e) {
            return null;
        }
    }

    /** Returns true if the entry frame was popped, i.e., the entry returned. */
    private boolean popFrame(ArrayDeque<Frame> stack, Map<Integer, ArrayCell> heap) {
        Frame done = stack.pop();
        if (stack.isEmpty()) {
            return true;
        }
        Frame caller = stack.peek();
        if (done.result != null) {
            caller.env.put(done.result, done.retValue != null ? done.retValue
                    : (isArray(done.result) ? allocArray(heap) : freshSymbol()));
        }
        return false;
    }

    private ArrayDeque<Frame> copyStack(Deque<Frame> stack) {
        ArrayDeque<Frame> copy = new ArrayDeque<>();
        for (Frame frame : stack) {
            copy.add(frame.copy());
        }
        return copy;
    }

    /** Copies the heap mapping together with its mutable cells. */
    private Map<Integer, ArrayCell> copyHeap(Map<Integer, ArrayCell> heap) {
        Map<Integer, ArrayCell> copy = new HashMap<>();
        heap.forEach((id, cell) ->
                copy.put(id, new ArrayCell(cell.length, cell.elements)));
        return copy;
    }

    // ------------------------------------------------------------------
    // Expression evaluation
    // ------------------------------------------------------------------

    /** Evaluates a right value to an integer formula or an array identity. */
    private Object evalRValue(RValue exp, Map<Var, Object> env, Map<Integer, ArrayCell> heap)
            throws InterruptedException, SolverException {
        if (exp instanceof IntLiteral literal) {
            return integers.makeNumber(literal.getValue());
        }
        if (exp instanceof Var var) {
            return evalVar(var, env, heap);
        }
        if (exp instanceof NegExp neg) {
            return integers.negate(evalInt(neg.getOperand(), env, heap));
        }
        if (exp instanceof CastExp cast) {
            if (cast.getValue().getType() instanceof ArrayType) {
                return evalRValue(cast.getValue(), env, heap);
            }
            return evalInt(cast.getValue(), env, heap);
        }
        if (exp instanceof ArithmeticExp arith) {
            IntegerFormula left = evalInt(arith.getOperand1(), env, heap);
            IntegerFormula right = evalInt(arith.getOperand2(), env, heap);
            return switch (arith.getOperator()) {
                case ADD -> integers.add(left, right);
                case SUB -> integers.subtract(left, right);
                case MUL -> integers.multiply(left, right);
                default -> freshSymbol();
            };
        }
        if (exp instanceof ArrayLengthExp length) {
            return heap.get(evalArrayId(length.getBase(), env, heap)).length;
        }
        if (exp instanceof ArrayAccess access) {
            int id = evalArrayId(access.getBase(), env, heap);
            ArrayCell cell = heap.get(id);
            IntegerFormula index = evalInt(access.getIndex(), env, heap);
            checkConstraint(boundsConstraint(index, cell.length));
            return arrays.select(cell.elements, index);
        }
        if (exp instanceof NewArray array) {
            return newArray(heap, evalInt(array.getLength(), env, heap));
        }
        return freshSymbol();
    }

    private IntegerFormula evalInt(RValue exp, Map<Var, Object> env,
                                   Map<Integer, ArrayCell> heap)
            throws InterruptedException, SolverException {
        Object value = evalRValue(exp, env, heap);
        return value instanceof IntegerFormula formula ? formula : freshSymbol();
    }

    private int evalArrayId(RValue exp, Map<Var, Object> env,
                            Map<Integer, ArrayCell> heap)
            throws InterruptedException, SolverException {
        Object value = evalRValue(exp, env, heap);
        return value instanceof Integer id ? id : allocArray(heap);
    }

    private Object evalVar(Var var, Map<Var, Object> env, Map<Integer, ArrayCell> heap) {
        if (var.isConst() && var.getConstValue() instanceof IntLiteral literal) {
            return integers.makeNumber(literal.getValue());
        }
        Object value = env.get(var);
        if (value == null) {
            if (isArray(var)) {
                value = allocArray(heap);
            } else {
                value = freshSymbol();
            }
            env.put(var, value);
        }
        return value;
    }

    private BooleanFormula evalCondition(ConditionExp cond, Map<Var, Object> env,
                                         Map<Integer, ArrayCell> heap)
            throws InterruptedException, SolverException {
        IntegerFormula left = evalInt(cond.getOperand1(), env, heap);
        IntegerFormula right = evalInt(cond.getOperand2(), env, heap);
        return switch (cond.getOperator()) {
            case EQ -> integers.equal(left, right);
            case NE -> booleans.not(integers.equal(left, right));
            case LT -> integers.lessThan(left, right);
            case GT -> integers.greaterThan(left, right);
            case LE -> integers.lessOrEquals(left, right);
            case GE -> integers.greaterOrEquals(left, right);
        };
    }

    /** Pushes a constraint and prunes the path if it is unsatisfiable. */
    private void checkConstraint(BooleanFormula constraint)
            throws InterruptedException, SolverException {
        prover.push(constraint);
        pushCount++;
        if (prover.isUnsat()) {
            prover.pop();
            pushCount--;
            throw Pruned.INSTANCE;
        }
    }

    private BooleanFormula boundsConstraint(IntegerFormula index, IntegerFormula length) {
        return booleans.and(integers.greaterOrEquals(index, integers.makeNumber(0)),
                integers.lessThan(index, length));
    }

    private boolean isArray(Var var) {
        return var.getType() instanceof ArrayType;
    }

    private IntegerFormula freshSymbol() {
        return integers.makeVariable("s" + fresh++);
    }

    /** Allocates a fresh array whose elements are all zero. */
    private int newArray(Map<Integer, ArrayCell> heap, IntegerFormula length) {
        int id = freshArray++;
        heap.put(id, new ArrayCell(length, arrays.makeArray(FormulaType.IntegerType,
                FormulaType.IntegerType, integers.makeNumber(0))));
        return id;
    }

    /** Allocates a fresh array with unconstrained symbolic length and elements. */
    private int allocArray(Map<Integer, ArrayCell> heap) {
        int id = freshArray++;
        heap.put(id, new ArrayCell(integers.makeVariable("len" + id),
                arrays.makeArray("arr" + id, FormulaType.IntegerType,
                        FormulaType.IntegerType)));
        return id;
    }

    // ------------------------------------------------------------------
    // Output
    // ------------------------------------------------------------------

    private void write(TreeSet<Integer> ids) {
        List<String> lines = new ArrayList<>();
        for (int id : ids) {
            String label = targetLine > 0 ? "line " + targetLine : Integer.toString(id);
            List<Object> value = inputs.get(id);
            if (value == null && !requireNormalReturn) {
                value = reachInputs.get(id);
            }
            if (value == null) {
                lines.add(label + ": unreachable");
            } else {
                StringBuilder sb = new StringBuilder().append(label).append(": ");
                for (int i = 0; i < value.size(); i++) {
                    if (i > 0) {
                        sb.append(' ');
                    }
                    sb.append(value.get(i));
                }
                lines.add(sb.toString());
            }
        }
        try {
            Files.write(World.get().getOptions().getOutputFile().toPath(), lines);
        } catch (java.io.IOException e) {
            throw new java.io.UncheckedIOException(e);
        }
    }
}
