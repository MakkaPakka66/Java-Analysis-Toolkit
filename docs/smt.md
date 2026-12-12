# JavaSMT API 手册

JavaSMT 提供用于构造逻辑公式并调用后端 SMT 求解器的统一 Java 接口。以下文档将以 Z3 求解器为例介绍 JavaSMT 的常用 API。

## 资源管理

在 Java 中资源（resource）是指在程序完成后，必须关闭的对象。JavaSMT 中主要的资源类型有：`SolverContext`，`ProverEnvironment`，`Model`。这些类型均实现 `AutoCloseable` 接口，可通过 `try-with-resources` 自动释放，具体语法可以参考样例程序。

## 求解器上下文与公式管理器

`SolverContext` 负责管理底层求解器实例及公式对象的生命周期。

| API | 说明 |
| --- | --- |
| `SolverContextFactory.createSolverContext(Solvers.Z3)` | 创建基于 Z3 的求解器上下文 `SolverContext` |
| `context.getFormulaManager()` | 获取公式管理器总入口 |
| `fm.getIntegerFormulaManager()` | 获取数学整数公式管理器 |
| `fm.getBooleanFormulaManager()` | 获取布尔公式管理器 |
| `fm.getBitvectorFormulaManager()` | 获取固定宽度位向量公式管理器 |
| `fm.getArrayFormulaManager()` | 获取数组公式管理器 |
| `context.newProverEnvironment(ProverOptions.GENERATE_MODELS)` | 创建求解环境 |

```java
import org.sosy_lab.java_smt.SolverContextFactory;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;

try (var context = SolverContextFactory.createSolverContext(Solvers.Z3)) {
    var fm = context.getFormulaManager();
    var integers = fm.getIntegerFormulaManager();
    var booleans = fm.getBooleanFormulaManager();
    var bitvectors = fm.getBitvectorFormulaManager();
    var arrays = fm.getArrayFormulaManager();
}
```

## 整数公式

`IntegerFormula`（位于 `org.sosy_lab.java_smt.api.NumeralFormula.IntegerFormula`）表示无界数学整数，运算结果不受固定字长限制，不存在溢出。下表中 `x`、`y` 均为 `IntegerFormula`。

| API | 说明 |
| --- | --- |
| `integers.makeVariable("x")` | 创建或获取名为 `x` 的整数符号变量 |
| `integers.makeNumber(3)` | 创建整数常量公式 |
| `integers.negate(x)` | 取相反数 $-x$ |
| `integers.add(x, y)`、`integers.subtract(x, y)` | 整数加法 $x + y$、减法 $x - y$ |
| `integers.multiply(x, y)` | 整数乘法 $x \times y$ |
| `integers.divide(x, y)`、`integers.modulo(x, y)` | SMT-LIB 欧几里得整除与取模 |
| `integers.equal(x, y)` | 构造相等比较公式 $x = y$ |
| `integers.lessThan(x, y)`、`integers.lessOrEquals(x, y)` | 构造 $x < y$、$x \le y$ |
| `integers.greaterThan(x, y)`、`integers.greaterOrEquals(x, y)` | 构造 $x > y$、$x \ge y$ |

```java
var x = integers.makeVariable("x");
var y = integers.makeVariable("y");
var expr = integers.add(integers.multiply(integers.makeNumber(3), x), y);
var cond = integers.lessThan(expr, integers.makeNumber(10)); // 3 * x + y < 10
```

## 布尔公式

进行比较运算与逻辑联结词时将会返回 `BooleanFormula`。注意构造 `BooleanFormula` 仅在内存中生成表达式树，不会自动加入求解器约束。下表中 `p`、`q` 为 `BooleanFormula`，`a`、`b` 为任意相同类型的公式对象。

| API | 说明 |
| --- | --- |
| `booleans.makeTrue()`、`booleans.makeFalse()` | 布尔真值与假值常量 |
| `booleans.makeBoolean(b)` | 根据 `boolean` 值创建布尔常量 |
| `booleans.makeVariable("p")` | 创建名为 `p` 的布尔符号变量 |
| `booleans.not(p)` | 逻辑非 $\neg p$ |
| `booleans.and(p, q)`、`booleans.and(collection)` | 逻辑与 |
| `booleans.or(p, q)`、`booleans.or(collection)` | 逻辑或 |
| `booleans.implication(p, q)` | 逻辑蕴含 $p \to q$ |
| `booleans.equivalence(p, q)` | 逻辑等价 $p \leftrightarrow q$ |
| `booleans.ifThenElse(p, a, b)` | 条件选择表达式：`p` 为真时取 `a`，否则取 `b` |

```java
var positive = integers.greaterThan(x, integers.makeNumber(0));
var nonPositive = booleans.not(positive);
var absX = booleans.ifThenElse(positive, x, integers.negate(x));
```

## 位向量公式

`BitvectorFormula` 表示固定位宽的二进制位向量，算术运算按固定位宽回绕，适合精确刻画定长整数的溢出、位运算及向零截断除法。涉及符号语义的方法通过 `boolean signed` 参数区分补码有符号运算（`true`）与无符号运算（`false`）。下表中 `x`、`y` 为相同位宽（以 32 位为例）的 `BitvectorFormula`。

| API | 说明 |
| --- | --- |
| `bitvectors.makeVariable(32, "x")` | 创建 32 位位向量符号变量 |
| `bitvectors.makeBitvector(32, 1)` | 创建 32 位位向量常量 |
| `bitvectors.negate(x)` | 按补码取相反数 |
| `bitvectors.add(x, y)`、`bitvectors.subtract(x, y)`、`bitvectors.multiply(x, y)` | 同位宽加、减、乘法（高位截断回绕） |
| `bitvectors.divide(x, y, true)`、`bitvectors.remainder(x, y, true)` | 有符号整除与取余 |
| `bitvectors.not(x)`、`bitvectors.and(x, y)`、`bitvectors.or(x, y)`、`bitvectors.xor(x, y)` | 按位取反、按位与、按位或、按位异或 |
| `bitvectors.shiftLeft(x, y)`、`bitvectors.shiftRight(x, y, true)` | 逻辑左移、算术右移 |
| `bitvectors.equal(x, y)` | 相等比较（返回 `BooleanFormula`） |
| `bitvectors.lessThan(x, y, true/false)`、`bitvectors.lessOrEquals(x, y, true/false)` | 有符号/无符号小于、小于等于 |
| `bitvectors.greaterThan(x, y, true/false)`、`bitvectors.greaterOrEquals(x, y, true/false)` | 有符号/无符号大于、大于等于 |
| `bitvectors.toIntegerFormula(x, true/false)` | 将位向量按有符号/无符号语义转为 `IntegerFormula` |

```java
var max = bitvectors.makeBitvector(32, Integer.MAX_VALUE);
var one = bitvectors.makeBitvector(32, 1);
var min = bitvectors.makeBitvector(32, Integer.MIN_VALUE);
var wraps = bitvectors.equal(bitvectors.add(max, one), min); // 该等式恒成立
```

位向量除法与取余不会自动排除除数为 $0$ 的情形；若语义上不允许除以 $0$，需显式添加非零约束 `booleans.not(bitvectors.equal(y, zero))`。

## 数组公式

`ArrayFormula<TI, TE>` 表示从下标类型 `TI` 到元素类型 `TE` 的函数式映射。`store` 不会原地修改原数组公式，而是返回一个表示写入后状态的新 `ArrayFormula`；SMT 数组本身没有长度概念，如需刻画数组长度或下标越界条件，应使用独立的整数或位向量公式建模。

| API | 说明 |
| --- | --- |
| `FormulaType.IntegerType`、`FormulaType.getBitvectorTypeWithSize(32)` | 获取整数公式类型或指定位宽的位向量公式类型 |
| `arrays.makeArray("a", indexType, elementType)` | 创建名为 `a` 的数组符号变量 |
| `arrays.makeArray(indexType, elementType, defaultValue)` | 创建所有下标处元素初值均为 `defaultValue` 的常量数组公式 |
| `arrays.select(arr, index)` | 读取数组 `arr` 在下标 `index` 处的元素公式 |
| `arrays.store(arr, index, value)` | 返回将 `arr` 在 `index` 处更新为 `value` 后的新数组公式 |
| `arrays.equivalence(arr1, arr2)` | 构造两个数组在所有下标上元素均相等的布尔公式 |

```java
import org.sosy_lab.java_smt.api.FormulaType;

var bv32 = FormulaType.getBitvectorTypeWithSize(32);
var zero = bitvectors.makeBitvector(32, 0);
var initArr = arrays.makeArray(bv32, bv32, zero);
var idx = bitvectors.makeVariable(32, "idx");
var val = bitvectors.makeBitvector(32, 7);
var nextArr = arrays.store(initArr, idx, val);
var readBack = arrays.select(nextArr, idx); // 与 val 相等；initArr 仍保持全 0
```

## 约束求解与模型提取

`ProverEnvironment` 维护一个支持增量压栈（`push`）与弹栈（`pop`）的约束栈。

| API | 说明 |
| --- | --- |
| `prover.addConstraint(p)` | 将布尔公式 `p` 加入当前栈顶约束层 |
| `prover.push()`、`prover.push(p)` | 压入新的约束层（`push(p)` 同时向新层加入约束 `p`） |
| `prover.pop()` | 弹出最近一次 `push` 创建的约束层及其中的全部约束 |
| `prover.isUnsat()` | 检查当前栈中约束是否**不可**全部满足 |
| `prover.getModel()` | 在 `isUnsat()` 返回 `false` 后，获取满足当前约束的模型 `Model` |
| `model.evaluate(formula)` | 在模型中求值某个公式 |

若求解过程发生内部错误或被中断，`isUnsat()` 会抛出 `SolverException` 或 `InterruptedException`。

下面是一个完整的增量求解与模型提取示例：

```java
import org.sosy_lab.java_smt.SolverContextFactory;
import org.sosy_lab.java_smt.SolverContextFactory.Solvers;
import org.sosy_lab.java_smt.api.SolverContext.ProverOptions;

public class IntegerSolveExample {
    public static void main(String[] args) throws Exception {
        try (var context = SolverContextFactory.createSolverContext(Solvers.Z3)) {
            var integers = context.getFormulaManager().getIntegerFormulaManager();
            var x = integers.makeVariable("x");
            var y = integers.makeVariable("y");
            try (var prover = context.newProverEnvironment(ProverOptions.GENERATE_MODELS)) {
                prover.addConstraint(integers.equal(
                        integers.add(x, y), integers.makeNumber(10)));
                prover.addConstraint(integers.equal(
                        integers.subtract(x, y), integers.makeNumber(2)));
                if (!prover.isUnsat()) {
                    try (var model = prover.getModel()) {
                        System.out.println("x = " + model.evaluate(x));
                        System.out.println("y = " + model.evaluate(y));
                    }
                }
                prover.push(integers.lessThan(x, integers.makeNumber(0)));
                System.out.println("unsat with x < 0: " + prover.isUnsat());
                prover.pop();
            }
        }
    }
}
/*
运行上述程序，首次求解得到唯一解 x = 6、y = 4；通过 push 临时加入 x < 0 后 isUnsat() 返回 true；调用 pop() 后恢复为原有的两条等式约束。
*/
```
