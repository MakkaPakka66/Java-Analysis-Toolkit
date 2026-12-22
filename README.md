# Java Analysis Toolkit

一个基于 **Tai-e + JavaSMT + Z3** 的 Java 程序分析工具集。除了课程要求的符号分析、指针分析和联合分析外，还提供面向普通 Java 源码的 **路径见证生成器**：无需插入任何标记，指定静态入口方法和目标源码行，即可尝试生成触发该行的入口参数。

项目报告见 [REPORT.md](REPORT.md)，其中包含算法设计、验证结果、复杂度和适用边界。

## 核心能力

| 能力 | 输入 | 输出 | 典型用途 |
| --- | --- | --- | --- |
| 通用路径见证生成 | 未标注 Java 文件、静态方法名、目标行号 | 触发目标行的具体参数，或 `unreachable` | 测试输入生成、分支覆盖、路径探索 |
| 符号分析 | Tai-e IR / 课程符号查询 | `+`、`-`、`0`、`+0`、`-0`、`+-0` | 变量范围理解、符号性质检查 |
| Andersen 指针分析 | Tai-e IR / 课程指向查询 | 可能指向的抽象对象集合 | 别名分析、字段与数组数据流理解 |
| 联合分析 | 整数与引用 IR | 符号和指向结果 | 字段分析、数组首元素分析、精确虚调用分派 |
| 数组符号执行 | `int` 与一维 `int[]` 方法 | 可正常返回的数组/整数见证 | 含边界条件的测试生成 |

## 快速开始：分析未标注 Java 程序

### 环境要求

推荐 Docker；也可以直接使用本机 **JDK 17+、Python 3.8+ 和 Make**。Z3 的 Java 依赖与原生库由 Gradle 管理。

### 1. 构建

```bash
cd handout
./run_build.sh
```

### 2. 生成整数方法的路径见证

示例 [examples/Algorithms.java](examples/Algorithms.java) 中的 `absoluteDifference(int a, int b)` 没有使用任何课程标记。让第 9 行 `return b - a` 成为目标：

```bash
cd handout
sh ./analyze.sh ../examples/Algorithms.java absoluteDifference 9
```

本次 Docker 验证输出：

```text
line 9: 0 1
```

两个整数依次对应 `a`、`b`。当输出不是 `unreachable` 时，给出的输入满足目标路径约束；若存在正常返回见证，工具优先选择正常返回的输入。

### 3. 生成数组方法的路径见证

`firstPositive(int[] values)` 的目标为第 15 行 `return i + 1`：

```bash
cd handout
sh ./analyze.sh ../examples/Algorithms.java firstPositive 15 b2
```

输出形如：

```text
line 15: [<元素1>, <元素2>, ...]
```

B2 模式会继续执行到入口方法正常返回，因此不会把“到达目标后发生负长度分配或越界访问”的路径误报为有效测试输入。

### `analyze.sh` 接口

```text
sh ./analyze.sh <Input.java> <static-method> <target-line> [b1|b2]
```

- `Input.java`：包含公开顶层类的单个 Java 源文件；文件名与类名一致，支持同文件嵌套类。
- `static-method`：入口静态方法名。当前建议使用不重载的方法名。
- `target-line`：待覆盖的源码行，必须能在 Tai-e IR 中找到对应语句。
- `b1`：默认值，入口参数为 `int`；到达目标即可记录见证，并优先选择正常返回见证。
- `b2`：入口参数为 `int` 或一维 `int[]`，见证必须经过目标并正常返回。

可通过 `JAVA` 和 `JAVAC` 环境变量指定本机 Java 工具路径。

## 使用 Docker

在仓库根目录构建镜像：

```bash
docker build -t java-analysis-tool .
```

构建分析器并保留 Gradle 缓存：

```bash
docker run --rm \
  -v "$PWD:/workspace" \
  -v java-analysis-gradle:/opt/gradle-cache \
  -w /workspace/handout \
  java-analysis-tool ./run_build.sh
```

运行示例：

```bash
docker run --rm \
  -v "$PWD:/workspace" \
  -w /workspace/handout \
  java-analysis-tool sh ./analyze.sh ../examples/Algorithms.java absoluteDifference 9
```

Windows Git Bash 若遇到挂载路径被自动改写，可在 `docker run` 前添加 `MSYS_NO_PATHCONV=1`。

## 通用分析范围

当前通用入口特别适合算法方法与分支覆盖测试：

- 整数常量、变量、取负、加、减、乘及大小/等值比较；
- `if`、`switch`、循环和静态方法调用；
- 一维 `int[]` 的创建、长度、读写、别名、参数和返回值；
- 入口整数范围 `[-10000, 10000]`，入口数组长度 `[0, 20]`，元素范围 `[-10000, 10000]`；
- 单路径回边最多展开 128 次，除入口外最多展开四层调用。

它是一个**有界符号执行工具**，不是完整 JDK 语义引擎。反射、并发、原生方法、通用对象数组和完整异常语义不在当前范围内；超出循环/调用界限时，`unreachable` 表示“未在界限内找到见证”。详细限制见 [项目报告](REPORT.md#9-正确性边界与局限性)。

## 课程分析器

仓库保留 A1—A5 与 B1—B2 的课程兼容入口和公开测试：

| 任务 | 实现 | 说明 |
| --- | --- | --- |
| A1/A2 | `SignAnalysis` | 过程内/过程间符号分析、三次调用点上下文、条件压缩 |
| A3/A4 | `PointerAnalysis` | 流非敏感 Andersen、字段敏感、数组粉碎、CHA、两次调用点克隆 |
| A5 | `CombinedAnalysis` | 符号/指向联合分析、数组首元素槽、指向集驱动分派 |
| B1/B2 | `SymbolicExecution` | Z3 路径约束、符号堆、模型提取，也支持上述通用行号模式 |

运行全部公开回归：

```bash
cd handout
make a1 a2 a3 a4 a5 b1 b2
```

本轮 Docker 验证结果：**105/105 个公开用例通过，原始分 210/210**。详细边界回归与通用示例结果见 [项目报告](REPORT.md#8-验证方案与结果)。

课程任务原始说明位于 [docs/](docs/)，评测接口见 [grader-README.md](grader-README.md)。

## 仓库结构

```text
.
├── examples/                    # 无课程标记的可运行示例
├── handout/
│   ├── analyze.sh               # 通用路径见证 CLI
│   ├── run_build.sh             # 完整构建入口
│   ├── run_test.sh              # 课程单用例兼容入口
│   ├── tests/                   # A1—B2 公开回归
│   └── Tai-e/src/main/java/pku/ # 分析器实现
├── docs/                        # 课程要求与实现说明
├── grader/                      # 课程公开判分工具
├── Dockerfile                   # 可复现运行环境
├── REPORT.md                    # 人类可读项目报告
└── README.md                    # 项目主页
```

## 提交包

生成课程兼容提交包，同时包含项目报告：

```bash
cd handout
make package
```

输出为仓库根目录的 `submission.tar.gz`，不包含构建缓存、临时目录或 `grader/`。

## 整理并上传到自己的 GitHub

当前仓库的 `origin` 指向课程模板。上传前可由你执行以下操作；工具不会自动创建远程仓库、提交或推送：

```bash
# 将课程模板保留为 upstream
git remote rename origin upstream

# 先在自己的 GitHub 账号下创建空仓库，再设置新的 origin
git remote add origin <你的-GitHub-仓库地址>

git add .
git commit -m "Implement Java program analysis toolkit"
git push -u origin main
```

本地 AI 交接记录、临时测试、构建产物和结果日志已通过 `.gitignore` 排除。若希望以开源许可证授权他人复用，请在上传前选择并添加适合你的 `LICENSE`；Tai-e 的第三方许可证文本位于 `handout/Tai-e/COPYING` 和 `handout/Tai-e/COPYING.LESSER`。
