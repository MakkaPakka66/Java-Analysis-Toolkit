# A1 实现与运行

采用仓库自带的 Tai-e 框架，在 Docker 中使用课程 Dockerfile 提供的
JDK 17、Python 和 Make，Windows 无需另外安装这些构建工具。

在仓库根目录的 PowerShell 中依次运行（先启动 Docker Desktop）：

```powershell
.\lab.cmd Setup
.\lab.cmd Build
.\lab.cmd A1
```

`Setup` 构建名为 `sa-lab-env` 的镜像并检查工具版本。
开发命令把当前仓库挂载到容器 `/workspace`，构建产物保留在本地，
Gradle 下载缓存保留在 Docker 卷 `sa-lab-gradle-cache` 中。
修改 Java 代码后重新执行 `Build` 和 `A1` 即可。
`lab.cmd` 调用 `lab.ps1`，只为这一次 PowerShell 进程设置执行策略，
无需修改系统的全局脚本执行策略。

进入交互环境：`.\lab.cmd Shell`。
生成提交包：`.\lab.cmd Package`，输出为仓库根目录的 `submission.tar.gz`。

正式隔离评测使用 README 中的命令：

```powershell
python grader/grade_submission.py --submission handout --cases handout/tests --profile a1 --output results/a1
```

## 算法

`handout/Tai-e/src/main/java/pku/Sign.java` 定义六种符号值及内部底元素。
合并为集合并集，没有单独的“正或负”元素，因此正与负的合并是 `+-0`。
加减乘除、取余和一元负号使用课程符号传递规则；整数除法的结果可能为零，
余数的符号跟随被除数且也可能为零。`args.length` 为 `+0`。

`SignAnalysis.java` 从 `World.get().getMainMethod().getIR()` 读取入口 IR，
按顺序执行边、条件跳转边和无条件跳转边传播事实。每条语句保存输入事实；
只有事实变化时才把后继加入工作列表。有限符号域保证循环达到不动点。
赋值覆盖被赋值变量的旧符号，其余变量保持不变。
`break` 和 `continue` 在 IR 中已经表示为跳转，因此自然参与同一个求解过程。

A1 只要求分支两侧参与合并；当前统一求解器还会执行 A2 的条件压缩，
这是评测允许的更精确结果。运算按课程符号表处理，不额外建模 Java `int` 溢出。
收敛后在 `Benchmark.testSign` 调用前读取输入事实，通过原有 `CourseResult`
按查询编号排序输出。当前入口还会按任务分派到过程间符号分析、指针分析、
联合分析和符号执行；完整设计见仓库根目录的 `REPORT.md`。

## 验证结果

正式 Docker 隔离评测通过全部 15 个公开用例，总分 `30/30`。
详细报告位于仓库根目录的 `results/a1/report.json`，各用例输出和日志
也保存在同一目录下。
