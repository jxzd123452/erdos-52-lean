# Erdős 第 52 号问题 · 整数和积界

本仓库收录第 11 版的模块化 Lean 4 证明。主定理在 [Answer.lean](Answer.lean) 中，名称为 `Erdos52.erdos_52`。对于每个实数 0 < ε < 1，存在只依赖于 ε 的 C > 0，使所有有限整数集 A 满足

**max(|A+A|, |A·A|) ≥ C |A|^(2−ε)。**

集合可以含负数和零，也允许空集。`Erdos52.sum_product_all_positive` 还给出所有 ε > 0 的版本，该版本要求 A 非空。工程没有处理任意实数集的版本。

## 一分钟找到结论

* [Answer.lean](Answer.lean) 把采样、Laurent 消去、共同素数支撑覆盖和最终的整数界连接起来。首次阅读可以直接从这个文件开始。
* [Problem.lean](Problem.lean) 只导入 Mathlib，单独写出题意。`Statement` 用逐点运算，`Direct` 用 A × A 上整数加法和乘法的像，右边的实数幂明确写成 `Real.rpow`。
* [Review.lean](Review.lean) 引入题面与证明，分别核验这两个命题。查看[最终类型及公理](logs/Answer.log)和[独立题面检查](logs/reviewV11.log)。
* [V9.lean](V9.lean) 和 [Laurent.lean](Laurent.lean) 的注释描述阶段性结论。前者还接收两个前提，后者还接收一个。最后的 [PrimeCover.lean](PrimeCover.lean) 证明了剩余前提，主定理中已经没有这些参数。

## 如何复现

安装 elan，在含有 `lakefile.toml` 的工程根目录依次执行

~~~sh
lake exe cache get
lake build SumProduct Review
lake env lean -DwarningAsError=true Review.lean
~~~

首次构建会拉取固定版本的 Mathlib 并编译随附的 OpenAI 依赖。本地模块按警告视为错误的设置构建。编译器与构建缓存由本地环境提供。

如果下载了原始 v11 压缩包，可在解压后的工程根目录完成上述构建，再单独核验包内的合并文件。

~~~sh
lake env lean -DwarningAsError=true combined/Erdos52Complete.lean
~~~

合并文件汇集了 30 个本地主证明模块，仍需 Mathlib 和 OAI。它与模块版定义了同名定理，应分开检查。

进一步的内核重放可运行

~~~sh
lake env leanchecker --fresh --verbose Answer
~~~

这个命令用同一版本的 Lean 内核从空环境重放 Answer 及其依赖。[重放日志](logs/Erdos52-v11-kernel.log) 记录了退出码和耗时。[核验摘要](logs/Erdos52-v11-verification.txt) 中的 SHA-256 对应原始发布压缩包。仓库里的 [源码校验清单](SOURCE.sha256) 覆盖 617 个 Lean 模块和 3 个构建文件。

## 证明路线

### 1. 将整数界归约到三个输入

[V9.lean](V9.lean) 汇集前期的有限组合、信息论和采样证明。可检索 `integer_sum_product_of_sampling_and_geometry` 查看三个输入的关系，检索 `sampling_extraction` 查看已经证明的采样结论。先在正有理数上的平移、伸缩重叠问题中建立估计，再返回所有有限整数集。

### 2. Laurent 消去

对固定 Laurent 多项式指定一个要保留的单项式。对每个其他单项式，选一个指数不同的变量，使用算子 Xⱼ∂/∂Xⱼ − bⱼ 消去这一项。最终得到目标单项式的非零常数倍。沿这条有限序列相减赋值，能将局部抵消深度控制在相邻多项式的最大赋值差与一个固定误差之内。

如果任意多批样本都没有共同多项式关系，把有限个非消失条件乘在一起，便可在有理数超积中选取代数独立的样本。每批替换一个坐标，对数雅可比行列式等于各批消去比值的乘积。不同素数可以选择不同的替换。对每个素数，所有批次合并后只扣除一次 log p。批数足够大时，由局部抵消得到的下界超过由对数雅可比定理得到的上界。

这条路线的重点是 [GenericPort.lean](GenericPort.lean)、[ChartDet.lean](ChartDet.lean)、[PrimePlace.lean](PrimePlace.lean)、[GeometricUpper.lean](GeometricUpper.lean) 和 [Laurent.lean](Laurent.lean)。

### 3. 共同素数支撑覆盖

固定坐标数 r 与常数 C。假设没有统一的超平面覆盖界，就能对每个 n 选一个集合，无法用 n 个非零齐次线性方程覆盖。前面有限行坐标生成的域在超积中的相对代数闭包可数。枚举该域上的线性方程，第 n 个集合中的点可以避开前 n 个有效方程。逐行重复，可使新一行的坐标在前面各行的相对代数闭包上线性独立。

按行选择微分基，后面各行的方向对先前坐标作用为零。对一条假设存在的线性关系，用一个非零系数归一化，再求导，可以少掉一个可能非零的系数。这说明长度至多为 r 的微分词已经足以生成满秩系统。将各列除以原坐标后，用克拉默法则恢复坐标。

每行最多改动一个基坐标。三角行列式将所选的各行对数导数相乘。借助有界次数的算术雅可比定理，在每个有理数位选择有利的行，可以同时控制所有行的对数导数高度。最初的共同素数支撑只需整体计算一次。之后每层使用前一层的高度控制新增的素数。恢复所需的层数由 r 决定。

写 L 为行数，W 为共同素数支撑的自然对数权重，H 为所有坐标的自然对数高度之和再加 L。工程证明 LW ≤ 2CH。另一方面，对任意 δ > 0，最终有 H ≤ L + Q(r)(2W + L + δH)。先取 L > 16Q(r)C，再取 δ = 1/(4Q(r))，与 H 趋于无穷矛盾。

对应源码包括 [Fresh.lean](Fresh.lean)、[FreshRows.lean](FreshRows.lean)、[RowFlag.lean](RowFlag.lean)、[ShortJets.lean](ShortJets.lean)、[RowRecovery.lean](RowRecovery.lean)、[FlagChart.lean](FlagChart.lean)、[Scene.lean](Scene.lean)、[LayerCost.lean](LayerCost.lean)、[CoverScale.lean](CoverScale.lean) 和 [PrimeCover.lean](PrimeCover.lean)。

## 来源和核验边界

Lean 固定为 4.34.1。[OpenAI 的源码](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) 只取本证明所需的 585 个模块，未修改，另附[许可证](OPENAI-LICENSE.txt)和[文件哈希](OPENAI-SOURCES.txt)。项目的初始定义、信息论及第四乘积部分沿用了早期 Antigravity 工作区的成果。形式化及复核材料由 OpenAI Codex 协助完成。

当前记录来自本地 Lean 构建、公理检查和内核重放，尚未使用 Comparator 或 nanoda 进行独立核验，未主张优先权或通过同行评议。公开题面可参看 [Erdős Problems](https://www.erdosproblems.com/52) 和 [Formal Conjectures 的整数命题](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/52.lean)。
