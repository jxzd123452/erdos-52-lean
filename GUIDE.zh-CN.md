# Erdős 第 52 号问题的 Palomar 登记分支

这里处理有限整数集，允许负数、零和空集。每个满足 0 < ε < 1 的实数 ε 对应一个正数 C。选定 C 后，对于所有有限整数集 A，和集与积集的大小中至少有一个达到 C |A|^(2−ε)。

- [独立题面](Challenge.lean) 只导入 Mathlib。为让 Comparator 独立比对，这里按模板有一个故意保留的占位符。
- [完整解答](Solution.lean) 的同名定理使用 [Answer.lean](Answer.lean) 和 [Problem.lean](Problem.lean)，不导入题面。证明部分不含占位符。
- [正式元数据](formalization.yaml) 记录来源、署名、自动化工具和审阅范围。
- [v11 存档](https://github.com/jxzd123452/erdos-52-lean/releases/tag/v11) 保留提交前原版。仓库中 logs 目录的记录属于该版。登记分支另用 Lean 4.35.0 和相应的 Mathlib。

复现命令与证明路线见 [README](README.md)。正式登记以 Palomar 公开条目为准。
