# Erdős #52 · Integer sum–product in Lean 4

[Statement](Problem.lean) · [Main theorem](Answer.lean#L25) · [Verification](Review.lean) · [Proof guide in Chinese](GUIDE.zh-CN.md)

This project formalizes the integer version of [Erdős problem 52](https://www.erdosproblems.com/52). For every real $0 < \varepsilon < 1$ there is a constant $C_\varepsilon>0$ such that every finite set $A\subseteq\mathbb{Z}$ satisfies

$$
\max\bigl(\lvert A+A\rvert,\lvert A\cdot A\rvert\bigr)
\;\geq\; C_\varepsilon\,\lvert A\rvert^{2-\varepsilon}.
$$

The constant is chosen before the set. The statement includes negative integers, zero and the empty set. The theorem `Erdos52.sum_product_all_positive` allows every positive exponent loss when the set is nonempty.

## What to review

| File | What to check |
| --- | --- |
| [Problem.lean](Problem.lean) | The target imports only Mathlib. `Statement` uses pointwise set operations. `Direct` takes the images of the Cartesian product under integer addition and multiplication and uses `Real.rpow`. |
| [Answer.lean](Answer.lean) | `Erdos52.erdos_52` gives the final theorem. The earlier reductions are applied with their hypotheses discharged. |
| [Review.lean](Review.lean) | `IntegerSumProductCheck.checked_statement` supplies the proof at the independently defined target type. `checked_direct` proves the explicit image formulation. |

The integer statement can also be compared with [Formal Conjectures, problem 52](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/52.lean). The real-set variant is outside the scope of this repository.

## Reproduce the Lean checks

Install [elan](https://github.com/leanprover/elan) and run these commands at the repository root. The [toolchain](lean-toolchain) pins Lean 4.34.1 and the [manifest](lake-manifest.json) pins Mathlib and its dependencies.

~~~sh
lake exe cache get
lake build SumProduct Review
lake env lean -DwarningAsError=true Review.lean
~~~

The first build compiles the required OpenAI modules from source. The expected axiom reports for the main theorem and both target checks list only `propext`, `Classical.choice` and `Quot.sound`.

To replay the main theorem and its imports from an empty environment using Lean's own kernel, run

~~~sh
lake env leanchecker --fresh --verbose Answer
~~~

The [local verification record](logs/Erdos52-v11-verification.txt), [review build](logs/reviewV11.log) and [kernel replay log](logs/Erdos52-v11-kernel.log) document the v11 checks. No independent Comparator or nanoda check, external peer review or priority determination is claimed.

## How the proof fits together

| Step | Main declaration or file |
| --- | --- |
| Finite sampling and conditional reduction | [V9.lean](V9.lean) contains `Erdos52.sampling_extraction` and `Erdos52.integer_sum_product_of_geometry`. The historical filename is kept because the proof imports this module. |
| Cancellation for Laurent polynomials | [GenericPort.lean](GenericPort.lean), [ChartDet.lean](ChartDet.lean) and [GeometricUpper.lean](GeometricUpper.lean) lead to `Erdos52.laurent_cancellation` in [Laurent.lean](Laurent.lean). |
| Row selection and recovery | [FreshRows.lean](FreshRows.lean), [RowFlag.lean](RowFlag.lean), [ShortJets.lean](ShortJets.lean) and [RowRecovery.lean](RowRecovery.lean) construct a bounded-order system of normalized derivatives. |
| The common prime support bound | [ArithmeticBound.lean](ArithmeticBound.lean), [Scene.lean](Scene.lean), [LayerCost.lean](LayerCost.lean) and [CoverScale.lean](CoverScale.lean) lead to `Erdos52.Cover.covering` in [PrimeCover.lean](PrimeCover.lean). |
| Final integer bound | [Answer.lean](Answer.lean) combines the results and treats the empty set separately. |

## Source and attribution

The main development uses 30 project modules. The statement and review add two more. The initial definitions and parts of the information theory and fourth-product arguments were adapted from an earlier Antigravity workspace. The development and review materials were prepared with assistance from OpenAI Codex.

[OAI/](OAI/) contains 585 unchanged upstream Lean modules from [OpenAI math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). See the [upstream license](OPENAI-LICENSE.txt), [Git object list](OPENAI-SOURCES.txt) and [source comparison log](logs/verified11.log). The license file describes the upstream OpenAI material.

[imports.json](imports.json) records direct dependencies. [SOURCE.sha256](SOURCE.sha256) covers the 617 Lean modules and three build files from the verified v11 development. The original v11 archive hash in the verification record refers to the original source package. A Git checkout has different documentation and omits the duplicate combined proof.
