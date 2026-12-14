# Erdős problem 52 · Integer sum–product

[Challenge](Challenge.lean) · [Proof](Solution.lean) · [Comparator](comparator.json) · [Disclosure](formalization.yaml) · [中文说明](GUIDE.zh-CN.md)

This branch prepares the [v11 proof](https://github.com/jxzd123452/erdos-52-lean/tree/v11) for a Palomar check. For each real number $0 < \varepsilon < 1$ there exists a constant $C_\varepsilon>0$ such that for every finite set $A\subseteq\mathbb{Z}$,

$$
\max\bigl(\lvert A+A\rvert,\lvert A\cdot A\rvert\bigr)
\;\geq\; C_\varepsilon\,\lvert A\rvert^{2-\varepsilon}.
$$

The constant is chosen before the set. Negative integers, zero and the empty set are allowed. The two images count distinct values. The result addresses [Erdős problem 52](https://www.erdosproblems.com/52) over the integers. Sets of arbitrary real numbers are outside its scope.

## Statement and proof

* [Challenge.lean](Challenge.lean) imports only Mathlib. It states the result using the images of the Cartesian product under addition and multiplication and an explicit real power. The single deliberate `sorry` here belongs to the isolated statement for Comparator.
* [Solution.lean](Solution.lean) gives the same declaration, `Erdos52Registry.integer_sum_product`, by applying the conversion in [Problem.lean](Problem.lean) to `Erdos52.erdos_52` in [Answer.lean](Answer.lean). It does not import the Challenge. The proof development contains no proof holes.
* [Review.lean](Review.lean) checks two formulations and prints the dependencies of several key declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

This port targets Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run from the repository root with elan installed.

~~~sh
lake exe cache get
lake build Challenge Solution Review
lake env lean Solution.lean
~~~

The original [v11 verification logs](https://github.com/jxzd123452/erdos-52-lean/tree/v11/logs) and local copies in [logs](logs) pertain to the original Lean 4.34.1 release. The Palomar workflow checks a different commit. A successful preflight alone does not establish registration or peer review.

## Proof guide

| Step | Modules |
| --- | --- |
| Finite combinatorics and entropy | [V9Foundations](V9Foundations.lean) and [V9Entropy](V9Entropy.lean) |
| Sampling and conditional reduction | [V9](V9.lean) gives sampling extraction and the reduction to two arithmetic inputs. |
| Laurent cancellation | [GenericPort](GenericPort.lean), [GeometricUpper](GeometricUpper.lean) and [Laurent](Laurent.lean) |
| Row selection and reconstruction | [FreshRows](FreshRows.lean), [ShortJets](ShortJets.lean), [JetSystem](JetSystem.lean) and [RowRecovery](RowRecovery.lean) |
| Prime support | [ArithmeticBound](ArithmeticBound.lean), [Scene](Scene.lean), [LayerCost](LayerCost.lean), [CoverScale](CoverScale.lean) and [PrimeCover](PrimeCover.lean) |
| Discharging both hypotheses | [Answer](Answer.lean) supplies the final unconditional integer statement. |

## Provenance

This branch splits the original V9 file into three modules, adopts Lean module headers, and updates the toolchain and dependency pins. The [v11 tag](https://github.com/jxzd123452/erdos-52-lean/releases/tag/v11) preserves the original sources. The earlier Antigravity workspace contributed parts of the definitions, information theory and fourth-product proofs. OpenAI Codex contributed substantially to the mathematical arguments, Lean implementation and submission preparation. The maintainer directed that work. See [formalization.yaml](formalization.yaml) for attribution and review status. No priority or independent human review is claimed.

The project is distributed under [Apache-2.0](LICENSE). The OAI source tree comes from [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). [OPENAI-SOURCES.txt](OPENAI-SOURCES.txt) lists the original upstream Git blobs. [OPENAI-LICENSE.txt](OPENAI-LICENSE.txt) is the upstream license. [PORT.md](PORT.md) describes the compatibility edits to the original source.
