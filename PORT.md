# Port of the v11 development

The starting point is [v11](https://github.com/jxzd123452/erdos-52-lean/tree/67a22bf6cdb6f6bd178eb767e6d0948750d474d6), built with Lean 4.34.1. This branch targets Lean 4.35.0 and the corresponding Mathlib release. The original tag remains available for comparison.

## Project files

* The project modules use Lean's module system with exported statements, imports and definition bodies as required by downstream files.
* The long V9 file was split at the ends of the FourthProduct and Direction sections into V9Foundations, V9Entropy and V9. The theorem names are unchanged.
* Challenge and Solution present the same target. Only Challenge has the statement placeholder. The separate proof imports Problem and Answer.
* The project keeps the v11 implicit-parameter and typeclass synthesis options for SumProduct and Review. Both libraries and Solution treat warnings as errors. GreedyBasis uses the current import for the lexicographic order on products. The OAI library retains its original warning policy.
* The files in logs are historical v11 records. The current SOURCE.sha256 lists this branch's Lean sources, Lake inputs, Comparator configuration, metadata and licence.

## Upstream code

[OPENAI-SOURCES.txt](OPENAI-SOURCES.txt) lists the original Git blob hashes at [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). Changed files include a port notice. The upstream licence is retained.

* [Arith/Place/Defs.lean](OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean) uses the equivalence of finite generation of an additive group and of the corresponding monoid, and the equivalence with finiteness as an integer module. This replaces two calls to the removed instance name in the proofs of positivity of ramification index and inertia degree.
* [Arith/Place/Value.lean](OAI/NumberTheory/Transcendence/Arith/Place/Value.lean) applies the logarithm-of-exponential identity directly in the normalized absolute value calculation.
* [Schanuel/TensorHeight/FiniteGeneration.lean](OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean) obtains the finite generating set through the current submonoid equivalence.
* [Shared/Batcher.lean](OAI/NumberTheory/Transcendence/Shared/Batcher.lean) uses associativity and cancellation of natural-number XOR in the two partner lemmas.
* [JetCounting/MonomialCosts.lean](OAI/NumberTheory/Vojta/Geometry/JetCounting/MonomialCosts.lean) explicitly imports the Mathlib module supplying the finite generation criterion for submodules.
* [Geo/Spectral/Basic.lean](OAI/NumberTheory/Transcendence/Geo/Spectral/Basic.lean) explicitly imports the topological synonym lemmas used to transport compactness.
* [LogDifferential/Elimination.lean](OAI/NumberTheory/Vojta/Geometry/LogDifferential/Elimination.lean) supplies the induction motive by name in the finite-adjoin induction theorem.
* [Tensor/Diagonal/HostCargo.lean](OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean) imports the finite-set maximization lemma explicitly.
* [Schanuel/TensorHeight/Weights.lean](OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean) converts both directions of the submonoid finite generation criterion through the updated Mathlib equivalence.
