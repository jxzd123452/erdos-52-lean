/-
Integer sum–product. Two geometric hypotheses remain. Sampling is proved.
Search for "theorem joint_smoothing" for the finite-set result.
Search for "theorem sampling_extraction" for the unconditional sampling result.
Search for "theorem conditional_sum_product" for the conditional reduction.
An unconditional proof of the integer sum–product conjecture is not claimed.

Port to Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
This file needs no other project sources. Run it in the pinned Mathlib environment.
Source sections preserve module names. The last lines print the theorem types
and report their dependencies.
Defs, InfoTheory and FourthProduct are adapted from the Antigravity workspace.
The formalization was developed with assistance from OpenAI Codex.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/- Erdos52/Defs.lean -/
section SourceDefs
/-!
# Core Definitions for the Erdős 52 Conditional Sum-Product Lower Bound

This file defines the finite sets, valuations and arithmetic predicates used in the
conditional reduction for every exponent `2 - ε` with `0 < ε < 1`.

* Sumsets and product sets on `Finset`, and the reduction from arbitrary nonempty finite sets of
  integers to large sets of positive integers (`pos_integer_reduction`).
* Complete prime-valuation vector `valVec : ℚ → (ℕ →₀ ℤ)` and its additivity on `ℚˣ`.
* Projective logarithmic height `ratTupleHeight` (base 2) on `Fin r → ℚ`, prime support
  `primeSupp`, and prime weight `commonPrimeWeight`, along with the bound
  `primeWeight_le_two_mul_height`.
* High-overlap additive and multiplicative displacement sets `addOverlap`, `mulOverlap`.
* Non-degenerate linear equations `IsNonDegenerate`, linear general position `IsGeneralPosition`,
  and the concrete statement of Theorem 2.1 (`CommonPrimeSupportGeneralPosition`).
-/

open scoped BigOperators Classical

namespace Erdos52

section SumProd

variable {α : Type*} [DecidableEq α]

/-- Sumset `A + A` as a `Finset`. -/
def sumset [Add α] (A : Finset α) : Finset α :=
  (A ×ˢ A).image (fun p => p.1 + p.2)

/-- Product set `A * A` as a `Finset`. -/
def prodset [Mul α] (A : Finset α) : Finset α :=
  (A ×ˢ A).image (fun p => p.1 * p.2)

/-- Cross product set `A * B` as a `Finset`. -/
def crossProd [Mul α] (A B : Finset α) : Finset α :=
  (A ×ˢ B).image (fun p => p.1 * p.2)

/-- Cross sumset `A + B` as a `Finset`. -/
def crossSum [Add α] (A B : Finset α) : Finset α :=
  (A ×ˢ B).image (fun p => p.1 + p.2)

lemma mem_sumset [Add α] {A : Finset α} {s : α} :
    s ∈ sumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = s := by
  simp only [sumset, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ⟨ha, hb⟩, h⟩⟩

lemma mem_prodset [Mul α] {A : Finset α} {p : α} :
    p ∈ prodset A ↔ ∃ a ∈ A, ∃ b ∈ A, a * b = p := by
  simp only [prodset, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ⟨ha, hb⟩, h⟩⟩

lemma sumset_mono [Add α] {A B : Finset α} (h : A ⊆ B) : sumset A ⊆ sumset B :=
  Finset.image_subset_image (Finset.product_subset_product h h)

lemma prodset_mono [Mul α] {A B : Finset α} (h : A ⊆ B) : prodset A ⊆ prodset B :=
  Finset.image_subset_image (Finset.product_subset_product h h)

lemma sumset_card_pos [Add α] {A : Finset α} (hA : A.Nonempty) : 1 ≤ (sumset A).card := by
  rcases hA with ⟨a, ha⟩
  exact Finset.card_pos.mpr ⟨a + a, mem_sumset.mpr ⟨a, ha, a, ha, rfl⟩⟩

lemma sumset_neg_card (A : Finset ℤ) :
    (sumset (A.image (fun x => -x))).card = (sumset A).card := by
  have h : sumset (A.image (fun x => -x)) = (sumset A).image (fun x => -x) := by
    ext s
    simp only [mem_sumset, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, by ring⟩
  rw [h, Finset.card_image_of_injective _ neg_injective]

lemma prodset_neg_card (A : Finset ℤ) :
    (prodset (A.image (fun x => -x))).card = (prodset A).card := by
  have h : prodset (A.image (fun x => -x)) = prodset A := by
    ext s
    simp only [mem_prodset, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, by ring⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, by ring⟩
  rw [h]

lemma sumset_cast_rat_card (A : Finset ℤ) :
    (sumset (A.image (fun x : ℤ => (x : ℚ)))).card = (sumset A).card := by
  have h : sumset (A.image (fun x : ℤ => (x : ℚ))) = (sumset A).image (fun x : ℤ => (x : ℚ)) := by
    ext s
    simp only [mem_sumset, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by push_cast; rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : ℚ), ⟨a, ha, rfl⟩, (b : ℚ), ⟨b, hb, rfl⟩, by push_cast; rfl⟩
  rw [h, Finset.card_image_of_injective _ Int.cast_injective]

lemma prodset_cast_rat_card (A : Finset ℤ) :
    (prodset (A.image (fun x : ℤ => (x : ℚ)))).card = (prodset A).card := by
  have h : prodset (A.image (fun x : ℤ => (x : ℚ))) = (prodset A).image (fun x : ℤ => (x : ℚ)) := by
    ext s
    simp only [mem_prodset, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, by push_cast; rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : ℚ), ⟨a, ha, rfl⟩, (b : ℚ), ⟨b, hb, rfl⟩, by push_cast; rfl⟩
  rw [h, Finset.card_image_of_injective _ Int.cast_injective]

/-- **Section 1.1 Reduction**: Any finite set `A ⊂ ℤ` of size `n ≥ 3` yields a positive-integer
set `A' ⊂ ℤ_{>0}` of size `≥ n / 3` whose sumset and product set are no larger than those of `A`. -/
theorem pos_integer_reduction (A : Finset ℤ) (hA : 3 ≤ A.card) :
    ∃ A' : Finset ℤ,
      (∀ x ∈ A', 0 < x) ∧
      A.card ≤ 3 * A'.card ∧
      (sumset A').card ≤ (sumset A).card ∧
      (prodset A').card ≤ (prodset A).card := by
  let Apos := A.filter (fun x => 0 < x)
  let Aneg := A.filter (fun x => x < 0)
  have hcover : A ⊆ Apos ∪ Aneg ∪ {0} := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Apos, Aneg]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact Or.inl (Or.inr ⟨hx, hlt⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inl ⟨hx, hgt⟩)
  have hcard : A.card ≤ Apos.card + Aneg.card + 1 := by
    calc A.card ≤ (Apos ∪ Aneg ∪ {0}).card := Finset.card_le_card hcover
      _ ≤ (Apos ∪ Aneg).card + ({0} : Finset ℤ).card := Finset.card_union_le _ _
      _ ≤ Apos.card + Aneg.card + 1 := by
          have := Finset.card_union_le Apos Aneg
          simp only [Finset.card_singleton]
          omega
  by_cases hle : Aneg.card ≤ Apos.card
  · refine ⟨Apos, fun x hx => (Finset.mem_filter.mp hx).2, by omega,
      Finset.card_le_card (sumset_mono (Finset.filter_subset _ A)),
      Finset.card_le_card (prodset_mono (Finset.filter_subset _ A))⟩
  · let Aneg' := Aneg.image (fun x => -x)
    have hcard_eq : Aneg'.card = Aneg.card := Finset.card_image_of_injective _ neg_injective
    refine ⟨Aneg', ?_, by omega, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have := (Finset.mem_filter.mp hy).2
      omega
    · rw [sumset_neg_card]
      exact Finset.card_le_card (sumset_mono (Finset.filter_subset _ A))
    · rw [prodset_neg_card]
      exact Finset.card_le_card (prodset_mono (Finset.filter_subset _ A))

/-- Reduction from arbitrary nonempty `A : Finset ℤ` to the asymptotic positive-integer bound. -/
theorem reduce_int_to_large_pos {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (hpos : ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ A : Finset ℤ,
      n₀ ≤ A.card → (∀ x ∈ A, 0 < x) →
      (A.card : ℝ) ^ α ≤ max ((sumset A).card : ℝ) ((prodset A).card : ℝ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : Finset ℤ, A.Nonempty →
      c₀ * (A.card : ℝ) ^ α ≤ max ((sumset A).card : ℝ) ((prodset A).card : ℝ) := by
  rcases hpos with ⟨n₀, hn₀3, hpos⟩
  have hn₀_pos : (0 : ℝ) < (3 * n₀ : ℝ) := by positivity
  refine ⟨((3 * n₀ : ℝ) ^ (2 : ℝ))⁻¹, by positivity, fun A hAne => ?_⟩
  by_cases hbig : 3 * n₀ ≤ A.card
  · have hA3 : 3 ≤ A.card := by omega
    rcases pos_integer_reduction A hA3 with ⟨A', hA'pos, hcard3, hS, hP⟩
    have hn₀A' : n₀ ≤ A'.card := by omega
    have hbound := hpos A' hn₀A' hA'pos
    have hA'R : (A.card : ℝ) / 3 ≤ (A'.card : ℝ) := by
      have : (A.card : ℝ) ≤ 3 * (A'.card : ℝ) := by exact_mod_cast hcard3
      linarith
    have hA_pos : (0 : ℝ) ≤ (A.card : ℝ) / 3 := by positivity
    have hpow1 : ((A.card : ℝ) / 3) ^ α ≤ (A'.card : ℝ) ^ α :=
      Real.rpow_le_rpow hA_pos hA'R hα0
    have hpow2 : ((A.card : ℝ) / 3) ^ α = (A.card : ℝ) ^ α / (3 : ℝ) ^ α :=
      Real.div_rpow (Nat.cast_nonneg _) (by positivity) α
    have h3le : (3 : ℝ) ^ α ≤ (3 * n₀ : ℝ) ^ (2 : ℝ) := by
      calc (3 : ℝ) ^ α ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα2
        _ ≤ (3 * n₀ : ℝ) ^ (2 : ℝ) := by
            apply Real.rpow_le_rpow (by positivity)
            have : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (show 1 ≤ n₀ by omega)
            linarith
            norm_num
    have hmax_mono : max ((sumset A').card : ℝ) ((prodset A').card : ℝ) ≤
        max ((sumset A).card : ℝ) ((prodset A).card : ℝ) := by
      apply max_le_max <;> exact_mod_cast (by assumption)
    have hc : ((3 * n₀ : ℝ) ^ (2 : ℝ))⁻¹ * (A.card : ℝ) ^ α ≤ (A.card : ℝ) ^ α / (3 : ℝ) ^ α := by
      rw [div_eq_mul_inv, mul_comm ((A.card : ℝ) ^ α)]
      gcongr
    linarith [hbound, hpow1, hpow2, hmax_mono, hc]
  · have hA_lt : (A.card : ℝ) ≤ (3 * n₀ : ℝ) := by exact_mod_cast (show A.card ≤ 3 * n₀ by omega)
    have hS1 : (1 : ℝ) ≤ (sumset A).card := by exact_mod_cast sumset_card_pos hAne
    have hpow : (A.card : ℝ) ^ α ≤ (3 * n₀ : ℝ) ^ (2 : ℝ) := by
      calc (A.card : ℝ) ^ α ≤ (3 * n₀ : ℝ) ^ α :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hA_lt hα0
        _ ≤ (3 * n₀ : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by
              have : (3 : ℝ) ≤ (3 * n₀ : ℝ) := by
                have : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (show 1 ≤ n₀ by omega)
                linarith
              linarith) hα2
    have hmul : ((3 * n₀ : ℝ) ^ (2 : ℝ))⁻¹ * (A.card : ℝ) ^ α ≤ 1 := by
      have hpos2 : (0 : ℝ) < (3 * n₀ : ℝ) ^ (2 : ℝ) := by positivity
      rw [inv_mul_le_iff₀ hpos2, mul_one]
      exact hpow
    exact le_trans hmul (le_trans hS1 (le_max_left _ _))

end SumProd

section Valuations

/-- The complete valuation group `𝒱 = ⊕_p ℤ`, represented concretely as `ℕ →₀ ℤ`
(supported on prime indices). -/
abbrev ValGroup := ℕ →₀ ℤ

/-- Candidate finite prime support of a nonzero rational `x`: prime factors of `|x.num|` and `x.den`. -/
def ratPrimeCandidates (x : ℚ) : Finset ℕ :=
  x.num.natAbs.primeFactors ∪ x.den.primeFactors

lemma padicValRat_eq_zero_of_not_mem_candidates {x : ℚ} {p : ℕ}
    (hp : p ∉ ratPrimeCandidates x) (hprime : p.Prime) : padicValRat p x = 0 := by
  have : Fact p.Prime := ⟨hprime⟩
  by_cases hx : x = 0
  · simp [hx]
  · simp only [ratPrimeCandidates, Finset.mem_union, Nat.mem_primeFactors, not_or, not_and] at hp
    have hnum_ne : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
    have hden_ne : x.den ≠ 0 := x.den_nz
    have hnd1 : ¬ p ∣ x.num.natAbs := fun hd => hp.1 hprime hd hnum_ne
    have hnd2 : ¬ p ∣ x.den := fun hd => hp.2 hprime hd hden_ne
    rw [padicValRat_def, padicValInt]
    rw [padicValNat.eq_zero_of_not_dvd hnd1, padicValNat.eq_zero_of_not_dvd hnd2]
    simp

/-- The complete prime valuation vector `ρ(x) = (v_p(x))_p ∈ ℕ →₀ ℤ`.
Equals `padicValRat p x` for prime `p`, and `0` for non-prime `p`. -/
noncomputable def valVec (x : ℚ) : ValGroup :=
  Finsupp.onFinset (ratPrimeCandidates x)
    (fun p => if p.Prime then padicValRat p x else 0)
    (fun p hp => by
      by_contra hnot
      by_cases hprime : p.Prime
      · have h0 := padicValRat_eq_zero_of_not_mem_candidates hnot hprime
        simp [hprime, h0] at hp
      · simp [hprime] at hp)

@[simp] lemma valVec_apply (x : ℚ) (p : ℕ) :
    valVec x p = if p.Prime then padicValRat p x else 0 := rfl

lemma valVec_apply_prime (x : ℚ) {p : ℕ} (hp : p.Prime) :
    valVec x p = padicValRat p x := by
  simp [valVec_apply, hp]

lemma valVec_one : valVec 1 = 0 := by
  ext p
  simp [valVec_apply]

lemma valVec_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    valVec (x * y) = valVec x + valVec y := by
  ext p
  simp only [valVec_apply, Finsupp.add_apply]
  split_ifs with hp
  · have : Fact p.Prime := ⟨hp⟩
    exact padicValRat.mul hx hy
  · ring

lemma valVec_inv (x : ℚ) : valVec x⁻¹ = -valVec x := by
  ext p
  simp only [valVec_apply, Finsupp.neg_apply]
  split_ifs with hp
  · have : Fact p.Prime := ⟨hp⟩
    exact padicValRat.inv x
  · ring

lemma valVec_div {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    valVec (x / y) = valVec x - valVec y := by
  rw [div_eq_mul_inv, valVec_mul hx (inv_ne_zero hy), valVec_inv, sub_eq_add_neg]

/-- Positive rationals are uniquely determined by their complete prime valuation vector. -/
lemma eq_of_valVec_eq_pos {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (h : valVec x = valVec y) :
    x = y := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hxy : valVec (x / y) = 0 := by
    rw [valVec_div hx0 hy0, h, sub_self]
  set q := x / y with hq_def
  have hq_pos : 0 < q := div_pos hx hy
  have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hnum_eq_one : q.num.natAbs = 1 := by
    by_contra hne
    have hne0 : q.num.natAbs ≠ 0 := by omega
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    have hcop : ¬ p ∣ q.den := by
      intro hd2
      have hgcd := q.reduced
      have hpd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hdvd hd2
      rw [hgcd] at hpd
      exact hp.not_dvd_one hpd
    have hval0 : padicValRat p q = 0 := by
      have := congr_arg (fun f : ValGroup => f p) hxy
      simpa [valVec_apply, hp] using this
    rw [padicValRat_def, padicValInt] at hval0
    have hden0 : padicValNat p q.den = 0 := padicValNat.eq_zero_of_not_dvd hcop
    have hnum_pos : 1 ≤ padicValNat p q.num.natAbs :=
      one_le_padicValNat_of_dvd hne0 hdvd
    rw [hden0] at hval0
    simp only [Nat.cast_zero, sub_zero, Nat.cast_eq_zero] at hval0
    omega
  have hden_eq_one : q.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    have hcop : ¬ p ∣ q.num.natAbs := by
      rw [hnum_eq_one]
      exact hp.not_dvd_one
    have hval0 : padicValRat p q = 0 := by
      have := congr_arg (fun f : ValGroup => f p) hxy
      simpa [valVec_apply, hp] using this
    rw [padicValRat_def, padicValInt] at hval0
    have hnum0 : padicValNat p q.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hcop
    have hden_pos : 1 ≤ padicValNat p q.den :=
      one_le_padicValNat_of_dvd q.den_nz hdvd
    rw [hnum0] at hval0
    simp only [Nat.cast_zero, zero_sub, neg_eq_zero, Nat.cast_eq_zero] at hval0
    omega
  have hq1 : q = 1 := by
    have hnum1 : q.num = 1 := by omega
    rw [← Rat.num_div_den q, hnum1, hden_eq_one]
    norm_num
  exact (div_eq_one_iff_eq hy0).mp hq1

/-- Coordinatewise valuation vector of a tuple `x : Fin r → ℚ`. -/
noncomputable def tupleValVec {r : ℕ} (x : Fin r → ℚ) : Fin r → ValGroup :=
  fun i => valVec (x i)

end Valuations

section HeightsAndSupport

/-- Prime support `T_supp(x)` of a rational tuple `x : Fin r → ℚ`: primes `p` with `v_p(x_i) ≠ 0`
for some coordinate `i`. -/
noncomputable def primeSupp {r : ℕ} (x : Fin r → ℚ) : Finset ℕ :=
  Finset.univ.biUnion (fun i => (valVec (x i)).support)

lemma mem_primeSupp {r : ℕ} {x : Fin r → ℚ} {p : ℕ} :
    p ∈ primeSupp x ↔ p.Prime ∧ ∃ i : Fin r, padicValRat p (x i) ≠ 0 := by
  simp only [primeSupp, Finset.mem_biUnion, Finset.mem_univ, true_and, Finsupp.mem_support_iff,
    valVec_apply]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with hp
    · exact ⟨hp, i, hi⟩
    · exact (hi rfl).elim
  · rintro ⟨hp, i, hi⟩
    exact ⟨i, by simp [hp, hi]⟩

/-- Base-2 logarithmic weight of a finite set of primes `P`. -/
noncomputable def primeWeight (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, Real.logb 2 (p : ℝ)

/-- Common prime support weight `w(E)` of a finite set of tuples `E ⊂ ℚ^r`. -/
noncomputable def commonPrimeWeight {r : ℕ} (E : Finset (Fin r → ℚ)) : ℝ :=
  primeWeight (E.biUnion primeSupp)

/-- Common positive integer denominator of a tuple `x : Fin r → ℚ` (lcm of coordinate denominators). -/
def tupleCommonDen {r : ℕ} (x : Fin r → ℚ) : ℕ :=
  Finset.univ.lcm (fun i => (x i).den)

lemma tupleCommonDen_pos {r : ℕ} (x : Fin r → ℚ) : 0 < tupleCommonDen x := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [tupleCommonDen, Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨i, _, hi⟩
  exact (x i).den_nz hi

/-- Cleared integer numerator `D * x_i` where `D = tupleCommonDen x`. -/
def tupleClearedNum {r : ℕ} (x : Fin r → ℚ) (i : Fin r) : ℤ :=
  (x i).num * ((tupleCommonDen x / (x i).den : ℕ) : ℤ)

lemma tupleClearedNum_cast {r : ℕ} (x : Fin r → ℚ) (i : Fin r) :
    (tupleClearedNum x i : ℚ) = (tupleCommonDen x : ℚ) * x i := by
  have hdvd : (x i).den ∣ tupleCommonDen x := Finset.dvd_lcm (Finset.mem_univ i)
  have hmul : (x i).den * (tupleCommonDen x / (x i).den) = tupleCommonDen x :=
    Nat.mul_div_cancel' hdvd
  have hden0 : ((x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x i).den_nz
  rw [tupleClearedNum]
  push_cast
  calc ((x i).num : ℚ) * ((tupleCommonDen x / (x i).den : ℕ) : ℚ)
      = ((x i).num : ℚ) / ((x i).den : ℚ) * (((x i).den : ℚ) * ((tupleCommonDen x / (x i).den : ℕ) : ℚ)) := by
          field_simp [hden0]
    _ = x i * (tupleCommonDen x : ℚ) := by
          rw [Rat.num_div_den]
          congr 1
          exact_mod_cast hmul
    _ = (tupleCommonDen x : ℚ) * x i := mul_comm _ _

/-- Base-2 logarithmic height `ht(x) = 1 + log₂(max(D, max_i |D x_i|))` on `Fin r → ℚ`.
Note that `gcd(D, D x_1, ..., D x_r) = 1` automatically because `D = lcm((x_i).den)` and each
`(x_i).num` is coprime to `(x_i).den`, so this equals `1 + h([1 : x_1 : ... : x_r])`. -/
noncomputable def ratTupleHeight {r : ℕ} (x : Fin r → ℚ) : ℝ :=
  1 + Real.logb 2 (max (tupleCommonDen x) (Finset.univ.sup (fun i => (tupleClearedNum x i).natAbs)) : ℕ)

lemma one_le_ratTupleHeight {r : ℕ} (x : Fin r → ℚ) : 1 ≤ ratTupleHeight x := by
  rw [ratTupleHeight]
  have h1 : (1 : ℝ) ≤ (max (tupleCommonDen x) (Finset.univ.sup (fun i => (tupleClearedNum x i).natAbs)) : ℕ) := by
    exact_mod_cast le_trans (tupleCommonDen_pos x) (le_max_left _ _)
  have hlog : 0 ≤ Real.logb 2 (max (tupleCommonDen x) (Finset.univ.sup (fun i => (tupleClearedNum x i).natAbs)) : ℕ) :=
    Real.logb_nonneg (by norm_num) h1
  linarith

/-- Helper: product of distinct primes dividing a positive integer `N` is at most `N`. -/
lemma prod_prime_dvd_le {P : Finset ℕ} {N : ℕ} (hN : 0 < N)
    (hP : ∀ p ∈ P, p.Prime ∧ p ∣ N) :
    ∏ p ∈ P, p ≤ N := by
  have hdvd : (∏ p ∈ P, p) ∣ N := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have ha := hP a (Finset.mem_insert_self a s)
      have hs : ∀ p ∈ s, p.Prime ∧ p ∣ N := fun p hp => hP p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        have haux : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ p ≠ a) → Nat.Coprime a (∏ p ∈ t, p) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simp
          | @insert b u hbu ihu =>
            intro ht
            rw [Finset.prod_insert hbu]
            have hb := ht b (Finset.mem_insert_self b u)
            exact ((Nat.coprime_primes ha.1 hb.1).mpr hb.2.symm).mul_right
              (ihu fun p hp => ht p (Finset.mem_insert_of_mem hp))
        exact haux s (fun p hp => ⟨(hs p hp).1, fun heq => has (heq ▸ hp)⟩)
      exact hcop.mul_dvd_of_dvd_of_dvd ha.2 (ih hs)
  exact Nat.le_of_dvd hN hdvd

/-- Key weight-height bound (used in Case B of Theorem 3.2):
`w(T_supp(x)) ≤ (r + 1) * ht(x) ≤ 2 r * ht(x)` for `r ≥ 1` and `x ∈ (ℚˣ)^r`. -/
lemma primeWeight_le_mul_ratTupleHeight {r : ℕ} (hr : 1 ≤ r) (x : Fin r → ℚ)
    (hx : ∀ i, x i ≠ 0) :
    primeWeight (primeSupp x) ≤ (2 * r : ℝ) * ratTupleHeight x := by
  set M : ℕ := max (tupleCommonDen x) (Finset.univ.sup (fun i => (tupleClearedNum x i).natAbs))
  have hM_pos : 0 < M := lt_of_lt_of_le (tupleCommonDen_pos x) (le_max_left _ _)
  set N : ℕ := tupleCommonDen x * ∏ i : Fin r, (tupleClearedNum x i).natAbs
  have hnum_pos : ∀ i : Fin r, 0 < (tupleClearedNum x i).natAbs := by
    intro i
    rw [Nat.pos_iff_ne_zero, Int.natAbs_ne_zero]
    intro h0
    have hc := tupleClearedNum_cast x i
    rw [h0, Int.cast_zero] at hc
    have hD0 : (tupleCommonDen x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (tupleCommonDen_pos x))
    exact mul_ne_zero hD0 (hx i) hc.symm
  have hN_pos : 0 < N :=
    Nat.mul_pos (tupleCommonDen_pos x) (Finset.prod_pos fun i _ => hnum_pos i)
  have hN_le : N ≤ M ^ (r + 1) := by
    have h1 : tupleCommonDen x ≤ M := le_max_left _ _
    have h2 : ∀ i : Fin r, (tupleClearedNum x i).natAbs ≤ M := fun i =>
      le_trans (Finset.le_sup (f := fun j => (tupleClearedNum x j).natAbs) (Finset.mem_univ i))
        (le_max_right _ _)
    calc N = tupleCommonDen x * ∏ i : Fin r, (tupleClearedNum x i).natAbs := rfl
      _ ≤ M * ∏ _i : Fin r, M :=
          Nat.mul_le_mul h1 (Finset.prod_le_prod (fun i _ => h2 i))
      _ = M * M ^ r := by simp
      _ = M ^ (r + 1) := by ring
  have hdvd : ∀ p ∈ primeSupp x, p.Prime ∧ p ∣ N := by
    intro p hp
    rw [mem_primeSupp] at hp
    rcases hp with ⟨hprime, i, hval⟩
    refine ⟨hprime, ?_⟩
    have : Fact p.Prime := ⟨hprime⟩
    have hc := tupleClearedNum_cast x i
    have hval_eq : padicValRat p (tupleClearedNum x i : ℚ) =
        padicValRat p (tupleCommonDen x : ℚ) + padicValRat p (x i) := by
      rw [hc, padicValRat.mul (Nat.cast_ne_zero.mpr (ne_of_gt (tupleCommonDen_pos x))) (hx i)]
    by_cases hD : p ∣ tupleCommonDen x
    · exact dvd_mul_of_dvd_left hD _
    · have hD0 : padicValRat p (tupleCommonDen x : ℚ) = 0 := by
        rw [padicValRat.of_nat]
        exact_mod_cast padicValNat.eq_zero_of_not_dvd hD
      rw [hD0, zero_add] at hval_eq
      have hp_dvd_i : p ∣ (tupleClearedNum x i).natAbs := by
        by_contra hnd
        apply hval
        rw [← hval_eq, padicValRat.of_int, padicValInt, padicValNat.eq_zero_of_not_dvd hnd]
        rfl
      have hprod_dvd : (tupleClearedNum x i).natAbs ∣ ∏ j : Fin r, (tupleClearedNum x j).natAbs :=
        Finset.dvd_prod_of_mem (fun j => (tupleClearedNum x j).natAbs) (Finset.mem_univ i)
      exact dvd_mul_of_dvd_right (dvd_trans hp_dvd_i hprod_dvd) _
  have hprod_le : (∏ p ∈ primeSupp x, p) ≤ M ^ (r + 1) :=
    le_trans (prod_prime_dvd_le hN_pos hdvd) hN_le
  have hsum_eq : primeWeight (primeSupp x) = Real.logb 2 ((∏ p ∈ primeSupp x, p : ℕ) : ℝ) := by
    rw [primeWeight, Nat.cast_prod]
    symm
    exact Real.logb_prod (primeSupp x) (fun p : ℕ => (p : ℝ))
      (fun p hp => Nat.cast_ne_zero.mpr (hdvd p hp).1.ne_zero)
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ primeSupp x, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp => (hdvd p hp).1.pos)
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hlog_le : Real.logb 2 ((∏ p ∈ primeSupp x, p : ℕ) : ℝ) ≤ (r + 1 : ℝ) * Real.logb 2 (M : ℝ) := by
    calc Real.logb 2 ((∏ p ∈ primeSupp x, p : ℕ) : ℝ)
        ≤ Real.logb 2 ((M ^ (r + 1) : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) hprod_pos (by exact_mod_cast hprod_le)
      _ = Real.logb 2 ((M : ℝ) ^ (r + 1)) := by push_cast; rfl
      _ = (r + 1 : ℝ) * Real.logb 2 (M : ℝ) := by rw [Real.logb_pow]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hlogM_nn : 0 ≤ Real.logb 2 (M : ℝ) := Real.logb_nonneg (by norm_num) hM1
  have hr1 : (r + 1 : ℝ) ≤ (2 * r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  rw [hsum_eq, ratTupleHeight]
  calc Real.logb 2 ((∏ p ∈ primeSupp x, p : ℕ) : ℝ)
      ≤ (r + 1 : ℝ) * Real.logb 2 (M : ℝ) := hlog_le
    _ ≤ (2 * r : ℝ) * Real.logb 2 (M : ℝ) := by gcongr
    _ ≤ (2 * r : ℝ) * (1 + Real.logb 2 (M : ℝ)) := by
        have : (0 : ℝ) ≤ (2 * r : ℝ) := by positivity
        nlinarith

end HeightsAndSupport

section OverlapsAndEquations

/-- High-overlap additive displacement predicate: `|U ∩ (U + h)| ≥ n^(-η) |U|`. -/
def addOverlap (U : Finset ℚ) (n : ℕ) (η : ℝ) (h : ℚ) : Prop :=
  (n : ℝ) ^ (-η) * (U.card : ℝ) ≤ ((U ∩ U.image (· + h)).card : ℝ)

/-- High-overlap multiplicative displacement predicate: `r > 0` and `|Z ∩ r Z| ≥ n^(-η) |Z|`. -/
def mulOverlap (Z : Finset ℚ) (n : ℕ) (η : ℝ) (r : ℚ) : Prop :=
  0 < r ∧ (n : ℝ) ^ (-η) * (Z.card : ℝ) ≤ ((Z ∩ Z.image (r * ·)).card : ℝ)

lemma addOverlap_neg {U : Finset ℚ} {n : ℕ} {η : ℝ} {h : ℚ}
    (hh : addOverlap U n η h) : addOverlap U n η (-h) := by
  unfold addOverlap at *
  have hcard : (U ∩ U.image (· + (-h))).card = (U ∩ U.image (· + h)).card := by
    have himg : (U ∩ U.image (· + (-h))).image (· + h) = U ∩ U.image (· + h) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨x, ⟨hxU, ⟨u, huU, hux⟩⟩, rfl⟩
        refine ⟨?_, x, hxU, rfl⟩
        have : x + h = u := by linarith
        rwa [this]
      · rintro ⟨hyU, u, huU, rfl⟩
        exact ⟨u, ⟨huU, u + h, hyU, by ring⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (add_left_injective h)]
  rw [hcard]
  exact hh

lemma mulOverlap_inv {Z : Finset ℚ} {n : ℕ} {η : ℝ} {r : ℚ}
    (hr : mulOverlap Z n η r) : mulOverlap Z n η r⁻¹ := by
  rcases hr with ⟨hrpos, hcard⟩
  refine ⟨inv_pos.mpr hrpos, ?_⟩
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  have heq : (Z ∩ Z.image (r⁻¹ * ·)).card = (Z ∩ Z.image (r * ·)).card := by
    have himg : (Z ∩ Z.image (r⁻¹ * ·)).image (r * ·) = Z ∩ Z.image (r * ·) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨x, ⟨hxZ, ⟨z, hzZ, hzx⟩⟩, rfl⟩
        refine ⟨?_, x, hxZ, rfl⟩
        have : r * x = z := by rw [← hzx, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
        rwa [this]
      · rintro ⟨hyZ, z, hzZ, rfl⟩
        exact ⟨z, ⟨hzZ, r * z, hyZ, by field_simp [hr0]⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (mul_right_injective₀ hr0)]
  rw [heq]
  exact hcard

/-- Non-degenerate linear equation `∑ a_i x_i = 1` with `a_i ≠ 0`, `x_i ≠ 0`, and no nonempty proper
vanishing subsum. -/
def IsNonDegenerate {r : ℕ} (a x : Fin r → ℚ) : Prop :=
  (∀ i, a i ≠ 0) ∧
  (∀ i, x i ≠ 0) ∧
  (∑ i : Fin r, a i * x i = 1) ∧
  (∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, a i * x i ≠ 0)

/-- The hyperplane torus `U_r(ℚ) = {x ∈ (ℚˣ)^r : ∑ x_i = 1}`. -/
def InHyperplaneTorus {r : ℕ} (x : Fin r → ℚ) : Prop :=
  (∀ i, x i ≠ 0) ∧ (∑ i : Fin r, x i = 1)

/-- Linear general position in `ℚ^r`: every subset of size `≤ r` is linearly independent over `ℚ`. -/
def IsGeneralPosition (r : ℕ) (S : Finset (Fin r → ℚ)) : Prop :=
  ∀ T ⊆ S, T.card ≤ r → LinearIndependent ℚ (fun x : T => (x : Fin r → ℚ))

/-- **Theorem 2.1 (Common-prime-support general position bound)** stated as an explicit predicate
over concrete rational tuples. Derived in `Erdos52/VojtaGeometry.lean` from the fiber-power
truncated Vojta hypothesis, and used directly in `Erdos52/CorrelatedEntropy.lean`. -/
def CommonPrimeSupportGeneralPosition : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (C : ℝ), 0 < C →
    ∃ B : ℕ, ∀ (E : Finset (Fin r → ℚ)) (hE : E.Nonempty),
      (∀ x ∈ E, InHyperplaneTorus x) →
      commonPrimeWeight E ≤ C * E.inf' hE (fun x => ratTupleHeight x) →
      ∃ L : Finset (Fin r → ℚ),
        L.card ≤ B ∧
        (∀ l ∈ L, l ≠ 0) ∧
        (∀ x ∈ E, ∃ l ∈ L, ∑ i : Fin r, l i * x i = 0)

end OverlapsAndEquations

end Erdos52
end SourceDefs

/- Erdos52/Stars.lean -/
section SourceStars
/-!
# A deterministic substitute for the product-label partition

At a given scale, delete stars of degree at least the scale. The removed
points have a small cover and the residual set has bounded degree. Iterating
down the scales gives one large layer with both properties. We need only
the total number of same-fiber groups on the original set, so no entropy of
the star labels has to be estimated.
-/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Stars

variable {X : Type*} [DecidableEq X] (rel : X → X → Prop)

noncomputable def ball (S : Finset X) (x : X) := S.filter (fun y => rel x y)

def Covers (C S : Finset X) := ∀ x ∈ S, ∃ c ∈ C, rel c x

def Degree (S : Finset X) (b : ℝ) := ∀ x ∈ S, ((ball rel S x).card : ℝ) ≤ b

omit [DecidableEq X] in
theorem degree_mono {D S : Finset X} {a b : ℝ} (h : D ⊆ S)
    (hs : Degree rel S a) (hab : a ≤ b) : Degree rel D b := by
  intro x hx
  have hsub : ball rel D x ⊆ ball rel S x := filter_subset_filter _ h
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans ((hs x (h hx)).trans hab)

/-- The cover has as many centers as deletions, with disjoint sets of
charged points. The vertices within one star need not be adjacent. -/
theorem peel (q : ℝ) (hq : 0 < q) (S : Finset X) :
    ∃ E C : Finset X, E ⊆ S ∧ C ⊆ S ∧
      Degree rel E q ∧ Covers rel C (S \ E) ∧
      (C.card:ℝ)*q + E.card ≤ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hd : Degree rel S q
    · exact ⟨S,∅,Subset.rfl,empty_subset _,hd,by simp [Covers],by simp⟩
    unfold Degree at hd
    push Not at hd
    obtain ⟨x,hx,hlarge⟩ := hd
    let B := ball rel S x
    have hsub : B ⊆ S := filter_subset _ _
    have hpos : 0 < B.card := Nat.cast_pos.mp (hq.trans hlarge)
    have hcard : (S \ B).card + B.card = S.card := card_sdiff_add_card_eq_card hsub
    have hlt : S \ B ⊂ S := by
      refine ⟨sdiff_subset, ?_⟩
      intro h
      have := card_le_card h
      omega
    obtain ⟨E,C,hE,hC,he,hcover,hbudget⟩ := ih _ hlt
    refine ⟨E, insert x C, hE.trans sdiff_subset, insert_subset hx (hC.trans sdiff_subset),
      he,?_,?_⟩
    · intro y hy
      obtain ⟨hyS,hyE⟩ := mem_sdiff.mp hy
      by_cases hyB : y ∈ B
      · exact ⟨x,mem_insert_self _ _,(mem_filter.mp hyB).2⟩
      obtain ⟨c,hc,hcy⟩ := hcover y (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyS,hyB⟩,hyE⟩)
      exact ⟨c,mem_insert_of_mem hc,hcy⟩
    · have hc : ((insert x C).card:ℝ) ≤ (C.card:ℝ)+1 := by
        exact_mod_cast card_insert_le x C
      have hcard' : ((S \ B).card:ℝ) + B.card = S.card := by exact_mod_cast hcard
      change q < (B.card:ℝ) at hlarge
      linarith [mul_le_mul_of_nonneg_right hc hq.le]

/-- Either a large scale has been found, or the entire remaining set
fits into the size budget of the as yet unprocessed scales. -/
theorem layer_or_small {t δ N a : ℝ} (ht : 1 ≤ t) (hδ : 0 ≤ δ)
    (refl : ∀ x, rel x x) (l : ℕ) (S : Finset X) (hs : (S.card:ℝ) ≤ N)
    (hd : Degree rel S (t^((l:ℝ)*δ))) :
    (∃ (D C : Finset X) (μ : ℝ),
      D ⊆ S ∧ C ⊆ S ∧ a ≤ D.card ∧ Covers rel C D ∧
      (C.card:ℝ)*t^μ ≤ N ∧ Degree rel D (t^(μ+δ))) ∨
      (S.card:ℝ) < ((l:ℝ)+1)*a := by
  have ht0 : 0 < t := by linarith
  induction l generalizing S with
  | zero =>
    by_cases ha : a ≤ (S.card:ℝ)
    · left
      refine ⟨S,S,0,Subset.rfl,Subset.rfl,ha,fun x hx => ⟨x,hx,refl x⟩,by simpa,?_⟩
      exact degree_mono rel Subset.rfl hd
        (Real.rpow_le_rpow_of_exponent_le ht (by simpa))
    · right
      simpa using lt_of_not_ge ha
  | succ l ih =>
    let μ := (l:ℝ)*δ
    obtain ⟨E,C,hE,hC,hdeg,hcov,hbudget⟩ :=
      peel rel (t^μ) (by positivity) S
    have hE' : (E.card:ℝ) ≤ N := (Nat.cast_le.mpr (card_le_card hE)).trans hs
    by_cases ha : a ≤ ((S \ E).card:ℝ)
    · left
      refine ⟨S \ E,C,μ,sdiff_subset,hC,ha,hcov,?_,?_⟩
      · linarith [Nat.cast_nonneg (α := ℝ) E.card]
      · apply degree_mono rel sdiff_subset hd
        apply le_of_eq
        congr 1
        unfold μ
        push_cast
        ring
    rcases ih E hE' hdeg with ⟨D,C',μ',hD,hC',hlarge,hcov',hcap,hdeg'⟩ | hsmall
    · exact Or.inl ⟨D,C',μ',hD.trans hE,hC'.trans hE,hlarge,hcov',hcap,hdeg'⟩
    · right
      have hcard : ((S \ E).card:ℝ) + E.card = S.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hE
      push_cast
      linarith [lt_of_not_ge ha]

theorem layer {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 0 ≤ δ)
    (refl : ∀ x, rel x x) (l : ℕ) (hl : 1 ≤ (l:ℝ)*δ)
    (S : Finset X) (hs : S.card = n) :
    ∃ (D C : Finset X) (μ : ℝ),
      D ⊆ S ∧ C ⊆ S ∧ (n:ℝ)/((l:ℝ)+1) ≤ D.card ∧ Covers rel C D ∧
      (C.card:ℝ)*(n:ℝ)^μ ≤ n ∧ Degree rel D ((n:ℝ)^(μ+δ)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : Degree rel S ((n:ℝ)^((l:ℝ)*δ)) := by
    intro x _
    have hc : ((ball rel S x).card:ℝ) ≤ (n:ℝ) := by
      exact_mod_cast (card_le_card (show ball rel S x ⊆ S from filter_subset _ _)).trans hs.le
    have hpow := Real.rpow_le_rpow_of_exponent_le hn' hl
    rw [Real.rpow_one] at hpow
    exact hc.trans hpow
  refine (layer_or_small rel hn' hδ refl l S (N := (n:ℝ)) (by simp [hs]) hd).resolve_right ?_
  rw [hs, mul_div_cancel₀ _ (by positivity : (l:ℝ)+1 ≠ 0)]
  exact lt_irrefl _

end Erdos52.Stars
end SourceStars

/- Erdos52/Walk.lean -/
section SourceWalk
/-!
# Section 4. A weighted path inequality with history-dependent exclusions

A label represents the dilation in one round, including all the partner
choices in its kernel. No independence of the excluded labels is assumed.
The predicate on finite sets records the reachable sets at each depth.
-/

open scoped BigOperators Classical
open Finset
namespace Erdos52.Walk

variable {X R : Type*} [Fintype X] [Fintype R]

/-- Row and column bounds for the full (unkilled) transition with its labels. -/
structure Kernel (X R : Type*) [Fintype X] [Fintype R] where
  mass : R → X → X → ℝ
  nonneg : ∀ r x y, 0 ≤ mass r x y
  row : ∀ x, ∑ r, ∑ y, mass r x y ≤ 1
  col : ∀ y, ∑ x, ∑ r, mass r x y ≤ 1

namespace Kernel
variable (K : Kernel X R)

noncomputable def survive : ℕ → X → ℝ
  | 0, _ => 1
  | k + 1, x => ∑ r, ∑ y, K.mass r x y * survive k y

noncomputable def loss : ℝ := ∑ x, (1 - ∑ r, ∑ y, K.mass r x y)

theorem survive_range (k : ℕ) (x : X) :
    0 ≤ K.survive k x ∧ K.survive k x ≤ 1 := by
  induction k generalizing x with
  | zero => simp [survive]
  | succ k ih =>
    rw [survive]
    constructor
    · exact sum_nonneg fun r _ => sum_nonneg fun y _ =>
        mul_nonneg (K.nonneg r x y) (ih y).1
    · apply le_trans _ (K.row x)
      apply sum_le_sum
      intro r _
      exact sum_le_sum fun y _ => mul_le_of_le_one_right (K.nonneg r x y) (ih y).2

lemma col_loss :
    ∑ y, (1 - ∑ x, ∑ r, K.mass r x y) = K.loss := by
  unfold loss
  rw [sum_sub_distrib, sum_sub_distrib, sum_comm (f := fun y x => ∑ r, K.mass r x y)]
  congr 1
  exact sum_congr rfl fun x _ => sum_comm

/-- The lost mass between successive times is at most the one-round loss
from counting measure. Columns prevent concentration at atypical rows. -/
theorem one_step_lower (k : ℕ) :
    ∑ y, K.survive k y - K.loss ≤ ∑ x, K.survive (k+1) x := by
  have rearr : ∑ x, K.survive (k+1) x =
      ∑ y, (∑ x, ∑ r, K.mass r x y) * K.survive k y := by
    simp only [survive, sum_mul]
    rw [sum_comm (f := fun y x => ∑ r, K.mass r x y * K.survive k y)]
    exact sum_congr rfl fun x _ => sum_comm
  rw [rearr, ← K.col_loss, ← sum_sub_distrib]
  apply sum_le_sum
  intro y _
  have h := mul_nonneg (sub_nonneg.mpr (K.col y))
    (sub_nonneg.mpr (K.survive_range k y).2)
  linarith

theorem total_lower (k : ℕ) :
    (Fintype.card X : ℝ) - k * K.loss ≤ ∑ x, K.survive k x := by
  induction k with
  | zero => simp [survive]
  | succ k ih =>
    push_cast
    linarith [K.one_step_lower k]

/-- Keep track of a pointwise allowance for the probability of hitting an
excluded label. The positive part preserves the sign in later sums. -/
noncomputable def excess (τ : ℝ) (k : ℕ) (x : X) :=
  max (K.survive k x - k * τ) 0

theorem excess_nonneg (τ : ℝ) (k : ℕ) (x : X) : 0 ≤ K.excess τ k x :=
  le_max_right _ _

theorem survive_le_excess (τ : ℝ) (k : ℕ) (x : X) :
    K.survive k x ≤ K.excess τ k x + k * τ :=
  sub_le_iff_le_add.mp (le_max_left _ _)

theorem excess_step {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ)
    (x : X) (bad : Finset R)
    (hbad : ∑ r ∈ bad, ∑ y, K.mass r x y ≤ τ) :
    K.excess τ (k+1) x ≤
      ∑ r ∈ (univ \ bad), ∑ y, K.mass r x y * K.excess τ k y := by
  let g : R → ℝ := fun r => ∑ y, K.mass r x y * K.survive k y
  let row : R → ℝ := fun r => ∑ y, K.mass r x y
  let a : R → ℝ := fun r => ∑ y, K.mass r x y * K.excess τ k y
  have h1 : ∑ r ∈ bad, g r ≤ τ := by
    apply le_trans _ hbad
    exact sum_le_sum fun r _ => sum_le_sum fun y _ =>
      mul_le_of_le_one_right (K.nonneg r x y) (K.survive_range k y).2
  have hrow : ∑ r ∈ univ \ bad, row r ≤ 1 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun r _ _ => sum_nonneg fun y _ => K.nonneg r x y)) (K.row x)
  have h2 : ∑ r ∈ univ \ bad, g r ≤ ∑ r ∈ univ \ bad, a r + (k : ℝ) * τ := by
    calc
      _ ≤ ∑ r ∈ univ \ bad, (a r + row r * ((k : ℝ) * τ)) := by
        apply sum_le_sum
        intro r _
        dsimp only [g, a, row]
        rw [sum_mul, ← sum_add_distrib]
        apply sum_le_sum
        intro y _
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (K.survive_le_excess τ k y) (K.nonneg r x y)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hrow)
  have hs : K.survive (k+1) x = (∑ r ∈ univ \ bad, g r) + ∑ r ∈ bad, g r := by
    rw [sum_sdiff (subset_univ bad)]
    rfl
  change max (K.survive (k+1) x - (↑(k+1 : ℕ) : ℝ) * τ) 0 ≤ ∑ r ∈ univ \ bad, a r
  refine max_le ?_ (sum_nonneg fun r _ => sum_nonneg fun y _ =>
    mul_nonneg (K.nonneg r x y) (K.excess_nonneg τ k y))
  push_cast
  linarith

/-- Each non-excluded label has at most one incoming source in S for
each destination. This is the local form of recoverability of paths. -/
def Separates (r : R) (S T : Finset X) : Prop :=
  (∀ x ∈ S, ∀ y, 0 < K.mass r x y → y ∈ T) ∧
  ∀ x ∈ S, ∀ x' ∈ S, ∀ y, 0 < K.mass r x y → 0 < K.mass r x' y → x = x'

theorem incoming {w : ℝ} (hw : 0 ≤ w) {S T : Finset X} {r : R}
    (hcap : ∀ x y, K.mass r x y ≤ w) (hsep : K.Separates r S T) (y : X) :
    ∑ x ∈ S, K.mass r x y ≤ w := by
  by_cases h : ∃ x ∈ S, 0 < K.mass r x y
  · obtain ⟨x,hx,hpos⟩ := h
    rw [sum_eq_single_of_mem x hx]
    · exact hcap x y
    · intro z hz hne
      exact le_antisymm (le_of_not_gt (fun hp => hne (hsep.2 z hz x hx y hp hpos)))
        (K.nonneg r z y)
  · push Not at h
    exact le_trans (sum_nonpos h) hw

theorem one_label {w : ℝ} (hw : 0 ≤ w) {S T : Finset X} {r : R}
    (hcap : ∀ x y, K.mass r x y ≤ w) (hsep : K.Separates r S T)
    (f : X → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x ∈ S, ∑ y, K.mass r x y * f y ≤ w * ∑ y ∈ T, f y := by
  rw [sum_comm, mul_sum]
  have ht : ∑ y, ∑ x ∈ S, K.mass r x y * f y =
      ∑ y ∈ T, ∑ x ∈ S, K.mass r x y * f y := by
    symm
    refine sum_subset (subset_univ T) ?_
    intro y _ hy
    exact sum_eq_zero fun x hx => mul_eq_zero_of_left
      (le_antisymm (le_of_not_gt fun hp => hy (hsep.1 x hx y hp)) (K.nonneg r x y)) _
  rw [ht]
  apply sum_le_sum
  intro y _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (K.incoming hw hcap hsep y) (hf y)

/-- A choice of exceptional labels can depend on the entire reachable set.
Depth i counts the rounds already performed. -/
structure Tree (depth : ℕ) (τ : ℝ) where
  allowed : ℕ → Finset X → Prop
  start : ∀ x, allowed 0 {x}
  step : ∀ i < depth, ∀ S, allowed i S →
    ∃ bad : Finset R, (∀ x ∈ S, ∑ r ∈ bad, ∑ y, K.mass r x y ≤ τ) ∧
      ∀ r ∉ bad, ∃ T, allowed (i+1) T ∧ K.Separates r S T

variable {K} {depth : ℕ} {τ : ℝ}

theorem Tree.bound (A : K.Tree depth τ) (hτ : 0 ≤ τ) (w : R → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hcap : ∀ r x y, K.mass r x y ≤ w r)
    (k i : ℕ) (hi : i+k ≤ depth) (S : Finset X) (hS : A.allowed i S) :
    ∑ x ∈ S, K.excess τ k x ≤ (Fintype.card X : ℝ) * (∑ r, w r)^k := by
  induction k generalizing i S with
  | zero =>
    simp only [excess, survive, Nat.cast_zero, zero_mul, sub_zero, max_eq_left zero_le_one,
      sum_const, nsmul_eq_mul, mul_one, pow_zero]
    exact_mod_cast card_le_univ S
  | succ k ih =>
    obtain ⟨bad,hbad,hgo⟩ := A.step i (by omega) S hS
    calc
      _ ≤ ∑ x ∈ S, ∑ r ∈ univ \ bad, ∑ y, K.mass r x y * K.excess τ k y :=
        sum_le_sum fun x hx => K.excess_step hτ k x bad (hbad x hx)
      _ = ∑ r ∈ univ \ bad, ∑ x ∈ S, ∑ y, K.mass r x y * K.excess τ k y := sum_comm
      _ ≤ ∑ r ∈ univ \ bad, w r * ((Fintype.card X : ℝ) * (∑ r, w r)^k) := by
        apply sum_le_sum
        intro r hr
        obtain ⟨T,hT,hsep⟩ := hgo r (mem_sdiff.mp hr).2
        exact (K.one_label (hw r) (hcap r) hsep _ (K.excess_nonneg τ k)).trans
          (mul_le_mul_of_nonneg_left (ih (i+1) (by omega) T hT) (hw r))
      _ ≤ ∑ r, w r * ((Fintype.card X : ℝ) * (∑ r, w r)^k) := by
        have hsum := sum_nonneg (s := univ) (f := w) fun r _ => hw r
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro r _ _
        exact mul_nonneg (hw r) (by positivity)
      _ = _ := by rw [← sum_mul, pow_succ]; ring

/-- Weighted alternating path comparison, in finite form with no limiting
notation. Divide by the number of starts only when it is positive. -/
theorem Tree.comparison (A : K.Tree depth τ) (hτ : 0 ≤ τ) (w : R → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hcap : ∀ r x y, K.mass r x y ≤ w r) :
    (Fintype.card X : ℝ) - depth * K.loss ≤
      Fintype.card X * ((Fintype.card X : ℝ) * (∑ r, w r)^depth + depth * τ) := by
  apply (K.total_lower depth).trans
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro x _
  have h := A.bound hτ w hw hcap depth 0 (by omega) {x} (A.start x)
  rw [sum_singleton] at h
  exact (K.survive_le_excess τ depth x).trans (add_le_add h le_rfl)

end Kernel
end Erdos52.Walk
end SourceWalk

/- Erdos52/Composition.lean -/
section SourceComposition
/-! Finite resampling steps composed in the order dilation, translation. -/
open Finset
open scoped BigOperators Classical

namespace Erdos52.Walk

structure Step (X : Type*) [Fintype X] where
  p : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ p x y
  symm : ∀ x y, p x y = p y x
  row : ∀ x, ∑ y, p x y ≤ 1

namespace Step
variable {X R : Type*} [Fintype X] [Fintype R] (M P : Step X)

noncomputable def loss := ∑ x, (1 - ∑ y, M.p x y)

theorem col (y : X) : ∑ x, M.p x y ≤ 1 := by
  simpa only [M.symm _ y] using M.row y

noncomputable def off : Step X where
  p x y := if x = y then 0 else M.p x y
  nonneg x y := by split <;> simp [M.nonneg]
  symm x y := by by_cases h : x = y <;> simp [h,Ne.symm, M.symm x y]
  row x := by
    apply le_trans _ (M.row x)
    exact sum_le_sum fun y _ => by split <;> simp [M.nonneg]

lemma loss_off : M.off.loss = M.loss + ∑ x, M.p x x := by
  unfold loss
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  have hl : (∑ y, M.off.p x y) + M.p x x = ∑ y, M.p x y := by
    calc
      _ = ∑ y, (M.off.p x y + if x = y then M.p x y else 0) := by
        rw [sum_add_distrib, sum_ite_eq_of_mem _ x _ (mem_univ _)]
      _ = _ := sum_congr rfl fun y _ => by simp only [off]; split <;> simp
  linarith

variable (label : X → X → R)

noncomputable def joint (r : R) (x y : X) :=
  ∑ z ∈ univ.filter (fun z => label x z = r), M.p x z * P.p z y

lemma joint_sum (x y : X) :
    ∑ r, M.joint P label r x y = ∑ z, M.p x z * P.p z y :=
  sum_fiberwise univ (label x) _

lemma joint_row (x : X) :
    ∑ r, ∑ y, M.joint P label r x y = ∑ z, M.p x z * ∑ y, P.p z y := by
  rw [sum_comm]
  simp only [joint_sum, mul_sum]
  exact sum_comm

noncomputable def compose : Kernel X R where
  mass := M.joint P label
  nonneg r x y := sum_nonneg fun z _ => mul_nonneg (M.nonneg x z) (P.nonneg z y)
  row x := by
    rw [M.joint_row]
    exact (sum_le_sum fun z _ => mul_le_of_le_one_right (M.nonneg x z) (P.row z)).trans
      (M.row x)
  col y := by
    simp only [joint_sum]
    rw [sum_comm]
    apply le_trans _ (P.col y)
    apply sum_le_sum
    intro z _
    rw [← sum_mul]
    exact mul_le_of_le_one_left (P.nonneg z y) (M.col z)

theorem compose_loss :
    (M.compose P label).loss ≤ M.loss + P.loss := by
  let f (x z : X) := M.p x z * (1 - ∑ y, P.p z y)
  have hx (x : X) : 1 - (∑ r, ∑ y, (M.compose P label).mass r x y) =
      (1 - ∑ z, M.p x z) + ∑ z, f x z := by
    simp only [compose, joint_row, f, mul_sub, mul_one, sum_sub_distrib]
    ring
  unfold Kernel.loss
  simp_rw [hx]
  rw [sum_add_distrib, sum_comm (f := f)]
  apply add_le_add le_rfl
  unfold loss
  apply sum_le_sum
  intro z _
  unfold f
  rw [← sum_mul]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (P.row z)) (M.col z)

lemma joint_pos {r : R} {x y : X} (h : 0 < (M.compose P label).mass r x y) :
    ∃ z, label x z = r ∧ 0 < M.p x z ∧ 0 < P.p z y := by
  by_contra! hnone
  apply (not_le.mpr h)
  apply sum_nonpos
  intro z hz
  by_cases hp : 0 < M.p x z
  · exact mul_nonpos_of_nonneg_of_nonpos hp.le (hnone z (mem_filter.mp hz).2 hp)
  · rw [le_antisymm (not_lt.mp hp) (M.nonneg x z),zero_mul]

omit [Fintype R] in
/-- Sum against an arbitrary nonnegative continuation bounded by b. -/
lemma only_one (pos : X → ℚ) (hinj : Function.Injective pos) (dil : R → ℚ)
    (hmove : ∀ x z, 0 < M.p x z → pos z = dil (label x z) * pos x)
    (x : X) (r : R) (f : X → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : ∀ z, label x z = r → M.p x z ≤ a)
    (hf : ∀ z, f z ≤ b) :
    ∑ z ∈ univ.filter (fun z => label x z = r), M.p x z * f z ≤ a*b := by
  by_cases h : ∃ z, label x z = r ∧ 0 < M.p x z
  · obtain ⟨z,hz,hp⟩ := h
    rw [sum_eq_single_of_mem z (mem_filter.mpr ⟨mem_univ _,hz⟩)]
    · exact (mul_le_mul_of_nonneg_left (hf z) hp.le).trans
        (mul_le_mul_of_nonneg_right (hM z hz) hb)
    · intro t ht hne
      have he := (mem_filter.mp ht).2
      have hz0 : M.p x t = 0 := by
        apply le_antisymm _ (M.nonneg x t)
        by_contra! hpos
        apply hne
        apply hinj
        rw [hmove x t hpos,hmove x z hp,he,hz]
      rw [hz0,zero_mul]
  · push Not at h
    rw [sum_eq_zero (fun z hz =>
      mul_eq_zero_of_left (le_antisymm (h z (mem_filter.mp hz).2) (M.nonneg x z)) (f z))]
    exact mul_nonneg ha hb

lemma label_cost (pos : X → ℚ) (hinj : Function.Injective pos) (dil : R → ℚ)
    (hmove : ∀ x z, 0 < M.p x z → pos z = dil (label x z) * pos x)
    {m : ℝ} (hm : 0 ≤ m) (hM : ∀ x z, M.p x z ≤ m) (r : R) (x : X) :
    ∑ y, (M.compose P label).mass r x y ≤ m := by
  simp only [compose, joint]
  rw [sum_comm]
  simp only [← mul_sum]
  simpa only [mul_one] using
    M.only_one label pos hinj dil hmove x r (fun z => ∑ y, P.p z y)
      hm zero_le_one (fun z _ => hM x z) P.row

lemma label_bound (pos : X → ℚ) (hinj : Function.Injective pos) (dil : R → ℚ)
    (hmove : ∀ x z, 0 < M.p x z → pos z = dil (label x z) * pos x)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hM : ∀ x z, M.p x z ≤ w (label x z))
    {p : ℝ} (hp : 0 ≤ p) (hP : ∀ x y, P.p x y ≤ p) (r : R) (x y : X) :
    (M.compose P label).mass r x y ≤ w r * p := by
  apply M.only_one label pos hinj dil hmove x r (fun z => P.p z y) (hw r) hp
  · intro z h
    rw [← h]
    exact hM x z
  · exact fun z => hP z y

end Step
end Erdos52.Walk
end SourceComposition

/- Erdos52/Resampling.lean -/
section SourceResampling
/-!
# Resampling representations

A block consists of the first coordinates of representations. A second
coordinate is attached to each incidence. For a fixed first coordinate
these partners distinguish the blocks. Blocks are allowed to be empty.
-/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Walk

structure Blocks (X G : Type*) where
  members : G → Finset X
  partner : G → X → X
  unique : ∀ x g g', x ∈ members g → x ∈ members g' →
    partner g x = partner g' x → g = g'

namespace Blocks
variable {X G : Type*} [Fintype X] [Fintype G] [Nonempty X] (A : Blocks X G)

noncomputable def incident (x : X) := univ.filter (fun g => x ∈ A.members g)
noncomputable def common (x y : X) := (A.incident x).filter (fun g => y ∈ A.members g)
noncomputable def covered : ℕ := ∑ g, (A.members g).card

omit [Fintype X] [Nonempty X] in
lemma mem_incident {x : X} {g : G} : g ∈ A.incident x ↔ x ∈ A.members g := by
  simp [incident]

omit [Fintype X] [Nonempty X] in
lemma mem_common {x y : X} {g : G} :
    g ∈ A.common x y ↔ x ∈ A.members g ∧ y ∈ A.members g := by
  simp [common, mem_incident]

omit [Nonempty X] in
lemma incident_le (x : X) : (A.incident x).card ≤ Fintype.card X := by
  rw [← card_univ]
  refine card_le_card_of_injOn (fun g => A.partner g x) (fun _ _ => mem_univ _) ?_
  intro g hg g' hg'
  exact A.unique x g g' (A.mem_incident.mp hg) (A.mem_incident.mp hg')

omit [Fintype X] [Nonempty X] in
lemma common_le (x y : X) (U : Finset X)
    (hu : ∀ g, x ∈ A.members g → y ∈ A.members g → A.partner g x ∈ U) :
    (A.common x y).card ≤ U.card := by
  apply card_le_card_of_injOn (fun g => A.partner g x)
  · intro g hg
    exact hu g (A.mem_common.mp hg).1 (A.mem_common.mp hg).2
  · intro g hg g' hg'
    exact A.unique x g g' (A.mem_common.mp hg).1 (A.mem_common.mp hg').1

noncomputable def term (g : G) (x y : X) : ℝ :=
  if x ∈ A.members g ∧ y ∈ A.members g then ((A.members g).card : ℝ)⁻¹ else 0

omit [Fintype X] [Fintype G] [Nonempty X] in
lemma term_nonneg (g : G) (x y : X) : 0 ≤ A.term g x y := by
  unfold term
  split <;> positivity

omit [Fintype G] [Nonempty X] in
lemma term_sum (g : G) (x : X) :
    ∑ y, A.term g x y = if x ∈ A.members g then (1 : ℝ) else 0 := by
  by_cases hx : x ∈ A.members g
  · have hne : ((A.members g).card : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩))
    simp only [term,hx,true_and,ite_true, ← sum_filter]
    rw [show (univ.filter (fun y => y ∈ A.members g)) = A.members g by ext; simp,
      sum_const,nsmul_eq_mul,mul_inv_cancel₀ hne]
  · simp [term,hx]

omit [Nonempty X] in
lemma sum_incident :
    ∑ x, ((A.incident x).card:ℝ) = (A.covered:ℝ) := by
  have h (x : X) : ((A.incident x).card:ℝ) =
      ∑ g, if x ∈ A.members g then (1:ℝ) else 0 := by
    simp [incident]
  simp_rw [h]
  rw [sum_comm]
  unfold covered
  push_cast
  exact sum_congr rfl fun g _ => by simp

omit [Nonempty X] in
lemma sum_term (x : X) :
    ∑ y, ((∑ g, A.term g x y) / Fintype.card X) =
      (A.incident x).card / (Fintype.card X:ℝ) := by
  rw [← sum_div, sum_comm]
  simp_rw [term_sum]
  simp [incident]

noncomputable def step : Step X where
  p x y := (∑ g, A.term g x y) / Fintype.card X
  nonneg x y := div_nonneg (sum_nonneg fun g _ => A.term_nonneg g x y) (by positivity)
  symm x y := by simp only [term, and_comm (a := y ∈ _) (b := x ∈ _)]
  row x := by
    rw [A.sum_term]
    exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).2 (by exact_mod_cast A.incident_le x)

theorem loss_eq :
    A.step.loss = (Fintype.card X:ℝ) - (A.covered:ℝ) / Fintype.card X := by
  unfold Step.loss
  simp only [step, A.sum_term]
  rw [sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul,mul_one,← sum_div,A.sum_incident]

theorem positive {x y : X} (h : 0 < A.step.p x y) :
    ∃ g, x ∈ A.members g ∧ y ∈ A.members g := by
  by_contra! hn
  have hz : ∀ g, A.term g x y = 0 := by
    intro g
    exact ite_eq_right (fun h => hn g h.1 h.2)
  simp [step,hz] at h

/-- The only size condition needed for the pointwise bounds. -/
def SmallAtoms (b : ℝ) : Prop :=
  ∀ g, (A.members g).Nonempty → ((A.members g).card : ℝ)⁻¹ ≤ b

theorem entry {b : ℝ} (hsize : A.SmallAtoms b) (x y : X) :
    A.step.p x y ≤ ((A.common x y).card : ℝ) * b / Fintype.card X := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    ∑ g, A.term g x y ≤ ∑ g, if g ∈ A.common x y then b else 0 := by
      apply sum_le_sum
      intro g _
      simp only [mem_common]
      unfold term
      split
      · next h => exact hsize g ⟨x,h.1⟩
      · exact le_rfl
    _ = _ := by simp

theorem entry_of_partner {b : ℝ} (hb : 0 ≤ b) (hsize : A.SmallAtoms b)
    (x y : X) (U : Finset X)
    (hu : ∀ g, x ∈ A.members g → y ∈ A.members g → A.partner g x ∈ U) :
    A.step.p x y ≤ (U.card : ℝ)*b / Fintype.card X := by
  apply (A.entry hsize x y).trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast A.common_le x y U hu) hb) (by positivity)

theorem atom_bound {b : ℝ} (hb : 0 ≤ b) (hsize : A.SmallAtoms b) (x y : X) :
    A.step.p x y ≤ b := by
  have h := A.entry_of_partner hb hsize x y univ (fun _ _ _ => mem_univ _)
  rwa [card_univ,mul_comm,mul_div_cancel_right₀ _ (ne_of_gt
    (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card X:ℝ)))] at h

theorem loss_off_le {b : ℝ} (hb : 0 ≤ b) (hsize : A.SmallAtoms b) :
    A.step.off.loss ≤ (Fintype.card X:ℝ) - (A.covered:ℝ)/Fintype.card X +
      (Fintype.card X:ℝ)*b := by
  rw [Step.loss_off,A.loss_eq]
  apply add_le_add le_rfl
  exact (sum_le_sum (s := univ) (fun x _ => A.atom_bound hb hsize x x)).trans
    (by rw [sum_const, card_univ,nsmul_eq_mul])

end Blocks
end Erdos52.Walk
end SourceResampling

/- Erdos52/Push.lean -/
section SourcePush
/-!
# Preserving overlap through an arbitrary rational linear map

We keep an exact multiplicity layer for each point of the image.
A rational offset chosen outside a finite forbidden set encodes all layers
in one copy of the additive group. This avoids any logarithmic loss.
-/

open Finset
open scoped BigOperators Classical
namespace Erdos52.Push
variable {α : Type*}

noncomputable def layers (S : Finset α) (f : α → ℚ) : Finset (ℚ × ℕ) :=
  (S.image f).biUnion fun y =>
    (range (S.filter (fun x => f x = y)).card).image (Prod.mk y)

lemma mem_layers {S : Finset α} {f : α → ℚ} {p : ℚ × ℕ} :
    p ∈ layers S f ↔ p.2 < (S.filter (fun x => f x = p.1)).card := by
  obtain ⟨y,i⟩ := p
  simp only [layers, mem_biUnion, mem_image, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, h, rfl, rfl⟩
    exact h
  · intro h
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le i |>.trans_lt h)
    exact ⟨y, ⟨x,mem_filter.mp hx⟩, i, h, rfl, rfl⟩

theorem card_layers (S : Finset α) (f : α → ℚ) :
    (layers S f).card = S.card := by
  unfold layers
  rw [card_biUnion, card_eq_sum_card_fiberwise
    (show Set.MapsTo f (↑S) (↑(S.image f)) from fun _ hx => mem_image_of_mem f hx)]
  · apply sum_congr rfl
    intro y _
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_range]
  · intro u _ v _ hne
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,he⟩ := mem_image.mp hp'
    exact hne (Prod.mk.inj he).1.symm

def encode (B : ℚ) (p : ℚ × ℕ) : ℚ := p.1 + p.2 * B

theorem choose_offset (S : Finset (ℚ × ℕ)) :
    ∃ B : ℚ, Set.InjOn (encode B) (↑S) := by
  let bad := (S ×ˢ S).image fun z =>
    (z.2.1 - z.1.1) / ((z.1.2 : ℚ) - z.2.2)
  obtain ⟨B,hB⟩ := Infinite.exists_notMem_finset bad
  refine ⟨B, ?_⟩
  intro x hx y hy h
  change x.1 + x.2 * B = y.1 + y.2 * B at h
  by_cases he : x.2 = y.2
  · rw [he] at h
    exact Prod.ext (add_right_cancel h) he
  · exfalso
    apply hB
    refine mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
    dsimp
    apply (div_eq_iff (sub_ne_zero.mpr (show (x.2:ℚ) ≠ y.2 by exact_mod_cast he))).2
    linarith

/-- For a fixed f the same target works for every admissible partial
translation. The subset D consists of endpoints and g maps them back. -/
theorem flatten (S : Finset α) (f : α → ℚ) :
    ∃ U : Finset ℚ, U.card = S.card ∧
      ∀ (D : Finset α), D ⊆ S → ∀ (g : α → α) (h : ℚ),
      Set.MapsTo g (↑D) (↑S) → Set.InjOn g (↑D) →
      (∀ x ∈ D, f (g x) + h = f x) →
      D.card ≤ (U ∩ U.image (· + h)).card := by
  obtain ⟨B,hB⟩ := choose_offset (layers S f)
  refine ⟨(layers S f).image (encode B),
    (card_image_of_injOn hB).trans (card_layers _ _), ?_⟩
  intro D hD g h hg hinj he
  have sub : layers D f ⊆ layers S f := by
    intro p hp
    exact mem_layers.mpr ((mem_layers.mp hp).trans_le
      (card_le_card (filter_subset_filter _ hD)))
  rw [← card_layers D f]
  apply card_le_card_of_injOn (encode B) _ (hB.mono sub)
  intro p hp
  refine mem_inter.mpr ⟨mem_image_of_mem _ (sub hp), mem_image.mpr
    ⟨encode B (p.1-h, p.2), mem_image_of_mem _ ?_, ?_⟩⟩
  · apply mem_layers.mpr
    apply (mem_layers.mp hp).trans_le
    apply card_le_card_of_injOn g
    · intro x hx
      obtain ⟨hx,hf⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      exact ⟨hg hx, eq_sub_of_add_eq ((he x hx).trans hf)⟩
    · exact hinj.mono (filter_subset _ _)
  · simp only [encode]
    ring

/-- The two input sets and the coefficient are fixed before the two
displacements are specified. There is no dependence on their heights. -/
theorem linear (S T : Finset ℚ) (c : ℚ) :
    ∃ U : Finset ℚ, U.card = S.card * T.card ∧
      ∀ (n : ℕ), 0 < n → ∀ (α β : ℝ) (a b : ℚ),
        addOverlap S n α a → addOverlap T n β b →
          addOverlap U n (α + β) (c * a + b) := by
  let f : ℚ × ℚ → ℚ := fun p => c * p.1 + p.2
  obtain ⟨U, hU, hall⟩ := flatten (S ×ˢ T) f
  rw [card_product] at hU
  refine ⟨U,hU,?_⟩
  intro n hn α β a b ha hb
  let A := S ∩ S.image (· + a)
  let B := T ∩ T.image (· + b)
  let g : ℚ × ℚ → ℚ × ℚ := fun p => (p.1 - a, p.2 - b)
  have hcard := hall (A ×ˢ B)
    (product_subset_product inter_subset_left inter_subset_left)
    g (c * a + b) (by
      intro p hp
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      obtain ⟨x,hx',xe⟩ := mem_image.mp (mem_inter.mp hx).2
      obtain ⟨y,hy',ye⟩ := mem_image.mp (mem_inter.mp hy).2
      change (p.1 - a,p.2 - b) ∈ S ×ˢ T
      rw [← xe, ← ye, add_sub_cancel_right, add_sub_cancel_right]
      exact mem_product.mpr ⟨hx',hy'⟩) (by
      intro p _ q _ h
      exact Prod.ext (sub_left_inj.mp (Prod.mk.inj h).1) (sub_left_inj.mp (Prod.mk.inj h).2))
    (by intro p _; dsimp [f,g]; ring)
  rw [card_product] at hcard
  unfold addOverlap at *
  rw [hU, Nat.cast_mul, neg_add, Real.rpow_add (by positivity)]
  calc
    _ = ((n:ℝ)^(-α) * S.card) * ((n:ℝ)^(-β) * T.card) := by ring
    _ ≤ (A.card:ℝ) * B.card := mul_le_mul ha hb (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast hcard

end Erdos52.Push
end SourcePush

/- Erdos52/Separation.lean -/
section SourceSeparation
/-!
# From the finite intersection bound to an admissible tree
A list stores past multipliers with the most recent first. A difference
has no contribution from the start, which is the same for both paths.
-/

open Finset
open scoped BigOperators Classical
namespace Erdos52

/-- Estimate I at one size, one multiplicative auxiliary set, and one
upper bound on the sizes of *both* additive auxiliary sets. -/
def IntersectionAt (n : ℕ) (Z : Finset ℚ) (θ η : ℝ) (volume : ℕ) (B : ℝ) : Prop :=
  ∀ U V : Finset ℚ, U.Nonempty → V.Nonempty → U.card ≤ volume → V.card ≤ volume →
    ∀ F : Finset ℚ, (∀ r ∈ F, mulOverlap Z n θ r ∧
      ∃ b : ℚ, b ≠ 0 ∧ addOverlap V n η b ∧ addOverlap U n η (r * b)) →
        (F.card : ℝ) ≤ B

namespace Separation

variable {n : ℕ} {η : ℝ} {T : Finset ℚ}

lemma relax {α β : ℝ} {h : ℚ} (hn : 1 ≤ n) (hab : α ≤ β)
    (hh : addOverlap T n α h) : addOverlap T n β h := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn'
    (neg_le_neg hab)) (Nat.cast_nonneg _)).trans hh

/-- Difference set after a sequence of dilations and popular translations. -/
def Diff (n : ℕ) (T : Finset ℚ) (η : ℝ) : List ℚ → ℚ → Prop
  | [], d => d = 0
  | r :: rs, d => ∃ d' a b : ℚ, Diff n T η rs d' ∧ addOverlap T n η a ∧
      addOverlap T n η b ∧ d = r * d' + (a - b)

def Bad (n : ℕ) (T : Finset ℚ) (η : ℝ) (rs : List ℚ) (r : ℚ) : Prop :=
  ∃ d a b : ℚ, Diff n T η rs d ∧ d ≠ 0 ∧ addOverlap T n η a ∧
    addOverlap T n η b ∧ r * d = a - b

theorem pair_set (T : Finset ℚ) (hn : 0 < n) (η : ℝ) :
    ∃ U : Finset ℚ, U.card = T.card * T.card ∧
      ∀ a b, addOverlap T n η a → addOverlap T n η b →
        addOverlap U n (η + η) (a - b) := by
  obtain ⟨U,hU,hu⟩ := Push.linear T T 1
  refine ⟨U,hU,?_⟩
  intro a b ha hb
  simpa only [one_mul, sub_eq_add_neg] using
    hu n hn η η a (-b) ha (addOverlap_neg hb)

theorem diff_set (T : Finset ℚ) (hn : 0 < n) (η : ℝ) (rs : List ℚ) :
    ∃ U : Finset ℚ, U.card = (T.card * T.card)^rs.length ∧
      ∀ d, Diff n T η rs d → addOverlap U n (rs.length * (η + η)) d := by
  induction rs with
  | nil =>
    refine ⟨{0},by simp, ?_⟩
    intro d hd
    change d = 0 at hd
    subst d
    simp [addOverlap]
  | cons r rs ih =>
    obtain ⟨V,hV,hv⟩ := ih
    obtain ⟨W,hW,hw⟩ := pair_set T hn η
    obtain ⟨U,hU,hu⟩ := Push.linear V W r
    refine ⟨U,by rw [hU,hV,hW,List.length_cons,pow_succ],?_⟩
    intro d hd
    rw [Diff] at hd
    obtain ⟨d',a,b,hd',ha,hb,rfl⟩ := hd
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact hu n hn _ _ _ _ (hv d' hd') (hw a b ha hb)

/-- Both directions of the sign in the collision equation matter.
The gap is always the old first endpoint minus the second. -/
theorem recover {rs : List ℚ} {r x x' y : ℚ}
    (h : ¬ Bad n T η rs r) (hd : Diff n T η rs (x - x'))
    (hx : addOverlap T n η (y - r*x)) (hx' : addOverlap T n η (y - r*x')) :
    x = x' := by
  by_contra hne
  exact h ⟨x-x', y-r*x', y-r*x, hd, sub_ne_zero.mpr hne, hx', hx, by ring⟩

variable {R X : Type*} [Fintype R] [Fintype X] {Z : Finset ℚ} {θ B : ℝ}
  {depth : ℕ}

theorem few_bad (hn : 0 < n) (hT : T.Nonempty) (hη : 0 ≤ η)
    (dil : R → ℚ) (hinj : Function.Injective dil)
    (hmul : ∀ r, mulOverlap Z n θ (dil r))
    (hI : IntersectionAt n Z θ ((depth+1:ℝ)*(η+η))
      ((T.card * T.card)^(depth+1)) B)
    (rs : List ℚ) (hlen : rs.length < depth) :
    ((univ.filter (fun r => Bad n T η rs (dil r))).card : ℝ) ≤ B := by
  obtain ⟨U,hU,hu⟩ := pair_set T hn η
  obtain ⟨V,hV,hv⟩ := diff_set T hn η rs
  have hp : 0 < T.card * T.card := Nat.mul_pos (card_pos.mpr hT) (card_pos.mpr hT)
  have hu' : U.Nonempty := card_pos.mp (hU.symm ▸ hp)
  have hv' : V.Nonempty := card_pos.mp (hV.symm ▸ pow_pos hp _)
  have uVol : U.card ≤ (T.card * T.card)^(depth+1) := by
    rw [hU]
    exact Nat.le_self_pow (by omega) _
  have vVol : V.card ≤ (T.card * T.card)^(depth+1) := by
    rw [hV]
    exact Nat.pow_le_pow_right hp (by omega)
  rw [← card_image_of_injective _ hinj]
  apply hI U V hu' hv' uVol vVol
  intro r hr
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  obtain ⟨d,a,b,hd,hne,ha,hb,he⟩ := (mem_filter.mp hz).2
  refine ⟨hmul z,d,hne,relax hn ?_ (hv d hd),?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show rs.length ≤ depth+1 by omega)) (add_nonneg hη hη)
  · rw [he]
    exact relax hn (le_mul_of_one_le_left (add_nonneg hη hη) (by simp)) (hu a b ha hb)

open Walk

/-- Construct the allowed histories from a geometric description of the
support. Each exceptional list has a pointwise cost at most B times m. -/
theorem make_tree (K : Kernel X R) (pos : X → ℚ) (hpos : Function.Injective pos)
    (dil : R → ℚ) (hinj : Function.Injective dil)
    (hn : 0 < n) (hT : T.Nonempty) (hη : 0 ≤ η)
    (hmul : ∀ r, mulOverlap Z n θ (dil r))
    (hsupp : ∀ r x y, 0 < K.mass r x y → addOverlap T n η (pos y - dil r * pos x))
    (hI : IntersectionAt n Z θ ((depth+1:ℝ)*(η+η))
      ((T.card * T.card)^(depth+1)) B)
    {m : ℝ} (hm : 0 ≤ m) (hcost : ∀ r x, ∑ y, K.mass r x y ≤ m) :
    Nonempty (K.Tree depth (B*m)) := by
  let allowed := fun (i : ℕ) (S : Finset X) =>
    ∃ rs : List ℚ, rs.length = i ∧ ∀ x ∈ S, ∀ x' ∈ S, Diff n T η rs (pos x - pos x')
  refine ⟨⟨allowed,?_,?_⟩⟩
  · intro x
    exact ⟨[],rfl,by simp [Diff]⟩
  intro i hi S hS
  obtain ⟨rs,hlen,hs⟩ := hS
  let bad := univ.filter fun r => Bad n T η rs (dil r)
  refine ⟨bad,?_,?_⟩
  · intro x _
    calc
      _ ≤ ∑ _r ∈ bad, m := sum_le_sum (fun r _ => hcost r x)
      _ = (bad.card:ℝ)*m := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (few_bad hn hT hη dil hinj hmul hI rs
        (by omega)) hm
  intro r hr
  have good : ¬ Bad n T η rs (dil r) := fun h => hr (mem_filter.mpr ⟨mem_univ _,h⟩)
  let S' := univ.filter fun y => ∃ x ∈ S, 0 < K.mass r x y
  refine ⟨S', ⟨dil r :: rs,by simp [hlen],?_⟩,?_,?_⟩
  · intro y hy y' hy'
    obtain ⟨x,hx,hxy⟩ := (mem_filter.mp hy).2
    obtain ⟨x',hx',hx'y'⟩ := (mem_filter.mp hy').2
    rw [Diff]
    exact ⟨pos x - pos x',_,_,hs x hx x' hx',
      hsupp r x y hxy, hsupp r x' y' hx'y',by ring⟩
  · intro x hx y hy
    exact mem_filter.mpr ⟨mem_univ _,x,hx,hy⟩
  · intro x hx x' hx' y hy hy'
    exact hpos (recover good (hs x hx x' hx') (hsupp r x y hy) (hsupp r x' y hy'))

end Separation
end Erdos52
end SourceSeparation

/- Erdos52/Endgame.lean -/
section SourceEndgame
/-!
# Finite version of the probability comparison in Section 4
The statements below use ordinary finite sums and explicit numerical bounds.
No asymptotic error term or independence of successive exclusions is assumed.
-/
open Finset
open scoped BigOperators Classical

namespace Erdos52.Walk
variable {X R : Type*} [Fintype X] [Fintype R] {n k : ℕ}
  {T Z : Finset ℚ} {η θ B p m : ℝ}

/-- Combine the two resampling matrices with the exact finite intersection
input. Both w and p are bounds, and need not be normalized probabilities. -/
theorem comparison (M P : Step X) (label : X → X → R)
    (pos : X → ℚ) (hinj : Function.Injective pos)
    (dil : R → ℚ) (hdil : Function.Injective dil)
    (hmove : ∀ x z, 0 < M.p x z → pos z = dil (label x z) * pos x)
    (hshift : ∀ z y, 0 < P.p z y → addOverlap T n η (pos y - pos z))
    (hmul : ∀ r, mulOverlap Z n θ (dil r))
    (hn : 0 < n) (hT : T.Nonempty) (hη : 0 ≤ η)
    (hI : IntersectionAt n Z θ ((k+1:ℝ)*(η+η))
      ((T.card * T.card)^(k+1)) B)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hW : ∀ x z, M.p x z ≤ w (label x z))
    (hm : 0 ≤ m) (hM : ∀ x z, M.p x z ≤ m)
    (hp : 0 ≤ p) (hP : ∀ x y, P.p x y ≤ p)
    (hB : 0 ≤ B) :
    (Fintype.card X:ℝ) - k * (M.loss + P.loss) ≤
      Fintype.card X * ((Fintype.card X:ℝ) * ((∑ r, w r)*p)^k + k * (B*m)) := by
  let K := M.compose P label
  have hsupp : ∀ r x y, 0 < K.mass r x y → addOverlap T n η (pos y - dil r * pos x) := by
    intro r x y he
    obtain ⟨z,hl,hxz,hzy⟩ := M.joint_pos P label he
    have eq := hmove x z hxz
    rw [hl] at eq
    rw [← eq]
    exact hshift z y hzy
  obtain ⟨A⟩ := Separation.make_tree K pos hinj dil hdil hn hT hη hmul hsupp hI hm
    (M.label_cost P label pos hinj dil hmove hm hM)
  have h := A.comparison (mul_nonneg hB hm) (fun r => w r * p)
    (fun r => mul_nonneg (hw r) hp) (M.label_bound P label pos hinj dil hmove w hw hW hp hP)
  rw [← sum_mul] at h
  exact le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (M.compose_loss P label) (Nat.cast_nonneg k)) _) h

/-- The two powers involving the class size cancel exactly. -/
theorem cancel {N W p ε μ δ : ℝ} (hN : 1 ≤ N) (hW0 : 0 ≤ W)
    (hW : W ≤ N^(μ-ε+3*δ)) (hp : p ≤ N^(-ε-μ+3*δ))
    (hδ : 6*δ ≤ ε) : W*p ≤ N^(-ε) := by
  have hn : 0 < N := by linarith
  calc
    W*p ≤ W * N^(-ε-μ+3*δ) := mul_le_mul_of_nonneg_left hp hW0
    _ ≤ N^(μ-ε+3*δ) * N^(-ε-μ+3*δ) :=
      mul_le_mul_of_nonneg_right hW (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Turning the exponent margin into a numerical upper bound. -/
theorem decay {n N q ε : ℝ} (hn : 4 ≤ n) (hN : N ≤ n)
    (hq0 : 0 ≤ q) (hq : q ≤ n ^ (-ε)) (hk : 2 ≤ (k:ℝ)*ε) :
    N * q^k ≤ 1/4 := by
  have hn0 : 0 < n := by linarith
  calc
    _ ≤ n * (n ^ (-ε))^k := mul_le_mul hN (pow_le_pow_left₀ hq0 hq k)
      (pow_nonneg hq0 _) hn0.le
    _ = n ^ ((1:ℝ) + (-ε)*k) := by
      rw [Real.rpow_add hn0,Real.rpow_one, Real.rpow_mul_natCast hn0.le]
    _ ≤ n^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ _ := by
      rw [Real.rpow_neg_one,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn

theorem contradiction {N L q ε τ n : ℝ} (hN : 0 < N) (hNn : N ≤ n) (hn : 4 ≤ n)
    (hq0 : 0 ≤ q) (hq : q ≤ n^(-ε)) (hk : 2 ≤ (k:ℝ)*ε)
    (hloss : k*L ≤ N/4) (hbad : k*τ ≤ 1/4)
    (hbound : N - k*L ≤ N*(N*q^k + k*τ)) : False := by
  have h := decay hn hNn hq0 hq hk
  have ht := mul_le_mul_of_nonneg_left (add_le_add h hbad) hN.le
  linarith

/-- No such pair of finite resampling steps can exist under the arithmetic
intersection bound and the entrywise estimates of Section 4. -/
theorem impossible [Nonempty X] (M P : Step X) (label : X → X → R)
    (pos : X → ℚ) (hinj : Function.Injective pos)
    (dil : R → ℚ) (hdil : Function.Injective dil)
    (hmove : ∀ x z, 0 < M.p x z → pos z = dil (label x z) * pos x)
    (hshift : ∀ z y, 0 < P.p z y → addOverlap T n η (pos y - pos z))
    (hmul : ∀ r, mulOverlap Z n θ (dil r))
    (hn : 4 ≤ n) (hNn : Fintype.card X ≤ n) (hT : T.Nonempty) (hη : 0 ≤ η)
    (hI : IntersectionAt n Z θ ((k+1:ℝ)*(η+η))
      ((T.card * T.card)^(k+1)) B)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (hW : ∀ x z, M.p x z ≤ w (label x z))
    (hm : 0 ≤ m) (hM : ∀ x z, M.p x z ≤ m)
    (hp : 0 ≤ p) (hP : ∀ x y, P.p x y ≤ p)
    (hB : 0 ≤ B) {ε μ δ : ℝ} (hδ : 6*δ ≤ ε) (hk : 2 ≤ (k:ℝ)*ε)
    (hwsum : ∑ r, w r ≤ (n:ℝ)^(μ-ε+3*δ))
    (hpbound : p ≤ (n:ℝ)^(-ε-μ+3*δ))
    (hloss : k*(M.loss + P.loss) ≤ (Fintype.card X:ℝ)/4)
    (hbad : k*(B*m) ≤ 1/4) : False := by
  have h := comparison M P label pos hinj dil hdil hmove hshift hmul
    (by omega) hT hη hI w hw hW hm hM hp hP hB
  have hw0 : 0 ≤ ∑ r, w r := sum_nonneg fun r _ => hw r
  have hq := cancel (by exact_mod_cast (show 1 ≤ n by omega)) hw0 hwsum hpbound hδ
  exact contradiction (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast hNn)
    (by exact_mod_cast hn) (mul_nonneg hw0 hp) hq hk hloss hbad h

end Erdos52.Walk
end SourceEndgame

/- Erdos52/Partners.lean -/
section SourcePartners
/-! Exact pointwise bounds for the two kinds of partner moves in Section 4. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Walk

variable {X G : Type*} [Fintype X] [Fintype G] [Nonempty X]
  {n : ℕ} {Z T : Finset ℚ} {η θ : ℝ}

noncomputable def diffFiber (p : X → ℚ) (h : ℚ) : Finset X :=
  univ.filter fun u => ∃ v, p u - p v = h

noncomputable def ratioFiber (p : X → ℚ) (r : ℚ) : Finset X :=
  univ.filter fun u => ∃ v, p u / p v = r

noncomputable def neighbors (p : X → ℚ) (Z : Finset ℚ) (n : ℕ) (θ : ℝ) (u : X) :=
  univ.filter fun v => mulOverlap Z n θ (p u / p v)

structure Additive (A : Blocks X G) (p : X → ℚ)
    (T : Finset ℚ) (n : ℕ) (η : ℝ) : Prop where
  eqn : ∀ g, ∀ x ∈ A.members g, ∀ y ∈ A.members g,
    p x + p (A.partner g x) = p y + p (A.partner g y)
  pop : ∀ g, ∀ x ∈ A.members g, ∀ y ∈ A.members g,
    addOverlap T n η (p y - p x)

structure Multiplicative (M : Blocks X G) (p : X → ℚ)
    (Z : Finset ℚ) (n : ℕ) (θ : ℝ) : Prop where
  eqn : ∀ g, ∀ x ∈ M.members g, ∀ y ∈ M.members g,
    p x * p (M.partner g x) = p y * p (M.partner g y)
  pop : ∀ g, ∀ x ∈ M.members g, ∀ y ∈ M.members g,
    mulOverlap Z n θ (p y / p x)

variable {p : X → ℚ} {A M : Blocks X G}

theorem Additive.off_pos (a : Additive A p T n η) {x y : X}
    (h : 0 < A.step.off.p x y) : x ≠ y ∧ addOverlap T n η (p y - p x) := by
  have hne : x ≠ y := by intro e; simp [Step.off,e] at h
  have h' : 0 < A.step.p x y := by simpa [Step.off,hne] using h
  obtain ⟨g,hx,hy⟩ := A.positive h'
  exact ⟨hne,a.pop g x hx y hy⟩

theorem Additive.off_bound (a : Additive A p T n η) (hinj : Function.Injective p)
    {b q : ℝ} (hb : 0 ≤ b) (hsize : A.SmallAtoms b) (hq : 0 ≤ q)
    (hcount : ∀ h : ℚ, h ≠ 0 → ((diffFiber p h).card:ℝ) ≤ Fintype.card X * q)
    (x y : X) : A.step.off.p x y ≤ q*b := by
  by_cases he : x = y
  · simpa [Step.off,he] using mul_nonneg hq hb
  have hne := sub_ne_zero.mpr (hinj.ne (Ne.symm he))
  have ent := A.entry_of_partner hb hsize x y (diffFiber p (p y - p x)) (by
    intro g hx hy
    exact mem_filter.mpr ⟨mem_univ _, A.partner g y, by linarith [a.eqn g x hx y hy]⟩)
  simp only [Step.off,he,ite_false]
  refine ent.trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (mul_le_mul_of_nonneg_right (hcount _ hne) hb).trans (le_of_eq (by ring))

theorem Multiplicative.move (h : Multiplicative M p Z n θ)
    {x y : X} (he : 0 < M.step.p x y) : mulOverlap Z n θ (p y / p x) := by
  obtain ⟨g,hx,hy⟩ := M.positive he
  exact h.pop g x hx y hy

noncomputable def weight (p : X → ℚ) (b : ℝ) (r : ℚ) : ℝ :=
  ((ratioFiber p r).card:ℝ) * b / Fintype.card X

omit [Nonempty X] in
lemma weight_nonneg (p : X → ℚ) {b : ℝ} (hb : 0 ≤ b) (r : ℚ) : 0 ≤ weight p b r := by
  unfold weight
  positivity

theorem Multiplicative.weight_bound (h : Multiplicative M p Z n θ)
    (hp : ∀ x, 0 < p x) {b : ℝ} (hb : 0 ≤ b) (hsize : M.SmallAtoms b)
    (x y : X) : M.step.p x y ≤ weight p b (p y / p x) := by
  apply M.entry_of_partner hb hsize x y
  intro g hx hy
  refine mem_filter.mpr ⟨mem_univ _, M.partner g y, ?_⟩
  rw [div_eq_div_iff (hp _).ne' (hp _).ne', mul_comm (p (M.partner g x))]
  exact h.eqn g x hx y hy

omit [Nonempty X] in
/-- For a fixed partner u, count admissible r via v with u = r * v.
This is a surjection, and the proof needs no choice of a canonical v. -/
lemma sum_ratioFiber {R : Type*} [Fintype R] (p : X → ℚ)
    (dil : R → ℚ) (hi : Function.Injective dil)
    (hr : ∀ r, mulOverlap Z n θ (dil r)) {D : ℝ}
    (hd : ∀ u, ((neighbors p Z n θ u).card:ℝ) ≤ D) :
    ∑ r, ((ratioFiber p (dil r)).card:ℝ) ≤ (Fintype.card X:ℝ) * D := by
  let good (u : X) := univ.filter fun r => ∃ v, p u / p v = dil r
  have count (u : X) : (good u).card ≤ (neighbors p Z n θ u).card := by
    rw [← card_image_of_injective _ hi]
    apply le_trans _ (card_image_le (s := neighbors p Z n θ u) (f := fun v => p u / p v))
    apply card_le_card
    intro q hq
    obtain ⟨r,hg,rfl⟩ := mem_image.mp hq
    obtain ⟨v,hv⟩ := (mem_filter.mp hg).2
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,by rw [hv]; exact hr r⟩,hv⟩
  have swap : ∑ r, ((ratioFiber p (dil r)).card:ℝ) = ∑ u, ((good u).card:ℝ) := by
    calc
      _ = ∑ r, ∑ u, if ∃ v, p u / p v = dil r then (1:ℝ) else 0 := by
        exact sum_congr rfl fun r _ => by simp [ratioFiber]
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun u _ => by simp [good]
  rw [swap]
  calc
    _ ≤ ∑ _u : X, D := sum_le_sum fun u _ =>
      (Nat.cast_le.mpr (count u)).trans (hd u)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem sum_weight {R : Type*} [Fintype R] (p : X → ℚ)
    (dil : R → ℚ) (hi : Function.Injective dil)
    (hr : ∀ r, mulOverlap Z n θ (dil r)) {D b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ u, ((neighbors p Z n θ u).card:ℝ) ≤ D) :
    ∑ r, weight p b (dil r) ≤ D*b := by
  unfold weight
  rw [← sum_div, ← sum_mul,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (mul_le_mul_of_nonneg_right (sum_ratioFiber p dil hi hr hd) hb).trans
    (le_of_eq (by ring))

end Erdos52.Walk
end SourcePartners

/- Erdos52/BlockBound.lean -/
section SourceBlockBound
/-! Exclude simultaneously large representation blocks with small label
and difference fibers. These are finite numerical inequalities. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Walk

variable {X G F : Type*} [Fintype X] [Fintype G] [Fintype F] [Nonempty X]
  {n k : ℕ} {Z T : Finset ℚ} {η θ ε μ δ ρ : ℝ}

theorem one_popular (Z : Finset ℚ) (hn : 1 ≤ n) (hθ : 0 ≤ θ) :
    mulOverlap Z n θ 1 := by
  have hpow : (n:ℝ)^(-θ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  refine ⟨by norm_num,?_⟩
  have he : Z.image ((1:ℚ) * ·) = Z := by ext; simp
  rw [he,inter_self]
  exact mul_le_of_le_one_left (by positivity) hpow

/-- A lower bound on the number of represented pairs controls total loss. -/
theorem Blocks.loss_le (A : Blocks X G)
    (h : (1-ρ)*(Fintype.card X:ℝ)^2 ≤ (A.covered:ℝ)) :
    A.step.loss ≤ (Fintype.card X:ℝ) * ρ := by
  have hp : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [A.loss_eq, sub_le_comm, le_div_iff₀ hp]
  linarith

theorem block_contradiction
    (p : X → ℚ) (hp : ∀ x, 0 < p x) (hi : Function.Injective p)
    (A : Blocks X G) (M : Blocks X F)
    (ha : Additive A p T n η) (hm : Multiplicative M p Z n θ)
    (hn : 4 ≤ n) (hNn : Fintype.card X ≤ n) (hT : T.Nonempty) (hη : 0 ≤ η)
    (hθ : 0 ≤ θ)
    (hI : IntersectionAt n Z θ ((k+1:ℝ)*(η+η))
      ((T.card * T.card)^(k+1)) ((n:ℝ)^δ))
    (hdeg : ∀ u, ((neighbors p Z n θ u).card:ℝ) ≤ (n:ℝ)^(μ+2*δ))
    (hdif : ∀ h : ℚ, h ≠ 0 →
      ((diffFiber p h).card:ℝ) ≤ (Fintype.card X:ℝ) * (n:ℝ)^(-μ+2*δ))
    (haSize : A.SmallAtoms ((n:ℝ)^(-ε+δ)))
    (hmSize : M.SmallAtoms ((n:ℝ)^(-ε+δ)))
    (haCover : (1-ρ)*(Fintype.card X:ℝ)^2 ≤ (A.covered:ℝ))
    (hmCover : (1-ρ)*(Fintype.card X:ℝ)^2 ≤ (M.covered:ℝ))
    (hδ : 6*δ ≤ ε) (hk : 2 ≤ (k:ℝ)*ε)
    (hloss : k*(2*ρ + (n:ℝ)^(-ε+δ)) ≤ 1/4)
    (hbad : k*((n:ℝ)^δ * (n:ℝ)^(-ε+δ)) ≤ 1/4) : False := by
  let b := (n:ℝ)^(-ε+δ)
  let q := (n:ℝ)^(-μ+2*δ)
  have hb : 0 ≤ b := by unfold b; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  let L : X → X → ℚ := fun x y => if 0 < M.step.p x y then p y / p x else 1
  let R := (univ : Finset (X × X)).image fun z => L z.1 z.2
  let label : X → X → R := fun x y => ⟨L x y, mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩⟩
  let dil : R → ℚ := Subtype.val
  have hinj : Function.Injective dil := Subtype.val_injective
  have hmove : ∀ x z, 0 < M.step.p x z → p z = dil (label x z)*p x := by
    intro x z h
    change p z = L x z * p x
    rw [show L x z = p z / p x by simp [L,h],div_mul_cancel₀ _ (hp x).ne']
  have hmul : ∀ r, mulOverlap Z n θ (dil r) := by
    intro r
    obtain ⟨⟨x,z⟩,_,he⟩ := mem_image.mp r.property
    change mulOverlap Z n θ r.val
    rw [← he]
    dsimp only [L]
    split
    · next h => exact hm.move h
    · exact one_popular Z (by omega) hθ
  let w := fun r => weight p b (dil r)
  have hW : ∀ x z, M.step.p x z ≤ w (label x z) := by
    intro x z
    change M.step.p x z ≤ weight p b (L x z)
    by_cases h : 0 < M.step.p x z
    · simp only [L,h,ite_true]
      exact hm.weight_bound hp hb hmSize x z
    · exact le_trans (le_of_not_gt h) (weight_nonneg _ hb _)
  have hsum : ∑ r, w r ≤ (n:ℝ)^(μ-ε+3*δ) := by
    apply (sum_weight p dil hinj hmul hb hdeg).trans
    unfold b
    rw [← Real.rpow_add hn']
    exact le_of_eq (congrArg (fun a : ℝ => (n:ℝ)^a) (by ring))
  have hpp : q*b ≤ (n:ℝ)^(-ε-μ+3*δ) := by
    unfold q b
    rw [← Real.rpow_add hn']
    exact le_of_eq (congrArg (fun a : ℝ => (n:ℝ)^a) (by ring))
  have hl : k*(M.step.loss + A.step.off.loss) ≤ (Fintype.card X:ℝ)/4 := by
    have ll : M.step.loss + A.step.off.loss ≤
        Fintype.card X * (2*ρ + b) := by
      have hA := A.loss_off_le hb haSize
      rw [← A.loss_eq] at hA
      linarith [M.loss_le hmCover,A.loss_le haCover]
    apply (mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg k)).trans
    change (k:ℝ) * (2 * ρ + b) ≤ 1/4 at hloss
    linarith [mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg (Fintype.card X) :
      (0:ℝ) ≤ Fintype.card X)]
  exact impossible M.step A.step.off label p hi dil hinj hmove
    (fun _ _ h => (ha.off_pos h).2) hmul hn hNn hT hη hI w (fun _ => weight_nonneg _ hb _)
    hW hb (M.atom_bound hb hmSize) (mul_nonneg hq hb) (ha.off_bound hi hb haSize hq hdif)
    (by positivity) hδ hk hsum hpp hl hbad

end Erdos52.Walk
end SourceBlockBound

/- Erdos52/Layer.lean -/
section SourceLayer
open Finset
open scoped BigOperators Classical
namespace Erdos52

/-- Fixed differences when each point lies in a star of popular quotients.
Two members of one star have quotient in the product of two popular sets.
This input is stated only for stars whose centers are positive. -/
def StarDifferenceAt (n : ℕ) (Z : Finset ℚ) (θ B : ℝ) : Prop :=
  ∀ D C : Finset ℚ, D.card ≤ n → C.card ≤ n →
    (∀ x ∈ D, 0 < x) → (∀ x ∈ C, 0 < x) →
    (∀ x ∈ D, ∃ c ∈ C, mulOverlap Z n θ (c / x)) →
    ∀ h : ℚ, h ≠ 0 → ((D.filter (fun u => ∃ v ∈ D, u-v = h)).card:ℝ) ≤ C.card * B

namespace Walk
variable {n l : ℕ} {δ θ : ℝ} {Z A : Finset ℚ}

lemma in_ball (r : ℚ → ℚ → Prop) (D : Finset ℚ) (u v : ℚ) (hv : v ∈ D) (h : r u v) :
    v ∈ Stars.ball r D u := mem_filter.mpr ⟨hv,h⟩

lemma layer_bound (hn : 1 ≤ n) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hl : 1 ≤ (l:ℝ)*δ) (hln : (l:ℝ)+1 ≤ (n:ℝ)^δ)
    (hsize : A.card = n) (hpos : ∀ x ∈ A, 0 < x)
    (hII : StarDifferenceAt n Z θ ((n:ℝ)^δ)) :
    ∃ (D : Finset ℚ) (μ : ℝ), D ⊆ A ∧ (n:ℝ)/((l:ℝ)+1) ≤ D.card ∧
      (∀ u : D, ((neighbors (fun v : D => v.val) Z n θ u).card:ℝ) ≤ (n:ℝ)^(μ+2*δ)) ∧
      (∀ h : ℚ, h ≠ 0 → ((diffFiber (fun v : D => v.val) h).card:ℝ) ≤
        (Fintype.card D:ℝ) * (n:ℝ)^(-μ+2*δ)) := by
  let rel : ℚ → ℚ → Prop := fun x y => x=y ∨ mulOverlap Z n θ (x/y)
  obtain ⟨D,C,μ,hD,hC,hlarge,hcover,hcap,hd⟩ :=
    Stars.layer rel hn hδ (fun _ => Or.inl rfl) l hl A hsize
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine ⟨D,μ,hD,hlarge,?_,?_⟩
  · intro u
    have hb : (neighbors (fun v : D => v.val) Z n θ u).card ≤
        (Stars.ball rel D u.val).card := by
      apply card_le_card_of_injOn (fun v : D => v.val)
      · intro v hv
        exact in_ball rel D u.val v.val v.property (Or.inr (mem_filter.mp hv).2)
      · exact Subtype.val_injective.injOn
    exact (Nat.cast_le.mpr hb).trans ((hd u.val u.property).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)))
  intro h hne
  have hrel : ∀ x ∈ D, ∃ c ∈ C, mulOverlap Z n θ (c/x) := by
    intro x hx
    obtain ⟨c,hc,he⟩ := hcover x hx
    refine ⟨c,hc,?_⟩
    rcases he with he|he
    · rw [he,div_self (hpos _ (hD hx)).ne']
      exact one_popular Z hn hθ
    · exact he
  have hcnt := hII D C ((card_le_card hD).trans hsize.le)
    ((card_le_card hC).trans hsize.le) (fun _ h => hpos _ (hD h))
    (fun _ h => hpos _ (hC h)) hrel h hne
  have hb : (diffFiber (fun v : D => v.val) h).card ≤
      (D.filter (fun u => ∃ v ∈ D, u-v=h)).card := by
    apply card_le_card_of_injOn (fun v : D => v.val)
    · intro u hu
      obtain ⟨v,hv⟩ := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨u.property,v.val,v.property,hv⟩
    · exact Subtype.val_injective.injOn
  have hsize' : (n:ℝ) ≤ (D.card:ℝ) * (n:ℝ)^δ :=
    ((div_le_iff₀ (by positivity : 0 < (l:ℝ)+1)).mp hlarge).trans
      (mul_le_mul_of_nonneg_left hln (by positivity))
  rw [Fintype.card_coe]
  apply ((Nat.cast_le.mpr hb).trans hcnt).trans
  calc
    _ = ((C.card:ℝ)*(n:ℝ)^μ) * (n:ℝ)^(δ-μ) := by
      rw [mul_assoc,← Real.rpow_add hn0,show μ+(δ-μ)=δ by ring]
    _ ≤ ((D.card:ℝ)*(n:ℝ)^δ) * (n:ℝ)^(δ-μ) :=
      mul_le_mul_of_nonneg_right (hcap.trans hsize') (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hn0,show δ+(δ-μ)= -μ+2*δ by ring]

end Walk
end Erdos52
end SourceLayer

/- Erdos52/Fibers.lean -/
section SourceFibers
/-! Construct valid resampling blocks from an arbitrary family of accepted pairs.
The key separates partners for a fixed first coordinate. We discard all
fibers below a threshold with a single cardinality estimate. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Walk

variable {X C : Type*} [Fintype X] [Nonempty X] [DecidableEq C]

structure Coloring (X C : Type*) where
  good : Finset (X × X)
  key : X × X → C
  cancel : ∀ x y z, key (x,y) = key (x,z) → y = z

namespace Coloring

variable (f : Coloring X C)

noncomputable def colors := f.good.image f.key

noncomputable def fiber (c : C) := f.good.filter (fun p => f.key p = c)

noncomputable def firsts (c : C) := (f.fiber c).image Prod.fst

omit [Fintype X] [Nonempty X] in
lemma mem_firsts {c : C} {x : X} :
    x ∈ f.firsts c ↔ ∃ y, (x,y) ∈ f.good ∧ f.key (x,y) = c := by
  simp only [firsts,fiber,mem_image,mem_filter,Prod.exists]
  constructor
  · rintro ⟨x',y,h,rfl⟩
    exact ⟨y,h⟩
  · rintro ⟨y,h⟩
    exact ⟨x,y,h,rfl⟩

omit [Fintype X] [Nonempty X] in
lemma card_firsts (c : C) : (f.firsts c).card = (f.fiber c).card := by
  apply card_image_of_injOn
  rintro ⟨x,y⟩ h1 ⟨x',z⟩ h2 h
  change x = x' at h
  subst x'
  exact Prod.ext rfl (f.cancel x y z ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm))

omit [Fintype X] [Nonempty X] in
lemma total : ∑ c : f.colors, (f.firsts c.val).card = f.good.card := by
  simp_rw [f.card_firsts]
  refine (sum_attach f.colors (fun c => (f.fiber c).card)).trans ?_
  exact (card_eq_sum_card_fiberwise (show Set.MapsTo f.key (↑f.good) (↑f.colors)
    from fun _ h => mem_image_of_mem _ h)).symm

noncomputable def buddy (c : C) (x : X) : X :=
  if h : x ∈ f.firsts c then Classical.choose (f.mem_firsts.mp h)
  else Classical.choice (inferInstance : Nonempty X)

omit [Fintype X] in
omit [Fintype X] in
lemma buddy_ok {c : C} {x : X} (h : x ∈ f.firsts c) :
    (x,f.buddy c x) ∈ f.good ∧ f.key (x,f.buddy c x) = c := by
  rw [buddy,dite_eq_left h]
  exact Classical.choose_spec (f.mem_firsts.mp h)

noncomputable def cut (t : ℝ) (c : C) :=
  if t ≤ ((f.firsts c).card : ℝ) then f.firsts c else ∅

omit [Fintype X] [Nonempty X] in
lemma cut_le (t : ℝ) (c : C) : f.cut t c ⊆ f.firsts c := by
  unfold cut
  split <;> simp

noncomputable def blocks (t : ℝ) : Blocks X f.colors where
  members c := f.cut t c.val
  partner c x := f.buddy c.val x
  unique x c c' h h' heq := by
    have e := (f.buddy_ok (f.cut_le t c.val h)).2
    have e' := (f.buddy_ok (f.cut_le t c'.val h')).2
    rw [heq] at e
    exact Subtype.ext (e.symm.trans e')

omit [Fintype X] in
theorem incidence {t : ℝ} {c : f.colors} {x : X}
    (h : x ∈ (f.blocks t).members c) :
    (x,(f.blocks t).partner c x) ∈ f.good ∧
      f.key (x,(f.blocks t).partner c x) = c.val :=
  f.buddy_ok (f.cut_le t c.val h)

omit [Fintype X] in
theorem atoms {t : ℝ} (ht : 0 < t) : (f.blocks t).SmallAtoms t⁻¹ := by
  intro c h
  apply inv_anti₀ ht
  simp only [blocks,cut] at h ⊢
  split
  · assumption
  · next he => simp [he] at h

omit [Fintype X] in
theorem retained {t : ℝ} (ht : 0 ≤ t) :
    (f.good.card:ℝ) ≤ ((f.blocks t).covered:ℝ) + f.colors.card * t := by
  have h (c : f.colors) : ((f.firsts c.val).card:ℝ) ≤
      (((f.blocks t).members c).card:ℝ) + t := by
    simp only [blocks,cut]
    split
    · exact le_add_of_nonneg_right ht
    · next h => simpa using (le_of_not_ge h)
  have total := sum_le_sum (s := univ) fun c _ => h c
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at total
  rw [← f.total]
  unfold Blocks.covered
  push_cast
  exact total

end Coloring
end Erdos52.Walk
end SourceFibers

/- Erdos52/Restrict.lean -/
section SourceRestrict
/-!
# Restricting a smoothed coloring to a large subset
There is no entropy cost for learning a label of the degree layer. We
intersect its square with the original good pairs before pruning the fibers.
-/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Walk

abbrev Op := ℚ → ℚ → ℚ
abbrev RelQ := ℚ → ℚ → Prop
def outputs (op : Op) (A : Finset ℚ) :=
  (A ×ˢ A).image fun x => op x.1 x.2

/-- The color can be reused for different outputs. The key is the output
together with this color. -/
structure Cover (op : Op) (rel : RelQ) where
  good : Finset (ℚ × ℚ)
  color : ℚ × ℚ → ℕ
  same : ∀ a ∈ good, ∀ b ∈ good, op a.1 a.2 = op b.1 b.2 →
    color a = color b → rel a.1 b.1

namespace Cover

variable {op : Op} {rel : RelQ} (f : Cover op rel) {A D : Finset ℚ}

def Budget (A : Finset ℚ) (badCost colorCost : ℝ) :=
  (((A ×ˢ A) \ f.good).card:ℝ) ≤ badCost ∧
  ((f.good.image f.color).card:ℝ) ≤ colorCost

def Cancels (op : Op) (D : Finset ℚ) : Prop :=
  ∀ x ∈ D, ∀ y z : ℚ, op x y = op x z → y = z

def asPair (p : D × D) : ℚ × ℚ := (p.1.val,p.2.val)

noncomputable def restrict (hc : Cancels op D) : Coloring D (ℚ × ℕ) where
  good := univ.filter fun p => asPair p ∈ f.good
  key p := (op p.1.val p.2.val,f.color (asPair p))
  cancel x y z h := Subtype.ext (hc x x.property y z (Prod.mk.inj h).1)

lemma remaining (hc : Cancels op D) (hD : D ⊆ A) :
    D.card^2 ≤ (f.restrict hc).good.card + ((A ×ˢ A) \ f.good).card := by
  let bad := (univ : Finset (D × D)).filter fun p => asPair p ∉ f.good
  have hc' : (f.restrict hc).good.card + bad.card = D.card ^ 2 := by
    simpa [restrict,bad,Fintype.card_prod,pow_two] using
      card_filter_add_card_filter_not (s := (univ : Finset (D × D))) (fun p => asPair p ∈ f.good)
  rw [← hc']
  apply Nat.add_le_add_left
  apply card_le_card_of_injOn asPair
  · intro p hp
    exact mem_sdiff.mpr ⟨mem_product.mpr ⟨hD p.1.property,hD p.2.property⟩,
      (mem_filter.mp hp).2⟩
  · intro p _ q _ he
    exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Subtype.ext (Prod.mk.inj he).2)

lemma key_count (hc : Cancels op D) (hD : D ⊆ A) :
    (f.restrict hc).colors.card ≤ (outputs op A).card * (f.good.image f.color).card := by
  rw [← card_product]
  apply card_le_card
  intro c h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  refine mem_product.mpr ⟨?_,mem_image_of_mem f.color (mem_filter.mp hp).2⟩
  exact mem_image.mpr ⟨asPair p, mem_product.mpr ⟨hD p.1.property,hD p.2.property⟩,rfl⟩

variable [Nonempty D]

lemma block_prop (hc : Cancels op D) {t : ℝ} {g : (f.restrict hc).colors}
    {x y : D} (hx : x ∈ ((f.restrict hc).blocks t).members g)
    (hy : y ∈ ((f.restrict hc).blocks t).members g) :
    op x.val (((f.restrict hc).blocks t).partner g x).val =
      op y.val (((f.restrict hc).blocks t).partner g y).val ∧ rel x.val y.val := by
  obtain ⟨hu,he⟩ := (f.restrict hc).incidence hx
  obtain ⟨hv,he'⟩ := (f.restrict hc).incidence hy
  have h12 := Prod.mk.inj (he.trans he'.symm)
  exact ⟨h12.1, f.same _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2 h12.1 h12.2⟩

/-- Total losses due to restriction and to rejecting small keys. -/
theorem mass (hc : Cancels op D) (hD : D ⊆ A)
    {cost colors scale t : ℝ} (ht : 0 ≤ t) (hb : f.Budget A cost colors)
    (hs : ((outputs op A).card:ℝ) ≤ scale) :
    (D.card:ℝ)^2 ≤ (((f.restrict hc).blocks t).covered:ℝ) + cost + scale*colors*t := by
  have h1 : (D.card:ℝ)^2 ≤ ((f.restrict hc).good.card:ℝ) + ((A ×ˢ A \ f.good).card:ℝ) :=
    by exact_mod_cast f.remaining hc hD
  have h2 : ((f.restrict hc).colors.card:ℝ) ≤
      ((outputs op A).card:ℝ) * (f.good.image f.color).card := by
    exact_mod_cast f.key_count hc hD
  have h3 := (f.restrict hc).retained ht
  have hscale : 0 ≤ scale := (Nat.cast_nonneg _).trans hs
  have h4 := mul_le_mul_of_nonneg_right
    (h2.trans (mul_le_mul hs hb.2 (by positivity) hscale)) ht
  linarith [hb.1]

theorem enough (hc : Cancels op D) (hD : D ⊆ A)
    {cost colors scale t ρ : ℝ} (ht : 0 ≤ t) (hb : f.Budget A cost colors)
    (hs : ((outputs op A).card:ℝ) ≤ scale)
    (hn : cost + scale*colors*t ≤ ρ*(D.card:ℝ)^2) :
    (1-ρ)*(Fintype.card D:ℝ)^2 ≤ (((f.restrict hc).blocks t).covered:ℝ) := by
  rw [Fintype.card_coe]
  linarith [f.mass hc hD ht hb hs]

end Cover
end Erdos52.Walk
end SourceRestrict

/- Erdos52/FiniteReduction.lean -/
section SourceFiniteReduction
/-! The full finite combinatorial reduction before taking limits. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Walk

def shiftRel (n : ℕ) (T : Finset ℚ) (η : ℝ) : RelQ :=
  fun x y => addOverlap T n η (y-x)

def ratioRel (n : ℕ) (Z : Finset ℚ) (θ : ℝ) : RelQ :=
  fun x y => mulOverlap Z n θ (y/x)

variable {n l k : ℕ} {A T Z : Finset ℚ} {ε δ η θ κ ρ : ℝ}

lemma add_blocks {D : Finset ℚ} [Nonempty D]
    (a : Cover (· + ·) (shiftRel n T η)) (hc : Cover.Cancels (· + ·) D) (t : ℝ) :
    Additive ((a.restrict hc).blocks t) (fun x : D => x.val) T n η :=
  ⟨fun _ _ hx _ hy => (a.block_prop hc hx hy).1,fun _ _ hx _ hy => (a.block_prop hc hx hy).2⟩

lemma mul_blocks {D : Finset ℚ} [Nonempty D]
    (a : Cover (· * ·) (ratioRel n Z θ)) (hc : Cover.Cancels (· * ·) D) (t : ℝ) :
    Multiplicative ((a.restrict hc).blocks t) (fun x : D => x.val) Z n θ :=
  ⟨fun _ _ hx _ hy => (a.block_prop hc hx hy).1,fun _ _ hx _ hy => (a.block_prop hc hx hy).2⟩

lemma reject_cost {n d L : ℝ} (hn : 0 < n) (hL : 0 < L) (hd : n / L ≤ d)
    (hκ : 0 ≤ κ) (hκρ : 2*κ*L^2 ≤ ρ)
    (hscale : n ^ (-(δ/2)) ≤ κ) :
    κ*n^2 + n^(2-ε) * n^(δ/2) * n^(ε-δ) ≤ ρ*d^2 := by
  have he : n^(2-ε) * n^(δ/2) * n^(ε-δ) = n^(-(δ/2)) * n^2 := by
    rw [← Real.rpow_add hn,← Real.rpow_add hn,← Real.rpow_two,
      ← Real.rpow_add hn]
    congr 1
    ring
  have hsq : n^2 ≤ L^2*d^2 := by
    rw [← mul_pow, mul_comm L d]
    exact pow_le_pow_left₀ hn.le ((div_le_iff₀ hL).mp hd) 2
  rw [he]
  calc
    _ ≤ κ*n^2 + κ*n^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_right hscale (sq_nonneg n))
    _ = 2*κ*n^2 := by ring
    _ ≤ 2*κ*(L^2*d^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκρ (sq_nonneg d)

/-- No pair of smoothed covers can satisfy the arithmetic inputs
simultaneously with small sum and product sets. No real-valued transition
or assertion of path uniqueness is among the hypotheses. -/
theorem finite_bound
    (hn : 4 ≤ n) (hsize : A.card = n) (hpos : ∀ x ∈ A, 0 < x)
    (hδ : 0 ≤ δ) (hδε : 6*δ ≤ ε)
    (hl : 1 ≤ (l:ℝ)*δ) (hk : 2 ≤ (k:ℝ)*ε)
    (hlarge : (l:ℝ)+1 ≤ (n:ℝ)^δ)
    (hκ : 0 ≤ κ) (hκρ : 2*κ*((l:ℝ)+1)^2 ≤ ρ)
    (hscale : (n:ℝ)^(-(δ/2)) ≤ κ)
    (hloss : (k:ℝ)*(2*ρ + κ) ≤ 1/4)
    (hT : T.Nonempty) (hη : 0 ≤ η) (hθ : 0 ≤ θ)
    (hI : IntersectionAt n Z θ ((k+1:ℝ)*(η+η))
      ((T.card * T.card)^(k+1)) ((n:ℝ)^δ))
    (hII : StarDifferenceAt n Z θ ((n:ℝ)^δ))
    (a : Cover (· + ·) (shiftRel n T η))
    (m : Cover (· * ·) (ratioRel n Z θ))
    (ha : a.Budget A (κ*(n:ℝ)^2) ((n:ℝ)^(δ/2)))
    (hm : m.Budget A (κ*(n:ℝ)^2) ((n:ℝ)^(δ/2))) :
    (n:ℝ)^(2-ε) < max ((sumset A).card:ℝ) ((prodset A).card:ℝ) := by
  by_contra! hsmall
  obtain ⟨hS,hP⟩ := max_le_iff.mp hsmall
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨D,μ,hD,hDsize,hdeg,hdif⟩ :=
    layer_bound (by omega) hδ hθ hl hlarge hsize hpos hII
  have hne : D.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((div_pos hn0 (by positivity : 0 < (l:ℝ)+1)).trans_le hDsize))
  let _ : Nonempty D := hne.to_subtype
  let p : D → ℚ := fun x => x.val
  have hp : ∀ x, 0 < p x := fun x => hpos x.val (hD x.property)
  have ca : Cover.Cancels (· + ·) D := fun _ _ _ _ e => add_left_cancel e
  have cm : Cover.Cancels (· * ·) D := fun x hx _ _ e =>
    mul_left_cancel₀ (hpos x (hD hx)).ne' e
  let t := (n:ℝ)^(ε-δ)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t⁻¹ = (n:ℝ)^(-ε+δ) := by
    unfold t
    rw [← Real.rpow_neg hn0.le, show -(ε-δ) = -ε+δ by ring]
  have hnum := reject_cost (ε := ε) hn0 (by positivity) hDsize hκ hκρ hscale
  have ha' := a.enough ca hD ht.le ha (by exact hS : ((outputs (· + ·) A).card:ℝ) ≤
    (n:ℝ)^(2-ε)) hnum
  have hm' := m.enough cm hD ht.le hm (by exact hP : ((outputs (· * ·) A).card:ℝ) ≤
    (n:ℝ)^(2-ε)) hnum
  have h1 : (n:ℝ)^(-ε+δ) ≤ κ :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (show -ε+δ ≤ -(δ/2) by linarith)).trans hscale
  have h2 : (n:ℝ)^δ * (n:ℝ)^(-ε+δ) ≤ κ := by
    rw [← Real.rpow_add hn0]
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans hscale
  have hρ : 0 ≤ ρ := le_trans (by positivity) hκρ
  have hc : Fintype.card D ≤ n := by
    rw [Fintype.card_coe]; exact (card_le_card hD).trans hsize.le
  refine block_contradiction p hp Subtype.val_injective _ _ (add_blocks a ca t)
    (mul_blocks m cm t) hn hc hT hη hθ hI hdeg hdif ?_ ?_ ha' hm' hδε hk ?_ ?_
  · rw [← ht']
    exact (a.restrict ca).atoms ht
  · rw [← ht']
    exact (m.restrict cm).atoms ht
  · exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity)) hloss
  · exact le_trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by positivity)) hloss

end Erdos52.Walk
end SourceFiniteReduction

/- Erdos52/ProductPush.lean -/
section SourceProductPush
/-! The product of two popular multipliers is popular on a single positive
rational set of exactly the squared size. This turns a cover by stars into
the ordinary fixed-difference estimate for a partition. -/

open Finset
open scoped BigOperators Classical
namespace Erdos52

def FixedAt (n : ℕ) (W : Finset ℚ) (θ B : ℝ) : Prop :=
  ∀ D : Finset ℚ, D.card ≤ n → (∀ x ∈ D, 0 < x) →
    ∀ color : ℚ → ℚ,
      (∀ x ∈ D, ∀ y ∈ D, color x = color y → mulOverlap W n θ (y / x)) →
      ∀ h : ℚ, h ≠ 0 → ((D.filter (fun u => ∃ v ∈ D, u-v = h)).card:ℝ) ≤
        (D.image color).card * B

namespace Push
def mcode (b : ℚ) (z : ℚ × ℕ) := z.1 * b^z.2

lemma mcode_exists (E : Finset (ℚ × ℕ)) (hp : ∀ z ∈ E, 0 < z.1) :
    ∃ b : ℚ, 0 < b ∧ Set.InjOn (mcode b) (↑E) := by
  let R := insert (1:ℚ) ((E ×ˢ E).image fun w => w.1.1 / w.2.1)
  have hr : R.Nonempty := ⟨1,mem_insert_self _ _⟩
  let b := R.max' hr + 1
  have h1 : 1 < b := by
    have h : 1 ≤ R.max' hr := le_max' R _ (mem_insert_self _ _)
    unfold b
    linarith
  have hb : 0 < b := zero_lt_one.trans h1
  have grow (u v : ℚ × ℕ) (hu : u ∈ E) (hv : v ∈ E) (h : u.2 < v.2) :
      mcode b u < mcode b v := by
    have hratio : u.1 / v.1 ∈ R :=
      mem_insert_of_mem (mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩)
    have hlt : u.1 / v.1 < b :=
      (le_max' R _ hratio).trans_lt (by unfold b; linarith)
    calc
      _ < b * v.1 * b^u.2 :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ (hp v hv)).mp hlt) (pow_pos hb _)
      _ = v.1 * b^(u.2+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le h) (hp v hv).le
  refine ⟨b,hb,?_⟩
  intro u hu v hv he
  have h : u.2 = v.2 := le_antisymm
    (le_of_not_gt fun ht => (grow v u hv hu ht).ne he.symm)
    (le_of_not_gt fun ht => (grow u v hu hv ht).ne he)
  unfold mcode at he
  rw [h] at he
  exact Prod.ext (mul_right_cancel₀ (pow_pos hb _).ne' he) h

lemma flatten_mul {α : Type*} (S : Finset α) (f : α → ℚ) (hf : ∀ x ∈ S, 0 < f x) :
    ∃ U : Finset ℚ, U.card = S.card ∧ (∀ x ∈ U, 0 < x) ∧
      ∀ (D : Finset α), D ⊆ S → ∀ (g : α → α) (r : ℚ), 0 < r →
      Set.MapsTo g (↑D) (↑S) → Set.InjOn g (↑D) →
      (∀ x ∈ D, r * f (g x) = f x) →
      D.card ≤ (U ∩ U.image (r * ·)).card := by
  have pos : ∀ z ∈ layers S f, 0 < z.1 := by
    intro z hz
    obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le z.2).trans_lt (mem_layers.mp hz))
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he]
    exact hf x hx
  obtain ⟨b,hb,hinj⟩ := mcode_exists (layers S f) pos
  refine ⟨(layers S f).image (mcode b), (card_image_of_injOn hinj).trans
    (card_layers _ _),?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mul_pos (pos z hz) (pow_pos hb _)
  intro D hD g r hr hg hgi he
  have sub : layers D f ⊆ layers S f := by
    intro p hp
    exact mem_layers.mpr ((mem_layers.mp hp).trans_le
      (card_le_card (filter_subset_filter _ hD)))
  rw [← card_layers D f]
  apply card_le_card_of_injOn (mcode b) _ (hinj.mono sub)
  intro p hp
  refine mem_inter.mpr ⟨mem_image_of_mem _ (sub hp), mem_image.mpr
    ⟨mcode b (p.1/r,p.2),mem_image_of_mem _ ?_,?_⟩⟩
  · apply mem_layers.mpr
    apply (mem_layers.mp hp).trans_le
    apply card_le_card_of_injOn g
    · intro x hx
      obtain ⟨hx,hfx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hg hx,(eq_div_iff hr.ne').mpr
        ((mul_comm _ _).trans ((he x hx).trans hfx))⟩
    · exact hgi.mono (filter_subset _ _)
  · simp only [mcode]
    rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']

theorem square (Z : Finset ℚ) (hZ : ∀ x ∈ Z, 0 < x) :
    ∃ W : Finset ℚ, W.card = Z.card * Z.card ∧ (∀ x ∈ W, 0 < x) ∧
      ∀ n : ℕ, 0 < n → ∀ (θ : ℝ) (r s : ℚ),
      mulOverlap Z n θ r → mulOverlap Z n θ s → mulOverlap W n (θ+θ) (r*s) := by
  let f : ℚ × ℚ → ℚ := fun z => z.1*z.2
  obtain ⟨W,hW,hw,hpush⟩ := flatten_mul (Z ×ˢ Z) f
    (fun _ h => mul_pos (hZ _ (mem_product.mp h).1) (hZ _ (mem_product.mp h).2))
  rw [card_product] at hW
  refine ⟨W,hW,hw,?_⟩
  intro n hn θ r s hr hs
  let A := Z ∩ Z.image (r * ·)
  let B := Z ∩ Z.image (s * ·)
  let g : ℚ × ℚ → ℚ × ℚ := fun p => (p.1/r,p.2/s)
  have ht := hpush (A ×ˢ B)
    (product_subset_product inter_subset_left inter_subset_left)
    g (r*s) (mul_pos hr.1 hs.1) (by
      intro p hp
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      obtain ⟨x,hx',xe⟩ := mem_image.mp (mem_inter.mp hx).2
      obtain ⟨y,hy',ye⟩ := mem_image.mp (mem_inter.mp hy).2
      change (p.1/r,p.2/s) ∈ Z ×ˢ Z
      rw [← xe,← ye,mul_div_cancel_left₀ _ hr.1.ne',mul_div_cancel_left₀ _ hs.1.ne']
      exact mem_product.mpr ⟨hx',hy'⟩) (by
      intro p _ q _ h
      exact Prod.ext ((div_left_inj' hr.1.ne').mp (Prod.mk.inj h).1)
        ((div_left_inj' hs.1.ne').mp (Prod.mk.inj h).2))
    (by intro p _; dsimp [f,g]; have h1 := hr.1; have h2 := hs.1; field_simp)
  rw [card_product] at ht
  refine ⟨mul_pos hr.1 hs.1,?_⟩
  rw [hW,Nat.cast_mul,neg_add,Real.rpow_add (by positivity)]
  calc
    _ = ((n:ℝ)^(-θ)*Z.card) * ((n:ℝ)^(-θ)*Z.card) := by ring
    _ ≤ (A.card:ℝ)*B.card := mul_le_mul hr.2 hs.2 (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast ht

end Push

theorem star_of_fixed {n : ℕ} {θ B : ℝ} {Z W : Finset ℚ} (hB : 0 ≤ B)
    (hprod : ∀ r s, mulOverlap Z n θ r → mulOverlap Z n θ s →
      mulOverlap W n (θ+θ) (r*s))
    (hII : FixedAt n W (θ+θ) B) : StarDifferenceAt n Z θ B := by
  intro D C hD _ hp hc hcover h hne
  let color (x : ℚ) : ℚ := if hx : x ∈ D then Classical.choose (hcover x hx) else 0
  have hcolor : ∀ x ∈ D, color x ∈ C ∧ mulOverlap Z n θ (color x/x) := by
    intro x hx
    simp only [color,dite_eq_left hx]
    exact Classical.choose_spec (hcover x hx)
  have sub : D.image color ⊆ C := by
    intro c hmem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
    exact (hcolor x hx).1
  have hquot : ∀ x ∈ D, ∀ y ∈ D, color x = color y → mulOverlap W n (θ+θ) (y/x) := by
    intro x hx y hy he
    have h1 := (hcolor x hx).2
    have h2 := (hcolor y hy).2
    rw [← he] at h2
    have h3 := hprod _ _ (mulOverlap_inv h2) h1
    have h4 := hc _ (hcolor x hx).1
    have h5 := hp x hx
    have h6 := hp y hy
    rwa [show (color x/y)⁻¹*(color x/x) = y/x by field_simp] at h3
  exact (hII D hD hp color hquot h hne).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) hB)

end Erdos52
end SourceProductPush

/- Erdos52/Inputs.lean -/
section SourceInputs
/-! The three hypotheses of the first full-exponent reduction. Every input
is an ordinary proposition over explicit finite sets. They are not axioms.
The exponent of the auxiliary size is quantified after the overlap losses. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52

def Positive (A : Finset ℚ) := ∀ x ∈ A, 0 < x

def IntersectionEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ η θ : ℝ,
    0 < η → η ≤ δ / 10000 → 0 < θ → θ ≤ δ / 100000 →
    ∀ J : ℕ, 1 ≤ J → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Z : Finset ℚ,
      Z.Nonempty → Positive Z → Z.card ≤ n^J →
      IntersectionAt n Z θ η (n^J) ((n:ℝ)^δ)

def FixedDifferenceEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ θ : ℝ, 0 < θ → θ < δ / 16 →
    ∀ J : ℕ, 1 ≤ J → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ W : Finset ℚ,
      W.Nonempty → Positive W → W.card ≤ n^J →
      FixedAt n W θ ((n:ℝ)^δ)

/-- The conclusion of the smoothing lemma on both groups. Missing pairs
are counted in the original square. The code count is per output since
codes may be reused on any number of different sums or products. -/
def SmoothCovers : Prop :=
  ∀ η θ ζ κ : ℝ, 0 < η → 0 < θ → 0 < ζ → 0 < κ →
    ∃ J n₀ : ℕ, ∀ n ≥ n₀, ∀ A : Finset ℚ, A.card = n → Positive A →
    ∃ T Z : Finset ℚ, T.Nonempty ∧ Z.Nonempty ∧ Positive Z ∧
      T.card ≤ n^J ∧ Z.card ≤ n^J ∧
    ∃ (a : Walk.Cover (· + ·) (Walk.shiftRel n T η))
      (m : Walk.Cover (· * ·) (Walk.ratioRel n Z θ)),
      a.Budget A (κ*(n:ℝ)^2) ((n:ℝ)^ζ) ∧ m.Budget A (κ*(n:ℝ)^2) ((n:ℝ)^ζ)

def IntegerSumProduct : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧
    ∀ A : Finset ℤ, A.Nonempty →
      c * (A.card:ℝ) ^ (2-ε) ≤ max ((sumset A).card:ℝ) ((prodset A).card:ℝ)

namespace Parameters

lemma eventually_large {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n ≥ N, b ≤ (n:ℝ)^t := by
  obtain ⟨N,hN⟩ := exists_nat_ge (b ^ t⁻¹)
  refine ⟨N,fun n hn => ?_⟩
  calc
    _ = (b ^ t⁻¹)^t := (Real.rpow_inv_rpow hb ht.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (hN.trans (by exact_mod_cast hn)) ht.le

lemma choose_losses (k l : ℕ) :
    ∃ κ ρ : ℝ, 0 < κ ∧ 2*κ*((l:ℝ)+1)^2 ≤ ρ ∧ (k:ℝ)*(2*ρ+κ) ≤ 1/4 := by
  let L := (l:ℝ)+1
  let ρ := 1/(16*((k:ℝ)+1))
  let κ := ρ / (2*L^2)
  have hL : 1 ≤ L := by unfold L; simp
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hq : 0 < 2*L^2 := by positivity
  have hκ : 0 < κ := div_pos hρ hq
  have he : κ * (2*L^2) = ρ := div_mul_cancel₀ ρ hq.ne'
  have he' : ρ * (16*((k:ℝ)+1)) = 1 := div_mul_cancel₀ 1 (by positivity)
  refine ⟨κ,ρ,hκ,?_,?_⟩
  · change 2*κ*L^2 ≤ ρ
    linarith
  · have hsmall : κ ≤ ρ := by
      have : 1 ≤ 2*L^2 := by nlinarith
      exact (le_mul_of_one_le_right hκ.le this).trans he.le
    have hsum := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    linarith

lemma choose_overlaps (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ η θ : ℝ, 0 < η ∧ 0 < θ ∧ ((k:ℝ)+1)*(η+η) ≤ δ/10000 ∧
      θ ≤ δ/100000 ∧ θ+θ < δ/16 := by
  refine ⟨δ/(40000*((k:ℝ)+1)),δ/200000,by positivity,by positivity,?_,by linarith,by linarith⟩
  have he : δ / (40000*((k:ℝ)+1)) * (40000*((k:ℝ)+1)) = δ :=
    div_mul_cancel₀ _ (by positivity)
  linarith

lemma square_bound {a n J : ℕ} (h : a ≤ n^J) : a * a ≤ n^(J*2) := by
  rw [pow_mul,pow_two]
  exact Nat.mul_le_mul h h

theorem auxiliary {J n k : ℕ} {Z T : Finset ℚ} {θ η B : ℝ}
    (hn : 0 < n) (hZ : Z.Nonempty) (hp : Positive Z)
    (hTsize : T.card ≤ n^J) (hZsize : Z.card ≤ n^J)
    (hI : ∀ V : Finset ℚ, V.Nonempty → Positive V → V.card ≤ n^(J*2*(k+1)+J+1) →
      IntersectionAt n V θ ((k+1:ℝ)*(η+η)) (n^(J*2*(k+1)+J+1)) B)
    (hII : ∀ W : Finset ℚ, W.Nonempty → Positive W → W.card ≤ n^(J*2+1) →
      FixedAt n W (θ+θ) B)
    (hB : 0 ≤ B) :
    IntersectionAt n Z θ ((k+1:ℝ)*(η+η)) ((T.card*T.card)^(k+1)) B ∧
      StarDifferenceAt n Z θ B := by
  constructor
  · have hz := hZsize.trans (Nat.pow_le_pow_right hn (show J ≤ J*2*(k+1)+J+1 by omega))
    have hsize : (T.card*T.card)^(k+1) ≤ n^(J*2*(k+1)+J+1) := by
      apply le_trans _ (Nat.pow_le_pow_right hn (show J*2*(k+1) ≤ J*2*(k+1)+J+1 by omega))
      rw [pow_mul]
      exact Nat.pow_le_pow_left (square_bound hTsize) _
    intro U V hu hv hu' hv'
    exact hI Z hZ hp hz U V hu hv (hu'.trans hsize) (hv'.trans hsize)
  · obtain ⟨W,hcard,hw,hprod⟩ := Push.square Z hp
    have hw0 : W.Nonempty := by
      rw [← card_pos,hcard]
      exact Nat.mul_pos (card_pos.mpr hZ) (card_pos.mpr hZ)
    have hwsize : W.card ≤ n^(J*2+1) := by
      rw [hcard]
      exact (square_bound hZsize).trans (Nat.pow_le_pow_right hn (by omega))
    exact star_of_fixed hB (hprod n hn θ) (hII W hw0 hw hwsize)

end Parameters
end Erdos52
end SourceInputs

/- Erdos52/DenseCell.lean -/
section SourceDenseCell
/-! Finite counting for additive moves. The same label may be used at
many starting points and different labels may have identical moves. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Refine
noncomputable section

variable {X Y : Type} {A S : Finset X} {p t : ℝ}

lemma dense_cell [DecidableEq Y] (f : X → Y) (hS : S.Nonempty)
    (ha : A ⊆ S) (hd : p*S.card ≤ (A.card:ℝ)) :
    ∃ y ∈ S.image f,
      p * (S.filter fun x => f x = y).card ≤ ((A.filter fun x => f x = y).card:ℝ) := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (hS.image f) h
  have h1 := card_eq_sum_card_fiberwise (f := f) (s := A) (t := S.image f)
    (fun _ hx => mem_image_of_mem _ (ha hx))
  have h2 := card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)
    (fun _ hx => mem_image_of_mem _ hx)
  rw [← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← h1, ← h2] at hh
  exact hd.not_gt hh

lemma shared_choice [DecidableEq X] {R : Finset Y} (P : X → Y → Prop)
    (ha : A.Nonempty) (hh : ∀ x ∈ A, ∃ i ∈ R, P x i)
    (h : (R.card:ℝ)*p ≤ A.card) :
    ∃ i ∈ R, p ≤ ((A.filter fun x => P x i).card:ℝ) := by
  let F := fun i => A.filter fun x => P x i
  have hu : A ⊆ R.biUnion F := by
    intro x hx
    obtain ⟨i,hi,hp⟩ := hh x hx
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hp⟩⟩
  have hs : (A.card:ℝ) ≤ ∑ i ∈ R, ((F i).card:ℝ) := by
    exact_mod_cast (card_le_card hu).trans card_biUnion_le
  obtain ⟨x,hx⟩ := ha
  obtain ⟨i,hi,_⟩ := hh x hx
  by_contra! he
  have hl := sum_lt_sum_of_nonempty (show R.Nonempty from ⟨i,hi⟩) he
  rw [sum_const,nsmul_eq_mul] at hl
  exact (h.trans hs).not_gt hl

variable {G ι : Type} [AddCommGroup G] [DecidableEq G] (Δ : ι → G)

def moves (E : Finset ι) (S : Finset G) (x : G) :=
  E.filter fun i => x + Δ i ∈ S

theorem edge_sum (A S : Finset G) (E : Finset ι) :
    (∑ x ∈ A, ((moves Δ E S x).card:ℝ)) =
    ∑ y ∈ S, ((E.filter fun i => y-Δ i ∈ A).card:ℝ) := by
  rw [← Nat.cast_sum,← Nat.cast_sum,← card_sigma,← card_sigma]
  congr 1
  refine card_bij' (fun p _ => ⟨p.1 + Δ p.2,p.2⟩) (fun p _ => ⟨p.1 - Δ p.2,p.2⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨x,i⟩ hi
    simp only [mem_sigma,moves,mem_filter,add_sub_cancel_right] at hi ⊢
    exact ⟨hi.2.2,hi.2.1,hi.1⟩
  · rintro ⟨y,i⟩ hi
    simp only [mem_sigma,moves,mem_filter,sub_add_cancel] at hi ⊢
    exact ⟨hi.2.2,hi.2.1,hi.1⟩
  · rintro ⟨x,i⟩ _
    simp
  · rintro ⟨y,i⟩ _
    simp

lemma volume {A S : Finset G} (E : Finset ι) (K : AddSubgroup G)
    {L T : ℝ} (b : G ⧸ K)
    (ha : ∀ x ∈ A, QuotientAddGroup.mk (s := K) x = b)
    (hdegree : ∀ x ∈ A, L ≤ ((moves Δ E S x).card:ℝ))
    (hthin : ∀ c : G ⧸ K, ((E.filter fun i => QuotientAddGroup.mk (Δ i) = c).card:ℝ) ≤ T) :
    (A.card:ℝ)*L ≤ S.card*T := by
  calc
    _ ≤ ∑ x ∈ A, ((moves Δ E S x).card:ℝ) := by
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := A) hdegree
    _ = _ := edge_sum Δ A S E
    _ ≤ _ := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro y _
      apply le_trans _ (hthin (QuotientAddGroup.mk y - b))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      obtain ⟨hi,ha'⟩ := mem_filter.mp hi
      have he := ha _ ha'
      rw [QuotientAddGroup.mk_sub] at he
      exact mem_filter.mpr ⟨hi,by rw [← he,sub_sub_cancel]⟩

end
end Erdos52.Refine
end SourceDenseCell

/- Erdos52/Refinement.lean -/
section SourceRefinement
/-! Iterated restrictions at dense starting points. Fix a common reading,
then one of its cosets of at least the average density. Only the high side
is used inside the coset. The sizes of successive ambient sets contract
by a fixed factor. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Refine
noncomputable section

variable {G ι : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]

structure Test (G ι : Type) [AddCommGroup G] where
  ker : AddSubgroup G
  low : Finset ι

variable (Δ : ι → G) (R : Finset (Test G ι)) (L : ℝ)

def Thin (T : ℝ) : Prop :=
  ∀ r ∈ R, ∀ c : G ⧸ r.ker, ((r.low.filter fun i =>
    QuotientAddGroup.mk (Δ i) = c).card:ℝ) ≤ T

def Ready : ℕ → Finset ι → Prop
  | 0, _ => True
  | k+1, F => ∃ r ∈ R, L ≤ ((F ∩ r.low).card:ℝ) ∧
      ∃ F' ⊆ F, (∀ i ∈ F', Δ i ∈ r.ker) ∧ Ready k F'

def Rich (k : ℕ) (S : Finset G) (x : G) :=
  ∃ F : Finset ι, Ready Δ R L k F ∧ ∀ i ∈ F, x + Δ i ∈ S

def cell (S : Finset G) (r : Test G ι) (x : G) :=
  S.filter fun y => QuotientAddGroup.mk (s := r.ker) y = QuotientAddGroup.mk x

def Next (k : ℕ) (S : Finset G) (x : G) (r : Test G ι) :=
  L ≤ ((moves Δ r.low S x).card:ℝ) ∧ Rich Δ R L k (cell S r x) x

lemma next_test {k : ℕ} {S : Finset G} {x : G} (h : Rich Δ R L (k+1) S x) :
    ∃ r ∈ R, Next Δ R L k S x r := by
  obtain ⟨F,hF,hx⟩ := h
  rw [Ready] at hF
  obtain ⟨r,hr,hl,F',hs,hk,hh⟩ := hF
  refine ⟨r,hr,hl.trans (Nat.cast_le.mpr (card_le_card ?_)),F',hh,?_⟩
  · intro i hi
    obtain ⟨hi,hlo⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨hlo,hx i hi⟩
  · intro i hi
    apply mem_filter.mpr
    refine ⟨hx i (hs hi),?_⟩
    rw [QuotientAddGroup.mk_add,(QuotientAddGroup.eq_zero_iff _).mpr (hk i hi),add_zero]

variable {Δ R L} {p Q T M : ℝ}

/-- A depth-k witness at many starts requires volume at least Q^k. -/
theorem depth_bound (thin : Thin Δ R T) (hp : 0 < p) (hm : 1 ≤ M)
    (ht : 0 < T) (hL : 0 ≤ L) (hR : (R.card:ℝ) ≤ M) (hq : 0 ≤ Q) (hgap : Q*T ≤ p*L)
    (k : ℕ) {S A : Finset G} (hs : S.Nonempty) (ha : A ⊆ S)
    (hd : p*M^k*S.card ≤ (A.card:ℝ)) (hr : ∀ x ∈ A, Rich Δ R L k S x) :
    Q^k ≤ (S.card:ℝ) := by
  induction k generalizing A S with
  | zero =>
    rw [pow_zero]
    exact_mod_cast (show 1 ≤ S.card from card_pos.mpr hs)
  | succ k ih =>
    have hm0 : 0 < M := by linarith
    have hs0 : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
    have ha0 : A.Nonempty := card_pos.mp (Nat.cast_pos.mp
      ((show 0 < p*M^(k+1)*S.card by positivity).trans_le hd))
    have hbudget : (R.card:ℝ)*(p*M^k*S.card) ≤ A.card := by
      apply le_trans _ hd
      apply (mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ p*M^k*S.card)).trans
      exact le_of_eq (by ring)
    obtain ⟨r,hmem,hb⟩ := shared_choice (Next Δ R L k S) ha0
      (fun x hx => next_test Δ R L (hr x hx)) hbudget
    let B := A.filter fun x => Next Δ R L k S x r
    let f := fun x : G => QuotientAddGroup.mk (s := r.ker) x
    obtain ⟨y,hy,hB⟩ := dense_cell (A := B) f hs ((filter_subset _ _).trans ha) hb
    let U := S.filter fun x => f x = y
    let D := B.filter fun x => f x = y
    have hu : U.Nonempty := by
      obtain ⟨x,hx,he⟩ := mem_image.mp hy
      exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    have hsub : D ⊆ U := filter_subset_filter _ ((filter_subset _ _).trans ha)
    have hnext (x : G) (hx : x ∈ D) : Next Δ R L k S x r :=
      (mem_filter.mp (mem_filter.mp hx).1).2
    have hdense : p*M^k*U.card ≤ (D.card:ℝ) := hB
    have hu' := ih hu hsub hdense (by
      intro x hx
      have he : cell S r x = U := by
        change S.filter (fun z => f z = f x) = U
        rw [show f x = y from (mem_filter.mp hx).2]
      rw [← he]
      exact (hnext x hx).2)
    have hvol := volume Δ (A := D) (S := S) r.low r.ker y
      (fun _ hx => (mem_filter.mp hx).2) (fun x hx => (hnext x hx).1) (thin r hmem)
    have hcount : p*U.card ≤ (D.card:ℝ) :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le (one_le_pow₀ hm))
        (Nat.cast_nonneg _)).trans hdense
    have hcontract : (U.card:ℝ)*Q ≤ S.card := by
      apply le_of_mul_le_mul_right _ ht
      calc
        _ = (U.card:ℝ)*(Q*T) := by ring
        _ ≤ (U.card:ℝ)*(p*L) := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)
        _ = p*U.card*L := by ring
        _ ≤ (D.card:ℝ)*L := mul_le_mul_of_nonneg_right hcount hL
        _ ≤ _ := hvol
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hu' hq).trans hcontract

end
end Erdos52.Refine
end SourceRefinement

/- Erdos52/PopularStarts.lean -/
section SourcePopularStarts
/-! A finite-dimensional obstruction to simultaneous popular moves. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Refine
noncomputable section

variable {G ι : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {Δ : ι → G} {R : Finset (Test G ι)} {E : Finset ι} {S : Finset G}
  {A B H L p M Q T q : ℝ} {k : ℕ}

def Popular (Δ : ι → G) (E : Finset ι) (S : Finset G) (q : ℝ) :=
  ∀ i ∈ E, q*S.card ≤ ((S.filter fun x => x + Δ i ∈ S).card:ℝ)

omit [DecidableEq ι] in
lemma total_moves (h : Popular Δ E S q) :
    (E.card:ℝ)*(q*S.card) ≤ ∑ x ∈ S, ((moves Δ E S x).card:ℝ) := by
  have h1 := sum_le_sum (s := E) h
  rw [sum_const,nsmul_eq_mul] at h1
  apply h1.trans
  apply le_of_eq
  rw [← Nat.cast_sum,← Nat.cast_sum]
  simp only [moves,card_filter]
  rw [sum_comm]

def starts (Δ : ι → G) (E : Finset ι) (S : Finset G) (H : ℝ) :=
  S.filter fun x => H ≤ ((moves Δ E S x).card:ℝ)

omit [DecidableEq ι] in
lemma many_starts (he : E.Nonempty) (h : Popular Δ E S q)
    (hh : 0 ≤ H) (hgap : H + p*E.card ≤ q*E.card) :
    p*S.card ≤ ((starts Δ E S H).card:ℝ) := by
  have ht : ∑ x ∈ S, ((moves Δ E S x).card:ℝ) ≤
      ∑ x ∈ S, (H + if H ≤ ((moves Δ E S x).card:ℝ) then (E.card:ℝ) else 0) := by
    refine sum_le_sum fun x _ => ?_
    split
    · exact le_add_of_nonneg_of_le hh (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    · next hn => linarith
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
  change _ ≤ (S.card:ℝ)*H + (starts Δ E S H).card*(E.card:ℝ) at ht
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (card_pos.mpr he) : (0:ℝ) < E.card)
  linarith [total_moves h,mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg S.card : (0:ℝ) ≤ _)]

/-- Any sufficiently large subset of the block admits both a large low
side and a large high side for a single reading. -/
def Cuts (Δ : ι → G) (R : Finset (Test G ι)) (L A B : ℝ) (F : Finset ι) : Prop :=
  ∀ F' ⊆ F, A ≤ (F'.card:ℝ) → ∃ r ∈ R,
    L ≤ ((F' ∩ r.low).card:ℝ) ∧
    (F'.card:ℝ) ≤ B*((F'.filter fun i => Δ i ∈ r.ker).card:ℝ)

omit [DecidableEq G] in
lemma ready_of_cuts (hB : 1 ≤ B) (hA : 0 ≤ A) (h : Cuts Δ R L A B E)
    {F : Finset ι} (hs : F ⊆ E) (hsize : B^k*A ≤ (F.card:ℝ)) :
    Ready Δ R L k F := by
  induction k generalizing F with
  | zero => trivial
  | succ k ih =>
    have ha : A ≤ (F.card:ℝ) :=
      (le_mul_of_one_le_left hA (one_le_pow₀ hB)).trans hsize
    obtain ⟨r,hr,hl,hh⟩ := h F hs ha
    rw [Ready]
    refine ⟨r,hr,hl,F.filter (fun i => Δ i ∈ r.ker),filter_subset _ _,
      fun _ hi => (mem_filter.mp hi).2,ih ((filter_subset _ _).trans hs) ?_⟩
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hB)
    rw [← mul_assoc,← pow_succ']
    exact hsize.trans hh

theorem lower_volume (hs : S.Nonempty) (he : E.Nonempty) (h : Popular Δ E S q)
    (hp : 0 < p) (hm : 1 ≤ M) (ht : 0 < T) (hl : 0 ≤ L) (hq : 0 ≤ Q)
    (hh : 0 ≤ H) (hgap : H + p*M^k*E.card ≤ q*E.card)
    (hcount : (R.card:ℝ) ≤ M) (hthin : Thin Δ R T) (hscale : Q*T ≤ p*L)
    (hc : ∀ F ⊆ E, H ≤ (F.card:ℝ) → ∃ F' ⊆ F, Ready Δ R L k F') :
    Q^k ≤ (S.card:ℝ) := by
  have hstart := many_starts he h hh hgap
  refine depth_bound hthin hp hm ht hl hcount hq hscale k hs (A := starts Δ E S H)
    (filter_subset _ _) hstart ?_
  intro x hx
  obtain ⟨F,hF,hr⟩ := hc (moves Δ E S x) (filter_subset _ _) (mem_filter.mp hx).2
  exact ⟨F,hr,fun i hi => (mem_filter.mp (hF hi)).2⟩

end
end Erdos52.Refine
end SourcePopularStarts

/- Erdos52/ResidueObstruction.lean -/
section SourceResidueObstruction
/-! The last counting argument in Estimate I. All numbers are finite.
Write Q = n^a. A family of at most M readings with M^k ≤ Q would
force |T| |U| ≥ Q^k. Here the low side can be any union of record
classes, provided its residue fibers together have size at most Q^6. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Refine
noncomputable section

abbrev Plane := ℚ × ℚ

variable {T U E : Finset ℚ} {n : ℕ} {η Q M : ℝ}

lemma shift_count (h : ℚ) (ht : addOverlap T n η h) :
    (n:ℝ)^(-η)*T.card ≤ ((T.filter fun x => x+h ∈ T).card:ℝ) := by
  apply ht.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun x => x-h)
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx'
    simpa using (show v ∈ T.filter (fun x => x+h ∈ T) from mem_filter.mpr ⟨hv,hx⟩)
  · exact fun _ _ _ _ h => sub_left_inj.mp h

lemma joint_moves {Δ : ℚ → Plane}
    (h : ∀ i ∈ E, addOverlap T n η (Δ i).1 ∧ addOverlap U n η (Δ i).2) :
    Popular Δ E (T ×ˢ U) (((n:ℝ)^(-η))^2) := by
  intro i hi
  let A := T.filter fun x => x + (Δ i).1 ∈ T
  let B := U.filter fun x => x + (Δ i).2 ∈ U
  have hsub : A ×ˢ B ⊆ (T ×ˢ U).filter (fun x => x + Δ i ∈ T ×ˢ U) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_product.mpr ⟨hx',hy'⟩⟩
  rw [card_product,Nat.cast_mul,pow_two,mul_mul_mul_comm]
  apply (mul_le_mul (shift_count _ (h i hi).1) (shift_count _ (h i hi).2)
    (by positivity) (by positivity)).trans
  simpa only [card_product,Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)

lemma exposure {q w : ℝ} (hQ : 4 ≤ Q) (hq : 2 ≤ q*Q) (hw : Q^50 ≤ w)
    {s : ℝ} (hs : s ≤ Q) : Q^49 + (Q^2)⁻¹*s*w ≤ q*w := by
  have hp : 0 < Q := by linarith
  have hw' : 0 ≤ w := le_trans (by positivity : 0 ≤ Q^50) hw
  have h1 : Q^49*Q ≤ w := by rwa [← pow_succ]
  have h2 : ((Q^2)⁻¹*s*w)*Q ≤ w := by
    calc
      _ ≤ ((Q^2)⁻¹*Q*w)*Q := by gcongr
      _ = _ := by field_simp
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_right hq hw']

/-- The separation property needed of a block is hereditary down to
a size A. The selected subset and the block may depend on F. -/
def Blocks (Δ : ℚ → Plane) (E : Finset ℚ) (R : Finset (Test Plane ℚ))
    (Q : ℝ) (k : ℕ) : Prop :=
  ∀ F ⊆ E, Q^49 ≤ (F.card:ℝ) →
    ∃ (W : Finset ℚ) (A B : ℝ), W ⊆ F ∧ 0 ≤ A ∧ 1 ≤ B ∧
      B^k*A ≤ (W.card:ℝ) ∧ Cuts Δ R (Q^46) A B W

theorem residue_volume {Δ : ℚ → Plane} {k : ℕ} {R : Finset (Test Plane ℚ)}
    (ht : T.Nonempty) (hu : U.Nonempty) (hQ : 4 ≤ Q) (he : Q^50 ≤ (E.card:ℝ))
    (hq : 2 ≤ ((n:ℝ)^(-η))^2*Q)
    (h : ∀ i ∈ E, addOverlap T n η (Δ i).1 ∧ addOverlap U n η (Δ i).2)
    (hm : 1 ≤ M) (hc : (R.card:ℝ) ≤ M) (hs : M^k ≤ Q)
    (hthin : Thin Δ R (Q^6)) (hb : Blocks Δ E R Q k) :
    Q^k ≤ (T.card:ℝ)*U.card := by
  have hp : 0 < Q := by linarith
  have he' := card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < Q^50).trans_le he))
  have hgap : Q*Q^6 ≤ (Q^2)⁻¹*Q^46 := by
    rw [← pow_succ',← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  rw [← Nat.cast_mul,← card_product]
  refine lower_volume (ht.product hu) he' (joint_moves h)
    (by positivity : 0 < (Q^2)⁻¹) hm (by positivity) (by positivity) hp.le
    (by positivity) (exposure hQ hq he hs) hc hthin hgap ?_
  intro F hf hsize
  obtain ⟨W,A,B,hw,ha,hb',hsize',hcuts⟩ := hb F hf hsize
  exact ⟨W,hw,ready_of_cuts hb' ha hcuts Subset.rfl hsize'⟩

/-- If q = n^(-2η), a > 2η and d*a > 2J, the two assumptions on
Q below hold for large n and extraction of such readings is impossible. -/
theorem obstruction {Δ : ℚ → Plane} {k J : ℕ} {R : Finset (Test Plane ℚ)} {a : ℝ}
    (ht : T.Nonempty) (hu : U.Nonempty) (hts : T.card ≤ n^J) (hus : U.card ≤ n^J)
    (hn : 1 < (n:ℝ)) (hk : 2*J < a*(k:ℝ)) (hQ : 4 ≤ (n:ℝ)^a)
    (hq : 2 ≤ (n:ℝ)^(a-2*η)) (he : ((n:ℝ)^a)^50 ≤ (E.card:ℝ))
    (h : ∀ i ∈ E, addOverlap T n η (Δ i).1 ∧ addOverlap U n η (Δ i).2)
    (hm : 1 ≤ M) (hc : (R.card:ℝ) ≤ M) (hs : M^k ≤ (n:ℝ)^a)
    (hthin : Thin Δ R (((n:ℝ)^a)^6)) :
    ¬ Blocks Δ E R ((n:ℝ)^a) k := by
  intro hb
  have hn0 : (0:ℝ) < n := by linarith
  have hq' : 2 ≤ ((n:ℝ)^(-η))^2*(n:ℝ)^a := by
    rw [pow_two,← Real.rpow_add hn0,← Real.rpow_add hn0,
      show -η + -η + a = a-2*η by ring]
    exact hq
  have hlo := residue_volume ht hu hQ he hq' h hm hc hs hthin hb
  have hhi : (T.card:ℝ)*U.card ≤ (n:ℝ)^(2*(J:ℝ)) := by
    rw [two_mul,Real.rpow_add hn0,Real.rpow_natCast]
    exact_mod_cast Nat.mul_le_mul hts hus
  rw [← Real.rpow_mul_natCast hn0.le] at hlo
  exact (Real.rpow_lt_rpow_of_exponent_lt hn hk).not_ge (hlo.trans hhi)

end
end Erdos52.Refine
end SourceResidueObstruction

/- Erdos52/SignedPaths.lean -/
section SourceSignedPaths
/-! Dyadic signed sums of popular moves. Joining two paths at the same
terminal point suffices. Counting starts as well saves one factor of
the size of the auxiliary set in the upper bound. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Refine
noncomputable section

variable {ι : Type} {S E : Finset ℚ}

def mass (S : Finset ℚ) (W : Finset ι) (y : ι → ℚ) :=
  ∑ x ∈ S, ((moves y W S x).card:ℝ)

lemma square (S : Finset ℚ) (W : Finset ι) (y : ι → ℚ) :
    (mass S W y)^2 ≤ S.card*mass S (W ×ˢ W) (fun z => y z.1 - y z.2) := by
  let A := fun x => W.filter fun i => x - y i ∈ S
  let d := fun p : ι × ι => y p.1 - y p.2
  have hsum : mass S W y = ∑ x ∈ S, ((A x).card:ℝ) := edge_sum y S S W
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun x => ((A x).card:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  rw [hsum]
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hinj : (S.sigma (fun x => A x ×ˢ A x)).card ≤
      (S.sigma (moves d (W ×ˢ W) S)).card := by
    let f : (Σ _ : ℚ, ι × ι) → (Σ _ : ℚ, ι × ι) :=
      fun p => ⟨p.1-y p.2.1,p.2⟩
    apply card_le_card_of_injOn f
    · rintro ⟨x,i,j⟩ hp
      simp only [mem_coe,mem_sigma,A,mem_product,mem_filter] at hp
      obtain ⟨_,⟨hi,hi'⟩,hj,hj'⟩ := hp
      simp only [mem_coe,mem_sigma,moves,mem_filter,mem_product,f,d]
      exact ⟨hi',⟨hi,hj⟩,by rwa [show x-y i + (y i-y j) = x-y j by ring]⟩
    · rintro ⟨x,u⟩ _ ⟨z,v⟩ _ he
      have ht : u = v := congrArg (fun p : Σ _ : ℚ, ι × ι => p.2) he
      subst v
      have hh : x-y u.1 = z-y u.1 := congrArg Sigma.fst he
      rw [sub_left_inj.mp hh]
  simp only [card_sigma,card_product,← pow_two] at hinj
  unfold mass
  exact_mod_cast hinj

def Word : ℕ → Type
  | 0 => ℚ
  | m+1 => Word m × Word m

def tuples (E : Finset ℚ) : (m : ℕ) → Finset (Word m)
  | 0 => E
  | m+1 => tuples E m ×ˢ tuples E m

def signed (y : ℚ → ℚ) : (m : ℕ) → Word m → ℚ
  | 0, i => y i
  | m+1, p => signed y m p.1 - signed y m p.2

lemma tuples_card (E : Finset ℚ) (m : ℕ) : (tuples E m).card = E.card ^ (2^m) := by
  induction m with
  | zero => rw [pow_zero,pow_one]; rfl
  | succ m ih =>
    change (tuples E m ×ˢ tuples E m).card = _
    rw [card_product,ih,pow_succ,pow_mul,pow_two]

theorem signed_mass {y : ℚ → ℚ} {q : ℝ}
    (hs : S.Nonempty) (hq : 0 ≤ q) (h : Popular y E S q) (m : ℕ) :
    (S.card:ℝ)*(E.card*q)^(2^m) ≤ mass S (tuples E m) (signed y m) := by
  have hs0 : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  induction m with
  | zero =>
    rw [pow_zero,pow_one]
    calc
      _ = (E.card:ℝ)*(q*S.card) := by ring
      _ ≤ _ := total_moves h
  | succ m ih =>
    have h1 := pow_le_pow_left₀ (by positivity) ih 2
    have h2 := square S (tuples E m) (signed y m)
    apply le_of_mul_le_mul_left _ hs0
    rw [pow_succ,pow_mul]
    change _ ≤ (S.card:ℝ)*mass S (tuples E m ×ˢ tuples E m)
      (fun p => signed y m p.1 - signed y m p.2)
    apply le_trans _ (h1.trans h2)
    exact le_of_eq (by ring)

def sums (E : Finset ℚ) (y : ℚ → ℚ) (m : ℕ) (b : ℚ) :=
  (tuples E m).filter fun u => signed y m u = b

lemma bound_mass {B : ℝ} {y : ℚ → ℚ} {m : ℕ}
    (h : ∀ b : ℚ, ((sums E y m b).card:ℝ) ≤ B) :
    mass S (tuples E m) (signed y m) ≤ (S.card:ℝ)*(S.card*B) := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  let F := fun z => sums E y m (z-x)
  have hsub : moves (signed y m) (tuples E m) S x ⊆ S.biUnion F := by
    intro u hu
    obtain ⟨hu,hz⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨_,hz,mem_filter.mpr ⟨hu,(add_sub_cancel_left x _).symm⟩⟩
  calc
    _ ≤ ∑ z ∈ S, ((F z).card:ℝ) := by exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ _ := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum (fun z _ => h (z-x))

theorem signed_constraint {q B : ℝ} {y : ℚ → ℚ} {m : ℕ}
    (hs : S.Nonempty) (hq : 0 ≤ q) (h : Popular y E S q)
    (hu : ∀ b : ℚ, ((sums E y m b).card:ℝ) ≤ B) :
    (E.card*q)^(2^m) ≤ (S.card:ℝ)*B :=
  le_of_mul_le_mul_left ((signed_mass hs hq h m).trans (bound_mass hu))
    (Nat.cast_pos.mpr (card_pos.mpr hs))

end
end Erdos52.Refine
end SourceSignedPaths

/- Erdos52/LowFibers.lean -/
section SourceLowFibers
/-! From an upper bound on repeated signed sums in low residue classes
to the fiber cap for a whole reading. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Refine
noncomputable section

variable {S T U E : Finset ℚ} {m n J : ℕ} {a η θ : ℝ}

def Sparse (E : Finset ℚ) (y : ℚ → ℚ) (n m : ℕ) (a θ : ℝ) : Prop :=
  ∀ b : ℚ, ((sums E y (m+1) b).card:ℝ) ≤
    (E.card:ℝ)^(2^m) * (n:ℝ)^(2*(2:ℝ)^(m+1)*θ+a/2)

lemma sparse_ineq {x N b : ℝ} (hx : 0 < x) (hN : 1 ≤ N)
    (hgap : J+b+2^(m+1)*η ≤ 2^m*a)
    (h : (x*N^(-η))^(2^(m+1)) ≤ N^J*(x^(2^m)*N^b)) : x ≤ N^a := by
  have hn : 0 < N := by linarith
  let d : ℕ := 2^m
  have h' : x^d*(N^(-η))^(2^(m+1)) ≤ N^J*N^b := by
    apply le_of_mul_le_mul_left _ (pow_pos hx d)
    rw [mul_pow] at h
    unfold d
    apply le_trans _ (h.trans (le_of_eq (by ring)))
    rw [← mul_assoc,← pow_add,show 2^m+2^m = 2^(m+1) by rw [pow_succ];omega]
  have hright : N^J*N^b ≤ (N^a)^d*(N^(-η))^(2^(m+1)) := by
    rw [← Real.rpow_natCast N J,← Real.rpow_add hn,← Real.rpow_mul_natCast hn.le,
      ← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le hN
    unfold d
    push_cast
    linarith
  exact le_of_pow_le_pow_left₀ (show d ≠ 0 from (pow_pos (by decide) m).ne') (by positivity)
    (le_of_mul_le_mul_right (h'.trans hright) (by positivity))

lemma low_bound (hn : 1 ≤ (n:ℝ)) (hs : S.Nonempty) (hz : S.card ≤ n^J)
    (hgap : (J:ℝ)+(2*2^(m+1)*θ+a/2)+2^(m+1)*η ≤ 2^m*a)
    {y : ℚ → ℚ} (h : ∀ i ∈ E, addOverlap S n η (y i))
    (hu : Sparse E y n m a θ) : (E.card:ℝ) ≤ (n:ℝ)^a := by
  have hn0 : (0:ℝ) < n := by linarith
  have hpop : Popular y E S ((n:ℝ)^(-η)) := fun i hi => shift_count _ (h i hi)
  have hsum := signed_constraint hs (by positivity) hpop hu
  rcases (Nat.cast_nonneg E.card : (0:ℝ) ≤ _).eq_or_lt with he|he
  · rw [← he]; positivity
  apply sparse_ineq he hn hgap
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (by positivity))

def SparseRead (Δ : ℚ → Plane) (r : Test Plane ℚ) (n m : ℕ) (a θ : ℝ) : Prop :=
  ∃ W : Finset (Finset ℚ), (W.card:ℝ) ≤ ((n:ℝ)^a)^5 ∧ r.low ⊆ W.biUnion id ∧
    ∀ D ∈ W, D ⊆ r.low ∧ ∀ z : Plane ⧸ r.ker,
      let F := D.filter fun i => QuotientAddGroup.mk (Δ i) = z
      Sparse F (fun i => (Δ i).1) n m a θ ∨ Sparse F (fun i => (Δ i).2) n m a θ

theorem thin_of_sparse {Δ : ℚ → Plane} {R : Finset (Test Plane ℚ)}
    (hn : 1 ≤ (n:ℝ)) (ht : T.Nonempty) (hu : U.Nonempty)
    (hts : T.card ≤ n^J) (hus : U.card ≤ n^J)
    (hgap : (J:ℝ)+(2*2^(m+1)*θ+a/2)+2^(m+1)*η ≤ 2^m*a)
    (h : ∀ r ∈ R, ∀ i ∈ r.low, addOverlap T n η (Δ i).1 ∧ addOverlap U n η (Δ i).2)
    (hc : ∀ r ∈ R, SparseRead Δ r n m a θ) : Thin Δ R (((n:ℝ)^a)^6) := by
  intro r hr z
  obtain ⟨W,hw,hsub,hs⟩ := hc r hr
  let f := fun D : Finset ℚ => D.filter fun i => QuotientAddGroup.mk (Δ i) = z
  have hsub' : f r.low ⊆ W.biUnion f := by
    intro i hi
    obtain ⟨hi,hz⟩ := mem_filter.mp hi
    obtain ⟨D,hD,hd⟩ := mem_biUnion.mp (hsub hi)
    exact mem_biUnion.mpr ⟨D,hD,mem_filter.mpr ⟨hd,hz⟩⟩
  have hcap (D : Finset ℚ) (hD : D ∈ W) : ((f D).card:ℝ) ≤ (n:ℝ)^a := by
    rcases (hs D hD).2 z with hleft|hright
    · exact low_bound hn ht hts hgap (fun i hi => (h r hr i ((hs D hD).1 (mem_filter.mp hi).1)).1) hleft
    · exact low_bound hn hu hus hgap (fun i hi => (h r hr i ((hs D hD).1 (mem_filter.mp hi).1)).2) hright
  calc
    _ ≤ ∑ D ∈ W, ((f D).card:ℝ) := by exact_mod_cast (card_le_card hsub').trans card_biUnion_le
    _ ≤ W.card * (n:ℝ)^a := by
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := W) hcap
    _ ≤ _ := by
      rw [show (6:ℕ) = 5+1 from rfl,pow_succ]
      exact mul_le_mul_of_nonneg_right hw (by positivity)

end
end Erdos52.Refine
end SourceLowFibers

/- Erdos52/DeterminantOrder.lean -/
section SourceDeterminantOrder
/-! The local step in the congruence argument. Mathlib sets v_p(0) = 0,
so exact zero must be treated separately at every positive precision. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
noncomputable section

def Precise (p : ℕ) (d : ℤ) (x : ℚ) := x = 0 ∨ d ≤ padicValRat p x

def LocalUnit (p : ℕ) (x : ℚ) := x ≠ 0 ∧ padicValRat p x = 0

variable {p : ℕ} {d : ℤ} {x y : ℚ}

lemma Precise.zero (p : ℕ) (d : ℤ) : Precise p d 0 := Or.inl rfl

lemma Precise.add (hp : p.Prime) (hx : Precise p d x) (hy : Precise p d y) :
    Precise p d (x+y) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rcases hx with rfl|hx
  · simpa using hy
  rcases hy with rfl|hy
  · rw [add_zero]; exact Or.inr hx
  by_cases h : x+y = 0
  · exact Or.inl h
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

lemma Precise.neg (h : Precise p d x) : Precise p d (-x) := by
  simpa [Precise,padicValRat.neg] using h

lemma Precise.sum {ι : Type} (hp : p.Prime) {S : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ S, Precise p d (f i)) : Precise p d (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Precise.zero _ _
  | @insert j S hj ih =>
    rw [sum_insert hj]
    exact Precise.add hp (h j (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma LocalUnit.one (p : ℕ) : LocalUnit p 1 := ⟨one_ne_zero,padicValRat.one⟩

lemma LocalUnit.mul (hp : p.Prime) (hx : LocalUnit p x) (hy : LocalUnit p y) :
    LocalUnit p (x*y) := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨mul_ne_zero hx.1 hy.1,by rw [padicValRat.mul hx.1 hy.1,hx.2,hy.2,zero_add]⟩

lemma LocalUnit.prod {ι : Type} (hp : p.Prime) {S : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ S, LocalUnit p (f i)) : LocalUnit p (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact LocalUnit.one _
  | @insert j S hj ih =>
    rw [prod_insert hj]
    exact LocalUnit.mul hp (h j (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma unit_product_iff (hp : p.Prime) (hx : LocalUnit p x) :
    Precise p d (x*y) ↔ Precise p d y := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hy : y = 0
  · simp [hy,Precise]
  simp [Precise,hx.1,hy,padicValRat.mul hx.1 hy,hx.2]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem det_column (hp : p.Prime) (A : Matrix ι ι ℚ) (j : ι)
    (hj : ∀ i, Precise p d (A i j))
    (hu : ∀ i k, k ≠ j → LocalUnit p (A i k)) :
    Precise p d A.det := by
  rw [Matrix.det_apply']
  apply Precise.sum hp
  intro σ _
  have hprod : Precise p d (∏ k, A (σ k) k) := by
    rw [← prod_erase_mul _ _ (mem_univ j)]
    exact (unit_product_iff hp (LocalUnit.prod hp (fun k hk => hu (σ k) k
      (mem_erase.mp hk).1))).mpr (hj _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
  · simpa [h] using hprod
  · simpa [h] using hprod.neg

/-- Only the coefficient on the replaced column must be a local unit. -/
theorem replace_column (hp : p.Prime) (A : Matrix ι ι ℚ) (j : ι)
    (a : ι → ℚ) (hj : LocalUnit p (a j))
    (hu : ∀ i k, k ≠ j → LocalUnit p (A i k))
    (ht : ∀ i, Precise p d (∑ k, a k*A i k)) :
    Precise p d A.det := by
  have h := det_column (d := d) hp
    (A.updateCol j (fun i => ∑ k, a k • A i k)) j
    (fun i => by rw [Matrix.updateCol_self]; simpa only [smul_eq_mul] using ht i)
    (fun i k hk => by rw [Matrix.updateCol_ne hk]; exact hu i k hk)
  rw [Matrix.det_updateCol_sum,smul_eq_mul] at h
  exact (unit_product_iff hp hj).mp h

/-- Cancellation by at least d beyond the valuation of each unsigned term. -/
def Cancels (p : ℕ) (d : ℤ) (A : Matrix ι ι ℚ) : Prop :=
  ∀ σ : Equiv.Perm ι, (∏ j, A (σ j) j) ≠ 0 ∧
    Precise p (d + padicValRat p (∏ j, A (σ j) j)) A.det

/-- Dividing by a reference row shifts the determinant and all its terms
by exactly the same valuation. Its entries need not be local units. -/
theorem cancel_divide (hp : p.Prime) (A : Matrix ι ι ℚ)
    (b : ι → ℚ) (hb : ∀ j, b j ≠ 0) (hu : ∀ i j, LocalUnit p (A i j))
    (hd : Precise p d A.det) :
    Cancels p d (Matrix.of fun i j => A i j / b j) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hB : (∏ j, b j) ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => hb j)
  have hm : (Matrix.of fun i j => A i j / b j).det = A.det / ∏ j, b j := by
    have he : (Matrix.of fun i j => A i j / b j) =
        (Matrix.of fun i j => (b j)⁻¹ * A i j) := by
      ext i j
      simp [div_eq_mul_inv,mul_comm]
    rw [he,Matrix.det_mul_row,prod_inv_distrib,div_eq_mul_inv,mul_comm]
  intro σ
  have hv : LocalUnit p (∏ j, A (σ j) j) := LocalUnit.prod hp (fun j _ => hu _ _)
  simp only [Matrix.of_apply,prod_div_distrib]
  refine ⟨div_ne_zero hv.1 hB,?_⟩
  rw [hm,padicValRat.div hv.1 hB,hv.2]
  rcases hd with he|hd
  · exact Or.inl (by rw [he,zero_div])
  by_cases he : A.det = 0
  · exact Or.inl (by rw [he,zero_div])
  exact Or.inr (by rw [padicValRat.div he hB];omega)

end
end Erdos52.Congruence
end SourceDeterminantOrder

/- Erdos52/InfoTheory.lean -/
section SourceInfoTheory
/-!
# Self-Contained Finite Discrete Information Theory (Base 2)

This file develops finite discrete probability distributions `FinDist α` and base-2 Shannon
information theory completely over `Finset.sum` in `ℝ`, proving all information-theoretic tools
needed across Sections 3–8:

* Shannon entropy `entropy`, conditional entropy `condEntropy`, mutual information `mutualInfo`,
  KL divergence `klDiv`, and total variation distance `tvDist`.
* Chain rules, data processing inequalities, conditioning on indicators, fiber decomposition
  `condEntropy_eq_sum_fiber`, and the four-way mutual information identity (3.5).
* Binary entropy bounds: `binEntropy_le_three_sqrt` (`h₂(t) ≤ 3 √(t(1-t))`),
  `binEntropy_le_mul_log2_e_div`, `two_mul_le_binEntropy`.
* Pinsker's inequality in bits: `two_mul_tvDist_sq_le_klDiv`.
* Optimal single-point prediction error `optErr`, `optErr_le_entropy`, `optErr_le_one_sub_sum_sq`.
* Weighted Jensen collision-count inequality `collision_sum_sq_ge` and Hölder `(3/2, 3)`.
-/

open scoped BigOperators Classical

namespace Erdos52

section RealLogHelpers

/-- `-t * log₂(t)` with value `0` for `t ≤ 0`. -/
noncomputable def negMulLog2 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else -t * Real.logb 2 t

lemma negMulLog2_zero : negMulLog2 0 = 0 := by simp [negMulLog2]

lemma negMulLog2_one : negMulLog2 1 = 0 := by simp [negMulLog2]

lemma negMulLog2_of_pos {t : ℝ} (ht : 0 < t) : negMulLog2 t = -t * Real.logb 2 t := by
  simp [negMulLog2, not_le.mpr ht]

lemma negMulLog2_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ negMulLog2 t := by
  by_cases h : t ≤ 0
  · simp [negMulLog2, h]
  · push Not at h
    rw [negMulLog2_of_pos h]
    have hlog : Real.logb 2 t ≤ 0 := Real.logb_nonpos (by norm_num) (le_of_lt h) ht1
    nlinarith

/-- Base-2 binary entropy `h₂(t) = -t log₂ t - (1 - t) log₂ (1 - t)`. -/
noncomputable def binEntropy (t : ℝ) : ℝ :=
  negMulLog2 t + negMulLog2 (1 - t)

lemma binEntropy_symm (t : ℝ) : binEntropy (1 - t) = binEntropy t := by
  simp [binEntropy, add_comm]

lemma binEntropy_zero : binEntropy 0 = 0 := by simp [binEntropy, negMulLog2_zero, negMulLog2_one]

lemma binEntropy_one : binEntropy 1 = 0 := by simp [binEntropy, negMulLog2_zero, negMulLog2_one]

lemma binEntropy_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ binEntropy t :=
  add_nonneg (negMulLog2_nonneg ht0 ht1) (negMulLog2_nonneg (by linarith) (by linarith))

lemma log2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

lemma logb_two_eq (x : ℝ) : Real.logb 2 x = Real.log x / Real.log 2 := rfl

lemma log_two_gt_half : (0.69 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma log_two_lt : Real.log 2 < (0.70 : ℝ) := by
  linarith [Real.log_two_lt_d9]

/-- Elementary inequality `log₂(1 + x) ≤ x / ln 2` for `x ≥ 0`. -/
lemma logb_two_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (1 + x) ≤ x / Real.log 2 := by
  rw [logb_two_eq]
  apply div_le_div_of_nonneg_right _ (le_of_lt log2_pos)
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith

/-- `-(1 - t) * ln(1 - t) ≤ t` for `t ∈ [0, 1]`. -/
lemma neg_one_sub_mul_log_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -(1 - t) * Real.log (1 - t) ≤ t := by
  by_cases h1 : t = 1
  · subst h1; simp
  · have hpos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 h1]
    have hinv : 0 < (1 - t)⁻¹ := inv_pos.mpr hpos
    have h := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at h
    have hmul : (1 - t) * (-Real.log (1 - t)) ≤ (1 - t) * ((1 - t)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    have hrhs : (1 - t) * ((1 - t)⁻¹ - 1) = t := by
      field_simp [ne_of_gt hpos]
      ring
    linarith

/-- `h₂(t) ≤ t * log₂(e / t)` for `0 < t ≤ 1`. -/
lemma binEntropy_le_mul_log2_e_div {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    binEntropy t ≤ t * (Real.logb 2 (1 / t) + 1 / Real.log 2) := by
  rw [binEntropy, negMulLog2_of_pos ht0]
  have hterm1 : -t * Real.logb 2 t = t * Real.logb 2 (1 / t) := by
    rw [one_div, Real.logb_inv]; ring
  rw [hterm1]
  have hterm2 : negMulLog2 (1 - t) ≤ t * (1 / Real.log 2) := by
    by_cases h1 : t = 1
    · subst h1; simp [negMulLog2_zero]; positivity
    · have hpos : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 h1]
      rw [negMulLog2_of_pos hpos, logb_two_eq]
      have h := neg_one_sub_mul_log_le (le_of_lt ht0) ht1
      calc -(1 - t) * (Real.log (1 - t) / Real.log 2)
          = (-(1 - t) * Real.log (1 - t)) / Real.log 2 := by ring
        _ ≤ t / Real.log 2 := div_le_div_of_nonneg_right h (le_of_lt log2_pos)
        _ = t * (1 / Real.log 2) := by ring
  linarith

/-- `h₂(t) ≤ 3 * √(t * (1 - t))` for all `t ∈ [0, 1]`. -/
lemma binEntropy_le_three_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binEntropy t ≤ 3 * Real.sqrt (t * (1 - t)) := by
  by_cases h0 : t = 0
  · subst h0; simp [binEntropy_zero]
  by_cases h1 : t = 1
  · subst h1; simp [binEntropy_one]
  have hp0 : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  have hp1 : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 h1]
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr hp0
  have hs1 : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr hp1
  have hsum_pos : 0 < Real.sqrt t + Real.sqrt (1 - t) := by positivity
  have h1' : Real.log ((Real.sqrt t)⁻¹ / (Real.sqrt t + Real.sqrt (1 - t))) ≤
      (Real.sqrt t)⁻¹ / (Real.sqrt t + Real.sqrt (1 - t)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2' : Real.log ((Real.sqrt (1 - t))⁻¹ / (Real.sqrt t + Real.sqrt (1 - t))) ≤
      (Real.sqrt (1 - t))⁻¹ / (Real.sqrt t + Real.sqrt (1 - t)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hcomb : t * Real.log ((Real.sqrt t)⁻¹ / (Real.sqrt t + Real.sqrt (1 - t))) +
      (1 - t) * Real.log ((Real.sqrt (1 - t))⁻¹ / (Real.sqrt t + Real.sqrt (1 - t))) ≤ 0 := by
    have ha := mul_le_mul_of_nonneg_left h1' (le_of_lt hp0)
    have hb := mul_le_mul_of_nonneg_left h2' (le_of_lt hp1)
    have hsq0 : t * (Real.sqrt t)⁻¹ = Real.sqrt t := by
      rw [mul_inv_eq_iff_eq_mul₀ (ne_of_gt hs0), Real.mul_self_sqrt (le_of_lt hp0)]
    have hsq1 : (1 - t) * (Real.sqrt (1 - t))⁻¹ = Real.sqrt (1 - t) := by
      rw [mul_inv_eq_iff_eq_mul₀ (ne_of_gt hs1), Real.mul_self_sqrt (le_of_lt hp1)]
    have hsum_eq : t * ((Real.sqrt t)⁻¹ / (Real.sqrt t + Real.sqrt (1 - t)) - 1) +
        (1 - t) * ((Real.sqrt (1 - t))⁻¹ / (Real.sqrt t + Real.sqrt (1 - t)) - 1) = 0 := by
      have hne : Real.sqrt t + Real.sqrt (1 - t) ≠ 0 := ne_of_gt hsum_pos
      calc t * ((Real.sqrt t)⁻¹ / (Real.sqrt t + Real.sqrt (1 - t)) - 1) +
            (1 - t) * ((Real.sqrt (1 - t))⁻¹ / (Real.sqrt t + Real.sqrt (1 - t)) - 1)
          = (t * (Real.sqrt t)⁻¹ + (1 - t) * (Real.sqrt (1 - t))⁻¹) /
              (Real.sqrt t + Real.sqrt (1 - t)) - (t + (1 - t)) := by ring
        _ = (Real.sqrt t + Real.sqrt (1 - t)) / (Real.sqrt t + Real.sqrt (1 - t)) - 1 := by
              rw [hsq0, hsq1]; ring
        _ = 0 := by rw [div_self hne, sub_self]
    linarith
  have hlog_lhs : t * Real.log ((Real.sqrt t)⁻¹ / (Real.sqrt t + Real.sqrt (1 - t))) +
      (1 - t) * Real.log ((Real.sqrt (1 - t))⁻¹ / (Real.sqrt t + Real.sqrt (1 - t))) =
      (-t * Real.log t - (1 - t) * Real.log (1 - t)) / 2 -
      Real.log (Real.sqrt t + Real.sqrt (1 - t)) := by
    rw [Real.log_div (inv_ne_zero (ne_of_gt hs0)) (ne_of_gt hsum_pos),
        Real.log_div (inv_ne_zero (ne_of_gt hs1)) (ne_of_gt hsum_pos),
        Real.log_inv, Real.log_inv, Real.log_sqrt (le_of_lt hp0), Real.log_sqrt (le_of_lt hp1)]
    ring
  have hnat : -t * Real.log t - (1 - t) * Real.log (1 - t) ≤
      2 * Real.log (Real.sqrt t + Real.sqrt (1 - t)) := by linarith
  have hsq : (Real.sqrt t + Real.sqrt (1 - t)) ^ 2 = 1 + 2 * Real.sqrt (t * (1 - t)) := by
    have hmul : Real.sqrt t * Real.sqrt (1 - t) = Real.sqrt (t * (1 - t)) :=
      (Real.sqrt_mul (le_of_lt hp0) (1 - t)).symm
    calc (Real.sqrt t + Real.sqrt (1 - t)) ^ 2
        = (Real.sqrt t) ^ 2 + 2 * (Real.sqrt t * Real.sqrt (1 - t)) + (Real.sqrt (1 - t)) ^ 2 := by ring
      _ = t + 2 * Real.sqrt (t * (1 - t)) + (1 - t) := by
          rw [Real.sq_sqrt (le_of_lt hp0), Real.sq_sqrt (le_of_lt hp1), hmul]
      _ = 1 + 2 * Real.sqrt (t * (1 - t)) := by ring
  have h2log : 2 * Real.log (Real.sqrt t + Real.sqrt (1 - t)) =
      Real.log (1 + 2 * Real.sqrt (t * (1 - t))) := by
    rw [← hsq, Real.log_pow]; norm_num
  have hle_lin : Real.log (1 + 2 * Real.sqrt (t * (1 - t))) ≤ 2 * Real.sqrt (t * (1 - t)) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 * Real.sqrt (t * (1 - t)))
    linarith
  have hbit : binEntropy t = (-t * Real.log t - (1 - t) * Real.log (1 - t)) / Real.log 2 := by
    rw [binEntropy, negMulLog2_of_pos hp0, negMulLog2_of_pos hp1, logb_two_eq, logb_two_eq]
    ring
  rw [hbit]
  have hdiv : (-t * Real.log t - (1 - t) * Real.log (1 - t)) / Real.log 2 ≤
      (2 * Real.sqrt (t * (1 - t))) / Real.log 2 :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt log2_pos)
  have h23 : (2 : ℝ) / Real.log 2 ≤ 3 := by
    rw [div_le_iff₀ log2_pos]
    linarith [log_two_gt_half]
  calc (-t * Real.log t - (1 - t) * Real.log (1 - t)) / Real.log 2
      ≤ (2 / Real.log 2) * Real.sqrt (t * (1 - t)) := by
          linarith [show (2 * Real.sqrt (t * (1 - t))) / Real.log 2 =
            (2 / Real.log 2) * Real.sqrt (t * (1 - t)) by ring]
    _ ≤ 3 * Real.sqrt (t * (1 - t)) :=
        mul_le_mul_of_nonneg_right h23 (Real.sqrt_nonneg _)

/-- `binEntropy t ≤ 1` for all `t ∈ [0, 1]`. -/
lemma binEntropy_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : binEntropy t ≤ 1 := by
  by_cases h0 : t = 0
  · subst h0; simp [binEntropy_zero]
  by_cases h1 : t = 1
  · subst h1; simp [binEntropy_one]
  have hp0 : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  have hp1 : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 h1]
  have ha := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 / 2) / t by positivity)
  have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 / 2) / (1 - t) by positivity)
  have hcomb : t * Real.log ((1 / 2) / t) + (1 - t) * Real.log ((1 / 2) / (1 - t)) ≤ 0 := by
    have hma := mul_le_mul_of_nonneg_left ha (le_of_lt hp0)
    have hmb := mul_le_mul_of_nonneg_left hb (le_of_lt hp1)
    have hsum : t * ((1 / 2) / t - 1) + (1 - t) * ((1 / 2) / (1 - t) - 1) = 0 := by
      field_simp [ne_of_gt hp0, ne_of_gt hp1]; ring
    linarith
  rw [Real.log_div (by positivity) (ne_of_gt hp0), Real.log_div (by positivity) (ne_of_gt hp1),
      one_div, Real.log_inv] at hcomb
  have hnat : -t * Real.log t - (1 - t) * Real.log (1 - t) ≤ Real.log 2 := by linarith
  rw [binEntropy, negMulLog2_of_pos hp0, negMulLog2_of_pos hp1, logb_two_eq, logb_two_eq]
  have : -t * (Real.log t / Real.log 2) + -(1 - t) * (Real.log (1 - t) / Real.log 2) =
      (-t * Real.log t - (1 - t) * Real.log (1 - t)) / Real.log 2 := by ring
  rw [this, div_le_one log2_pos]
  exact hnat

/-- For `t ∈ [0, 1/2]`, `2 * t ≤ h₂(t)`. -/
lemma two_mul_le_binEntropy {t : ℝ} (ht0 : 0 ≤ t) (ht12 : t ≤ 1 / 2) :
    2 * t ≤ binEntropy t := by
  by_cases h0 : t = 0
  · subst h0; simp [binEntropy_zero]
  have hp0 : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  have h1t_pos : 0 < 1 - t := by linarith
  have hlog_ge : 1 ≤ -Real.logb 2 t := by
    rw [logb_two_eq, le_neg, div_le_iff₀ log2_pos, neg_mul, one_mul, ← Real.log_inv]
    exact Real.log_le_log hp0 (by norm_num; linarith)
  have hterm1 : t ≤ negMulLog2 t := by
    rw [negMulLog2_of_pos hp0]
    nlinarith
  have hterm2 : t ≤ negMulLog2 (1 - t) := by
    rw [negMulLog2_of_pos h1t_pos, logb_two_eq]
    have hgoal : t * Real.log 2 ≤ -(1 - t) * Real.log (1 - t) := by
      have hw0 : 0 ≤ 1 - 2 * t := by linarith
      have hw1 : 0 ≤ 2 * t := by linarith
      have hsum : (1 - 2 * t) + 2 * t = 1 := by ring
      have hconv := Real.convexOn_mul_log
      have hmem1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
      have hmem2 : (1 / 2 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
      have hineq := hconv.2 hmem1 hmem2 hw0 hw1 hsum
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hineq
      have hcomb : (1 - 2 * t) * 1 + 2 * t * (1 / 2) = 1 - t := by ring
      rw [hcomb] at hineq
      have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hhalf] at hineq
      linarith
    have : -(1 - t) * (Real.log (1 - t) / Real.log 2) =
        (-(1 - t) * Real.log (1 - t)) / Real.log 2 := by ring
    rw [this, le_div_iff₀ log2_pos]
    exact hgoal
  rw [binEntropy]
  linarith

/-- Binary Pinsker inequality in nats: `2 (p - q)^2 ≤ p ln(p/q) + (1-p) ln((1-p)/(1-q))`
for `p ∈ [0, 1]` and `q ∈ (0, 1)`. -/
lemma binary_pinsker_nat {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤
      (if p = 0 then 0 else p * Real.log (p / q)) +
      (if p = 1 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q))) := by
  let φ : ℝ → ℝ := fun x =>
    (if p = 0 then 0 else p * Real.log (p / x)) +
    (if p = 1 then 0 else (1 - p) * Real.log ((1 - p) / (1 - x))) - 2 * (p - x) ^ 2
  have hφp : φ p = 0 := by
    by_cases h0 : p = 0 <;> by_cases h1 : p = 1 <;> simp [φ, h0, h1]
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ ((x - p) * (1 / (x * (1 - x)) - 4)) x := by
    intro x ⟨hx0, hx1⟩
    have hx_ne : x ≠ 0 := ne_of_gt hx0
    have h1x_ne : 1 - x ≠ 0 := ne_of_gt (by linarith)
    have hd1 : HasDerivAt (fun x => if p = 0 then (0 : ℝ) else p * Real.log (p / x)) (-p / x) x := by
      split_ifs with h0
      · subst h0; simpa using hasDerivAt_const x (0 : ℝ)
      · have hlog : HasDerivAt (fun y => Real.log (p / y)) (-x⁻¹) x := by
          have hev : (fun y => Real.log (p / y)) =ᶠ[nhds x] (fun y => Real.log p - Real.log y) := by
            filter_upwards [eventually_ne_nhds hx_ne] with y hy
            exact Real.log_div h0 hy
          have hsub : HasDerivAt (fun y => Real.log p - Real.log y) (0 - x⁻¹) x :=
            (hasDerivAt_const x (Real.log p)).sub (Real.hasDerivAt_log hx_ne)
          exact (hsub.congr_of_eventuallyEq hev).congr_deriv (by ring)
        exact (hlog.const_mul p).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x => if p = 1 then (0 : ℝ) else (1 - p) * Real.log ((1 - p) / (1 - x)))
        ((1 - p) / (1 - x)) x := by
      split_ifs with h1
      · subst h1; simpa using hasDerivAt_const x (0 : ℝ)
      · have hp1_ne : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
        have hlog : HasDerivAt (fun y => Real.log ((1 - p) / (1 - y))) ((1 - x)⁻¹) x := by
          have hev : (fun y => Real.log ((1 - p) / (1 - y))) =ᶠ[nhds x]
              (fun y => Real.log (1 - p) - Real.log (1 - y)) := by
            filter_upwards [eventually_ne_nhds (show x ≠ 1 by linarith)] with y hy
            exact Real.log_div hp1_ne (sub_ne_zero.mpr (Ne.symm hy))
          have hsub : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) x :=
            (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
          have hcomp : HasDerivAt (fun y => Real.log (1 - y)) ((1 - x)⁻¹ * (0 - 1)) x :=
            (Real.hasDerivAt_log h1x_ne).comp x hsub
          have hdiff : HasDerivAt (fun y => Real.log (1 - p) - Real.log (1 - y))
              (0 - (1 - x)⁻¹ * (0 - 1)) x :=
            (hasDerivAt_const x (Real.log (1 - p))).sub hcomp
          exact (hdiff.congr_of_eventuallyEq hev).congr_deriv (by ring)
        exact (hlog.const_mul (1 - p)).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun y => 2 * (p - y) ^ 2) (-4 * (p - x)) x := by
      have hsub : HasDerivAt (fun y : ℝ => p - y) (0 - 1) x :=
        (hasDerivAt_const x p).sub (hasDerivAt_id x)
      have hsq : HasDerivAt (fun y => (p - y) ^ 2) (2 * (p - x) ^ (2 - 1) * (0 - 1)) x :=
        (hasDerivAt_pow 2 (p - x)).comp x hsub
      exact (hsq.const_mul 2).congr_deriv (by ring)
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    field_simp [hx_ne, h1x_ne]
    ring
  have hfactor_nn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ 1 / (x * (1 - x)) - 4 := by
    intro x ⟨hx0, hx1⟩
    have hprod_pos : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
    have h4 : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
    rw [sub_nonneg, le_div_iff₀ hprod_pos]
    linarith
  have hcont : ContinuousOn φ (Set.Icc (min p q) (max p q)) := by
    intro x hx
    have h1 : ContinuousAt (fun x => if p = 0 then (0 : ℝ) else p * Real.log (p / x)) x := by
      split_ifs with h0
      · exact continuousAt_const
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
        have hx_pos : 0 < x := lt_of_lt_of_le (lt_min hp_pos hq0) hx.1
        exact continuousAt_const.mul ((continuousAt_const.div continuousAt_id (ne_of_gt hx_pos)).log
          (ne_of_gt (div_pos hp_pos hx_pos)))
    have h2 : ContinuousAt (fun x => if p = 1 then (0 : ℝ) else (1 - p) * Real.log ((1 - p) / (1 - x))) x := by
      split_ifs with h1'
      · exact continuousAt_const
      · have hp1_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 h1']
        have hx_lt1 : x < 1 := lt_of_le_of_lt hx.2 (max_lt (lt_of_le_of_ne hp1 h1') hq1)
        have h1x_pos : 0 < 1 - x := by linarith
        exact continuousAt_const.mul
          ((continuousAt_const.div (continuousAt_const.sub continuousAt_id) (ne_of_gt h1x_pos)).log
            (ne_of_gt (div_pos hp1_pos h1x_pos)))
    have h3 : ContinuousAt (fun x => 2 * (p - x) ^ 2) x :=
      continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2)
    exact ((h1.add h2).sub h3).continuousWithinAt
  have hgoal : 0 ≤ φ q := by
    rcases lt_trichotomy q p with hlt | rfl | hgt
    · have hcont' : ContinuousOn φ (Set.Icc q p) := by
        simpa [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] using hcont
      have hdiff' : DifferentiableOn ℝ φ (Set.Ioo q p) := fun x hx =>
        (hderiv x ⟨lt_trans hq0 hx.1, lt_of_lt_of_le hx.2 hp1⟩).differentiableAt.differentiableWithinAt
      obtain ⟨c, ⟨hqc, hcp⟩, hc⟩ := exists_deriv_eq_slope φ hlt hcont' hdiff'
      have hdc := (hderiv c ⟨lt_trans hq0 hqc, lt_of_lt_of_le hcp hp1⟩).deriv
      have hneg : deriv φ c ≤ 0 := by
        rw [hdc]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (hfactor_nn c ⟨lt_trans hq0 hqc, lt_of_lt_of_le hcp hp1⟩)
      rw [hc, hφp, zero_sub, div_nonpos_iff] at hneg
      rcases hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith
      · linarith
    · rw [hφp]
    · have hcont' : ContinuousOn φ (Set.Icc p q) := by
        simpa [min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hgt)] using hcont
      have hdiff' : DifferentiableOn ℝ φ (Set.Ioo p q) := fun x hx =>
        (hderiv x ⟨lt_of_le_of_lt hp0 hx.1, lt_trans hx.2 hq1⟩).differentiableAt.differentiableWithinAt
      obtain ⟨c, ⟨hpc, hcq⟩, hc⟩ := exists_deriv_eq_slope φ hgt hcont' hdiff'
      have hdc := (hderiv c ⟨lt_of_le_of_lt hp0 hpc, lt_trans hcq hq1⟩).deriv
      have hpos : 0 ≤ deriv φ c := by
        rw [hdc]
        exact mul_nonneg (by linarith)
          (hfactor_nn c ⟨lt_of_le_of_lt hp0 hpc, lt_trans hcq hq1⟩)
      rw [hc, hφp, sub_zero, div_nonneg_iff] at hpos
      rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · linarith
  simp only [φ] at hgoal
  linarith

end RealLogHelpers

section FinDistCore

/-- A finite discrete probability distribution over `α`, represented directly by a finite support
`supp` and nonnegative real weights `w` summing to `1`. -/
structure FinDist (α : Type*) where
  supp : Finset α
  w : α → ℝ
  w_nonneg : ∀ a, 0 ≤ w a
  w_zero_of_not_mem : ∀ a, a ∉ supp → w a = 0
  sum_w : ∑ a ∈ supp, w a = 1

namespace FinDist

variable {α β γ δ : Type*}

lemma supp_nonempty (μ : FinDist α) : μ.supp.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := μ.sum_w
  rw [h, Finset.sum_empty] at this
  norm_num at this

lemma sum_w_of_superset (μ : FinDist α) {s : Finset α} (hs : μ.supp ⊆ s) :
    ∑ a ∈ s, μ.w a = 1 := by
  rw [← μ.sum_w]
  symm
  exact Finset.sum_subset hs (fun a _ ha => μ.w_zero_of_not_mem a ha)

lemma w_le_one (μ : FinDist α) (a : α) : μ.w a ≤ 1 := by
  by_cases ha : a ∈ μ.supp
  · rw [← μ.sum_w]
    exact Finset.single_le_sum (fun x _ => μ.w_nonneg x) ha
  · rw [μ.w_zero_of_not_mem a ha]
    norm_num

/-- Probability of an event `P`. -/
noncomputable def prob (μ : FinDist α) (P : α → Prop) : ℝ :=
  ∑ a ∈ μ.supp.filter P, μ.w a

lemma prob_eq_sum_of_superset (μ : FinDist α) (P : α → Prop) {s : Finset α} (hs : μ.supp ⊆ s) :
    μ.prob P = ∑ a ∈ s.filter P, μ.w a := by
  unfold prob
  refine Finset.sum_subset (fun a ha => ?_) (fun a ha hnot => ?_)
  · rw [Finset.mem_filter] at ha ⊢
    exact ⟨hs ha.1, ha.2⟩
  · rw [Finset.mem_filter] at ha hnot
    exact μ.w_zero_of_not_mem a (fun hm => hnot ⟨hm, ha.2⟩)

lemma prob_nonneg (μ : FinDist α) (P : α → Prop) : 0 ≤ μ.prob P :=
  Finset.sum_nonneg fun a _ => μ.w_nonneg a

lemma prob_le_one (μ : FinDist α) (P : α → Prop) : μ.prob P ≤ 1 := by
  rw [prob, ← μ.sum_w]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun a _ _ => μ.w_nonneg a)

lemma prob_add_prob_not (μ : FinDist α) (P : α → Prop) :
    μ.prob P + μ.prob (fun a => ¬ P a) = 1 := by
  unfold prob
  rw [Finset.sum_filter_add_sum_filter_not, μ.sum_w]

/-- Expectation of a real function `f`. -/
noncomputable def expect (μ : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ a ∈ μ.supp, μ.w a * f a

lemma expect_mono (μ : FinDist α) {f g : α → ℝ} (h : ∀ a ∈ μ.supp, f a ≤ g a) :
    μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.w_nonneg a)

lemma expect_const (μ : FinDist α) (c : ℝ) : μ.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, μ.sum_w]

lemma expect_add (μ : FinDist α) (f g : α → ℝ) :
    μ.expect (fun a => f a + g a) = μ.expect f + μ.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

lemma expect_const_mul (μ : FinDist α) (c : ℝ) (f : α → ℝ) :
    μ.expect (fun a => c * f a) = c * μ.expect f := by
  simp [expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Uniform distribution on a nonempty `Finset`. -/
noncomputable def uniform (s : Finset α) (hs : s.Nonempty) : FinDist α where
  supp := s
  w := fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0
  w_nonneg := fun a => by split_ifs <;> positivity
  w_zero_of_not_mem := fun a ha => by simp [ha]
  sum_w := by
    have hne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'
    calc ∑ a ∈ s, (if a ∈ s then (s.card : ℝ)⁻¹ else 0)
        = ∑ _a ∈ s, (s.card : ℝ)⁻¹ := Finset.sum_congr rfl fun a ha => by simp [ha]
      _ = (s.card : ℝ) * (s.card : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ hne

/-- Pushforward distribution under a function `f : α → β`. -/
noncomputable def map (μ : FinDist α) (f : α → β) : FinDist β where
  supp := μ.supp.image f
  w := fun b => ∑ a ∈ μ.supp.filter (fun a => f a = b), μ.w a
  w_nonneg := fun _ => Finset.sum_nonneg fun a _ => μ.w_nonneg a
  w_zero_of_not_mem := fun b hb => by
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.mem_filter] at ha
    exfalso
    exact hb (Finset.mem_image.mpr ⟨a, ha.1, ha.2⟩)
  sum_w := by
    rw [Finset.sum_fiberwise_of_maps_to (g := f) (t := μ.supp.image f)
      (fun a ha => Finset.mem_image_of_mem f ha)]
    exact μ.sum_w

lemma map_id_w (μ : FinDist α) (a : α) : (μ.map id).w a = μ.w a := by
  simp only [map, id_eq]
  have hfilt : μ.supp.filter (fun x => x = a) = if a ∈ μ.supp then {a} else ∅ := by
    ext x
    split_ifs with ha
    · simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => by subst h; exact ⟨ha, rfl⟩⟩
    · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx heq; exact ha (heq ▸ hx)
  rw [hfilt]
  split_ifs with ha
  · simp
  · simp [μ.w_zero_of_not_mem a ha]

lemma map_comp_w (μ : FinDist α) (f : α → β) (g : β → γ) (c : γ) :
    ((μ.map f).map g).w c = (μ.map (g ∘ f)).w c := by
  simp only [map, Function.comp_apply]
  trans ∑ b ∈ (μ.supp.image f).filter (fun b => g b = c),
      ∑ a ∈ μ.supp.filter (fun a => f a = b), μ.w a
  · rfl
  · rw [← Finset.sum_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨b, ⟨_, rfl⟩, ha, rfl⟩; exact ⟨ha, rfl⟩
      · rintro ⟨ha, rfl⟩; exact ⟨f a, ⟨⟨a, ha, rfl⟩, rfl⟩, ha, rfl⟩
    · intro b₁ _ b₂ _ hne
      exact Finset.disjoint_left.mpr fun a ha₁ ha₂ => by
        rw [Finset.mem_filter] at ha₁ ha₂
        exact hne (ha₁.2.symm.trans ha₂.2)

lemma expect_map (μ : FinDist α) (f : α → β) (g : β → ℝ) :
    (μ.map f).expect g = μ.expect (fun a => g (f a)) := by
  simp only [expect, map]
  trans ∑ b ∈ μ.supp.image f, ∑ a ∈ μ.supp.filter (fun a => f a = b), μ.w a * g (f a)
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
  · exact Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem f ha) _

/-- Independent product distribution `μ ⊗ ν`. -/
noncomputable def prod (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  supp := μ.supp ×ˢ ν.supp
  w := fun p => μ.w p.1 * ν.w p.2
  w_nonneg := fun p => mul_nonneg (μ.w_nonneg p.1) (ν.w_nonneg p.2)
  w_zero_of_not_mem := fun p hp => by
    rw [Finset.mem_product, not_and_or] at hp
    rcases hp with h1 | h2
    · simp [μ.w_zero_of_not_mem p.1 h1]
    · simp [ν.w_zero_of_not_mem p.2 h2]
  sum_w := by
    rw [Finset.sum_product, ← Finset.sum_mul_sum, μ.sum_w, ν.sum_w, mul_one]

lemma prod_map_fst_w (μ : FinDist α) (ν : FinDist β) (a : α) :
    ((μ.prod ν).map Prod.fst).w a = μ.w a := by
  simp only [map, prod]
  by_cases ha : a ∈ μ.supp
  · have hfilt : (μ.supp ×ˢ ν.supp).filter (fun p => p.1 = a) = ({a} : Finset α) ×ˢ ν.supp := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, hy⟩, hx⟩ => ⟨hx, hy⟩, fun ⟨hx, hy⟩ => ⟨⟨hx ▸ ha, hy⟩, hx⟩⟩
    rw [hfilt, Finset.sum_product, Finset.sum_singleton]
    dsimp only
    rw [← Finset.mul_sum, ν.sum_w, mul_one]
  · rw [μ.w_zero_of_not_mem a ha]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rw [hp.2, μ.w_zero_of_not_mem a ha, zero_mul]

lemma prod_map_snd_w (μ : FinDist α) (ν : FinDist β) (b : β) :
    ((μ.prod ν).map Prod.snd).w b = ν.w b := by
  simp only [map, prod]
  by_cases hb : b ∈ ν.supp
  · have hfilt : (μ.supp ×ˢ ν.supp).filter (fun p => p.2 = b) = μ.supp ×ˢ ({b} : Finset β) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hx, _⟩, hy⟩ => ⟨hx, hy⟩, fun ⟨hx, hy⟩ => ⟨⟨hx, hy ▸ hb⟩, hy⟩⟩
    rw [hfilt, Finset.sum_product]
    simp only [Finset.sum_singleton]
    rw [← Finset.sum_mul, μ.sum_w, one_mul]
  · rw [ν.w_zero_of_not_mem b hb]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rw [hp.2, ν.w_zero_of_not_mem b hb, mul_zero]

/-- Markov kernel / semidirect product distribution `(X, Y)` where `X ~ μ` and `Y | X=a ~ K a`. -/
noncomputable def bind (μ : FinDist α) (K : α → FinDist β) : FinDist (α × β) where
  supp := μ.supp.biUnion (fun a => (K a).supp.image (fun b => (a, b)))
  w := fun p => μ.w p.1 * (K p.1).w p.2
  w_nonneg := fun p => mul_nonneg (μ.w_nonneg p.1) ((K p.1).w_nonneg p.2)
  w_zero_of_not_mem := fun ⟨a, b⟩ hp => by
    simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq, not_exists, not_and] at hp
    by_cases ha : a ∈ μ.supp
    · have hb : b ∉ (K a).supp := fun hb => hp a ha b hb rfl rfl
      simp [(K a).w_zero_of_not_mem b hb]
    · simp [μ.w_zero_of_not_mem a ha]
  sum_w := by
    rw [Finset.sum_biUnion]
    · trans ∑ a ∈ μ.supp, μ.w a * ∑ b ∈ (K a).supp, (K a).w b
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_image (fun b₁ _ b₂ _ h => (Prod.mk.inj h).2), Finset.mul_sum]
      · simp_rw [(K _).sum_w, mul_one]
        exact μ.sum_w
    · intro a₁ _ a₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ => by
        rcases Finset.mem_image.mp hp₁ with ⟨b₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨b₂, _, h⟩
        exact hne (Prod.mk.inj h).1.symm

/-- Conditional distribution of `μ` given a positive-probability event `P`. -/
noncomputable def cond (μ : FinDist α) (P : α → Prop) (hP : 0 < μ.prob P) : FinDist α where
  supp := μ.supp.filter P
  w := fun a => if P a then μ.w a / μ.prob P else 0
  w_nonneg := fun a => by
    split_ifs
    · exact div_nonneg (μ.w_nonneg a) (le_of_lt hP)
    · rfl
  w_zero_of_not_mem := fun a ha => by
    rw [Finset.mem_filter, not_and] at ha
    split_ifs with hPa
    · by_cases ham : a ∈ μ.supp
      · exact (ha ham hPa).elim
      · simp [μ.w_zero_of_not_mem a ham]
    · rfl
  sum_w := by
    calc ∑ a ∈ μ.supp.filter P, (if P a then μ.w a / μ.prob P else 0)
        = ∑ a ∈ μ.supp.filter P, μ.w a / μ.prob P :=
          Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
      _ = (∑ a ∈ μ.supp.filter P, μ.w a) / μ.prob P := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self (ne_of_gt hP)

/-- Conditional distribution of the first coordinate given the second coordinate equals `b`. -/
noncomputable def fiber (μ : FinDist (α × β)) (b : β) (hb : 0 < (μ.map Prod.snd).w b) :
    FinDist α where
  supp := (μ.supp.filter (fun p => p.2 = b)).image Prod.fst
  w := fun a => μ.w (a, b) / (μ.map Prod.snd).w b
  w_nonneg := fun a => div_nonneg (μ.w_nonneg (a, b)) (le_of_lt hb)
  w_zero_of_not_mem := fun a ha => by
    have hnot : (a, b) ∉ μ.supp := fun hmem =>
      ha (Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
    simp [μ.w_zero_of_not_mem (a, b) hnot]
  sum_w := by
    have hinj : Set.InjOn Prod.fst (μ.supp.filter (fun p => p.2 = b) : Set (α × β)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
    rw [Finset.sum_image hinj, ← Finset.sum_div]
    have hnum : ∑ p ∈ μ.supp.filter (fun p => p.2 = b), μ.w (p.1, b) = (μ.map Prod.snd).w b := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← (Finset.mem_filter.mp hp).2]
    rw [hnum, div_self (ne_of_gt hb)]

end FinDist

end FinDistCore

section EntropyAndInfo

variable {α β γ δ : Type*}

/-- Base-2 Shannon entropy `H(μ) = ∑_a -w(a) log₂ w(a)`. -/
noncomputable def entropy (μ : FinDist α) : ℝ :=
  ∑ a ∈ μ.supp, negMulLog2 (μ.w a)

lemma entropy_eq_sum_of_superset (μ : FinDist α) {s : Finset α} (hs : μ.supp ⊆ s) :
    entropy μ = ∑ a ∈ s, negMulLog2 (μ.w a) := by
  unfold entropy
  exact Finset.sum_subset hs (fun a _ ha => by rw [μ.w_zero_of_not_mem a ha, negMulLog2_zero])

lemma entropy_congr {μ ν : FinDist α} (h : ∀ a, μ.w a = ν.w a) :
    entropy μ = entropy ν := by
  rw [entropy_eq_sum_of_superset μ (Finset.subset_union_left (s₂ := ν.supp)),
      entropy_eq_sum_of_superset ν (Finset.subset_union_right (s₁ := μ.supp))]
  exact Finset.sum_congr rfl fun a _ => by rw [h a]

lemma entropy_map_comp (μ : FinDist α) (f : α → β) (g : β → γ) :
    entropy ((μ.map f).map g) = entropy (μ.map (g ∘ f)) :=
  entropy_congr (fun c => μ.map_comp_w f g c)

lemma entropy_nonneg (μ : FinDist α) : 0 ≤ entropy μ :=
  Finset.sum_nonneg fun a _ => negMulLog2_nonneg (μ.w_nonneg a) (μ.w_le_one a)

lemma entropy_uniform (s : Finset α) (hs : s.Nonempty) :
    entropy (FinDist.uniform s hs) = Real.logb 2 (s.card : ℝ) := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  unfold entropy FinDist.uniform
  dsimp only
  calc ∑ a ∈ s, negMulLog2 (if a ∈ s then (s.card : ℝ)⁻¹ else 0)
      = ∑ _a ∈ s, negMulLog2 ((s.card : ℝ)⁻¹) :=
        Finset.sum_congr rfl fun a ha => by simp [ha]
    _ = (s.card : ℝ) * (-(s.card : ℝ)⁻¹ * Real.logb 2 ((s.card : ℝ)⁻¹)) := by
        rw [Finset.sum_const, nsmul_eq_mul, negMulLog2_of_pos (inv_pos.mpr hpos)]
    _ = Real.logb 2 (s.card : ℝ) := by
        rw [Real.logb_inv]
        field_simp [ne_of_gt hpos]

/-- Fundamental Gibbs / log-sum inequality over finite sets. -/
lemma gibbs_logb_le_zero {s : Finset α} {p q : α → ℝ}
    (hp_nn : ∀ a ∈ s, 0 ≤ p a) (hq_nn : ∀ a ∈ s, 0 ≤ q a)
    (hp_sum : ∑ a ∈ s, p a = 1) (hq_sum : ∑ a ∈ s, q a ≤ 1)
    (hpos : ∀ a ∈ s, 0 < p a → 0 < q a) :
    ∑ a ∈ s, (if p a ≤ 0 then 0 else p a * Real.logb 2 (q a / p a)) ≤ 0 := by
  have hterm : ∀ a ∈ s, (if p a ≤ 0 then 0 else p a * Real.log (q a / p a)) ≤ q a - p a := by
    intro a ha
    split_ifs with hle
    · have hp0 : p a = 0 := le_antisymm hle (hp_nn a ha)
      rw [hp0, sub_zero]
      exact hq_nn a ha
    · push Not at hle
      have hqpos := hpos a ha hle
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hle)
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hle)
      have hsimp : p a * (q a / p a - 1) = q a - p a := by
        field_simp [ne_of_gt hle]
      linarith
  have hsum_nat : ∑ a ∈ s, (if p a ≤ 0 then 0 else p a * Real.log (q a / p a)) ≤ 0 := by
    calc ∑ a ∈ s, (if p a ≤ 0 then 0 else p a * Real.log (q a / p a))
        ≤ ∑ a ∈ s, (q a - p a) := Finset.sum_le_sum hterm
      _ = ∑ a ∈ s, q a - ∑ a ∈ s, p a := by rw [Finset.sum_sub_distrib]
      _ ≤ 1 - 1 := by linarith
      _ = 0 := sub_self 1
  have hconv : ∑ a ∈ s, (if p a ≤ 0 then 0 else p a * Real.logb 2 (q a / p a)) =
      (∑ a ∈ s, (if p a ≤ 0 then 0 else p a * Real.log (q a / p a))) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · simp
    · rw [logb_two_eq]; ring
  rw [hconv]
  exact div_nonpos_of_nonpos_of_nonneg hsum_nat (le_of_lt log2_pos)

/-- Upper bound `H(μ) ≤ log₂(|μ.supp|)`. -/
lemma entropy_le_log2_card (μ : FinDist α) :
    entropy μ ≤ Real.logb 2 (μ.supp.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (μ.supp.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr μ.supp_nonempty)
  have hgibbs := gibbs_logb_le_zero (s := μ.supp) (p := μ.w)
    (q := fun _ => (μ.supp.card : ℝ)⁻¹)
    (fun a _ => μ.w_nonneg a)
    (fun _ _ => by positivity)
    μ.sum_w
    (by simp [mul_inv_cancel₀ (ne_of_gt hcard_pos)])
    (fun _ _ _ => inv_pos.mpr hcard_pos)
  have hdiff : entropy μ - Real.logb 2 (μ.supp.card : ℝ) =
      ∑ a ∈ μ.supp, (if μ.w a ≤ 0 then 0 else μ.w a * Real.logb 2 ((μ.supp.card : ℝ)⁻¹ / μ.w a)) := by
    calc entropy μ - Real.logb 2 (μ.supp.card : ℝ)
        = (∑ a ∈ μ.supp, negMulLog2 (μ.w a)) - (∑ a ∈ μ.supp, μ.w a) * Real.logb 2 (μ.supp.card : ℝ) := by
            rw [entropy, μ.sum_w, one_mul]
      _ = ∑ a ∈ μ.supp, (negMulLog2 (μ.w a) - μ.w a * Real.logb 2 (μ.supp.card : ℝ)) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      _ = ∑ a ∈ μ.supp, (if μ.w a ≤ 0 then 0 else μ.w a * Real.logb 2 ((μ.supp.card : ℝ)⁻¹ / μ.w a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            unfold negMulLog2
            split_ifs with hle
            · have h0 : μ.w a = 0 := le_antisymm hle (μ.w_nonneg a)
              simp [h0]
            · push Not at hle
              rw [Real.logb_div (inv_ne_zero (ne_of_gt hcard_pos)) (ne_of_gt hle), Real.logb_inv]
              ring
  linarith

lemma entropy_le_log2_card_of_subset (μ : FinDist α) {s : Finset α} (hs : μ.supp ⊆ s) :
    entropy μ ≤ Real.logb 2 (s.card : ℝ) := by
  have hpos : (0 : ℝ) < (μ.supp.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr μ.supp_nonempty)
  calc entropy μ ≤ Real.logb 2 (μ.supp.card : ℝ) := entropy_le_log2_card μ
    _ ≤ Real.logb 2 (s.card : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast Finset.card_le_card hs)

/-- Product entropy: `H(μ ⊗ ν) = H(μ) + H(ν)`. -/
lemma entropy_prod (μ : FinDist α) (ν : FinDist β) :
    entropy (μ.prod ν) = entropy μ + entropy ν := by
  unfold entropy FinDist.prod
  dsimp only
  rw [Finset.sum_product]
  have hinner : ∀ a ∈ μ.supp,
      ∑ b ∈ ν.supp, negMulLog2 (μ.w a * ν.w b) =
        negMulLog2 (μ.w a) + μ.w a * ∑ b ∈ ν.supp, negMulLog2 (ν.w b) := by
    intro a _
    by_cases ha : μ.w a ≤ 0
    · have ha0 : μ.w a = 0 := le_antisymm ha (μ.w_nonneg a)
      simp [ha0, negMulLog2_zero]
    · push Not at ha
      have hsum_split : ∑ b ∈ ν.supp, negMulLog2 (μ.w a * ν.w b) =
          ∑ b ∈ ν.supp, (negMulLog2 (μ.w a) * ν.w b + μ.w a * negMulLog2 (ν.w b)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : ν.w b ≤ 0
        · have hb0 : ν.w b = 0 := le_antisymm hb (ν.w_nonneg b)
          simp [hb0, negMulLog2_zero]
        · push Not at hb
          rw [negMulLog2_of_pos (mul_pos ha hb), negMulLog2_of_pos ha, negMulLog2_of_pos hb,
              Real.logb_mul (ne_of_gt ha) (ne_of_gt hb)]
          ring
      rw [hsum_split, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ν.sum_w, mul_one]
  calc ∑ a ∈ μ.supp, ∑ b ∈ ν.supp, negMulLog2 (μ.w a * ν.w b)
      = ∑ a ∈ μ.supp, (negMulLog2 (μ.w a) + μ.w a * ∑ b ∈ ν.supp, negMulLog2 (ν.w b)) :=
        Finset.sum_congr rfl hinner
    _ = (∑ a ∈ μ.supp, negMulLog2 (μ.w a)) + (∑ a ∈ μ.supp, μ.w a) * (∑ b ∈ ν.supp, negMulLog2 (ν.w b)) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∑ a ∈ μ.supp, negMulLog2 (μ.w a)) + ∑ b ∈ ν.supp, negMulLog2 (ν.w b) := by
        rw [μ.sum_w, one_mul]

/-- Entropy of a pushforward under an injective function is unchanged. -/
lemma entropy_map_of_injective (μ : FinDist α) {f : α → β} (hf : Function.Injective f) :
    entropy (μ.map f) = entropy μ := by
  unfold entropy FinDist.map
  dsimp only
  rw [Finset.sum_image (fun a₁ _ a₂ _ h => hf h)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hfilt : μ.supp.filter (fun x => f x = f a) = {a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => hf h, fun h => by subst h; exact ⟨ha, rfl⟩⟩
  rw [hfilt, Finset.sum_singleton]

/-- Conditional entropy `H(X | Y) = H(X, Y) - H(Y)`. -/
noncomputable def condEntropy (μ : FinDist (α × β)) : ℝ :=
  entropy μ - entropy (μ.map Prod.snd)

/-- Fiber decomposition: `H(X | Y) = ∑_b P_Y(b) H(X | Y = b)`. -/
lemma condEntropy_eq_sum_fiber (μ : FinDist (α × β)) :
    condEntropy μ =
      ∑ b ∈ (μ.map Prod.snd).supp,
        if hb : 0 < (μ.map Prod.snd).w b then
          (μ.map Prod.snd).w b * entropy (μ.fiber b hb)
        else 0 := by
  unfold condEntropy entropy
  set ν := μ.map Prod.snd
  have hfib : ∑ p ∈ μ.supp, negMulLog2 (μ.w p) =
      ∑ b ∈ ν.supp, ∑ p ∈ μ.supp.filter (fun p => p.2 = b), negMulLog2 (μ.w p) :=
    (Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := ν.supp)
      (fun p hp => Finset.mem_image_of_mem Prod.snd hp) _).symm
  rw [hfib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · have hsum_b : ∑ p ∈ μ.supp.filter (fun p => p.2 = b), μ.w p = ν.w b := rfl
    have hinj : Set.InjOn Prod.fst (μ.supp.filter (fun p => p.2 = b) : Set (α × β)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
    have hRHS : ν.w b * ∑ a ∈ (μ.fiber b hb).supp, negMulLog2 ((μ.fiber b hb).w a) =
        ∑ p ∈ μ.supp.filter (fun p => p.2 = b), ν.w b * negMulLog2 (μ.w p / ν.w b) := by
      simp only [FinDist.fiber]
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpeq : (p.1, b) = p := Prod.ext rfl (Finset.mem_filter.mp hp).2.symm
      rw [hpeq]
    rw [hRHS]
    have hsplit : ∑ p ∈ μ.supp.filter (fun p => p.2 = b), negMulLog2 (μ.w p) =
        ∑ p ∈ μ.supp.filter (fun p => p.2 = b),
          (ν.w b * negMulLog2 (μ.w p / ν.w b) - μ.w p * Real.logb 2 (ν.w b)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : μ.w p ≤ 0
      · have hp0 : μ.w p = 0 := le_antisymm hp (μ.w_nonneg p)
        simp [hp0, negMulLog2_zero]
      · push Not at hp
        rw [negMulLog2_of_pos hp, negMulLog2_of_pos (div_pos hp hb),
            Real.logb_div (ne_of_gt hp) (ne_of_gt hb)]
        field_simp [ne_of_gt hb]
        ring
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_b, negMulLog2_of_pos hb]
    ring
  · have hb0 : ν.w b = 0 := le_antisymm (not_lt.mp hb) (ν.w_nonneg b)
    have hzero : ∀ p ∈ μ.supp.filter (fun p => p.2 = b), μ.w p = 0 := by
      intro p hp
      have hle : μ.w p ≤ ∑ q ∈ μ.supp.filter (fun q => q.2 = b), μ.w q :=
        Finset.single_le_sum (fun q _ => μ.w_nonneg q) hp
      have hsum : ∑ q ∈ μ.supp.filter (fun q => q.2 = b), μ.w q = ν.w b := rfl
      linarith [μ.w_nonneg p]
    have hsum0 : ∑ p ∈ μ.supp.filter (fun p => p.2 = b), negMulLog2 (μ.w p) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hzero p hp, negMulLog2_zero]
    rw [hsum0, hb0, negMulLog2_zero, sub_self]

lemma condEntropy_nonneg (μ : FinDist (α × β)) : 0 ≤ condEntropy μ := by
  rw [condEntropy_eq_sum_fiber]
  apply Finset.sum_nonneg
  intro b _
  split_ifs with hb
  · exact mul_nonneg (le_of_lt hb) (entropy_nonneg _)
  · rfl

/-- Data processing for entropy: `H(f(X)) ≤ H(X)`. -/
lemma entropy_map_le (μ : FinDist α) (f : α → β) :
    entropy (μ.map f) ≤ entropy μ := by
  let ν : FinDist (α × β) := μ.map (fun a => (a, f a))
  have h1 : entropy ν = entropy μ :=
    entropy_map_of_injective μ (fun a₁ a₂ h => (Prod.mk.inj h).1)
  have h2 : entropy (ν.map Prod.snd) = entropy (μ.map f) := entropy_map_comp μ _ _
  have hnn := condEntropy_nonneg ν
  unfold condEntropy at hnn
  linarith

/-- Mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)`. -/
noncomputable def mutualInfo (μ : FinDist (α × β)) : ℝ :=
  entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd) - entropy μ

lemma mutualInfo_eq_sub_condEntropy (μ : FinDist (α × β)) :
    mutualInfo μ = entropy (μ.map Prod.fst) - condEntropy μ := by
  unfold mutualInfo condEntropy; ring

lemma mutualInfo_nonneg (μ : FinDist (α × β)) : 0 ≤ mutualInfo μ := by
  set μX := μ.map Prod.fst
  set μY := μ.map Prod.snd
  have hgibbs := gibbs_logb_le_zero (s := μ.supp) (p := μ.w)
    (q := fun p => μX.w p.1 * μY.w p.2)
    (fun p _ => μ.w_nonneg p)
    (fun p _ => mul_nonneg (μX.w_nonneg p.1) (μY.w_nonneg p.2))
    μ.sum_w
    (by
      have hsub : μ.supp ⊆ μX.supp ×ˢ μY.supp := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp,
          Finset.mem_image_of_mem Prod.snd hp⟩
      calc ∑ p ∈ μ.supp, μX.w p.1 * μY.w p.2
          ≤ ∑ p ∈ μX.supp ×ˢ μY.supp, μX.w p.1 * μY.w p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun p _ _ => mul_nonneg (μX.w_nonneg p.1) (μY.w_nonneg p.2))
        _ = (∑ a ∈ μX.supp, μX.w a) * (∑ b ∈ μY.supp, μY.w b) := by
            rw [Finset.sum_product, ← Finset.sum_mul_sum]
        _ = 1 := by rw [μX.sum_w, μY.sum_w, mul_one])
    (fun p hp hpos => by
      have h1 : μ.w p ≤ μX.w p.1 :=
        Finset.single_le_sum (fun q _ => μ.w_nonneg q) (Finset.mem_filter.mpr ⟨hp, rfl⟩)
      have h2 : μ.w p ≤ μY.w p.2 :=
        Finset.single_le_sum (fun q _ => μ.w_nonneg q) (Finset.mem_filter.mpr ⟨hp, rfl⟩)
      exact mul_pos (lt_of_lt_of_le hpos h1) (lt_of_lt_of_le hpos h2))
  have heq : -mutualInfo μ =
      ∑ p ∈ μ.supp, (if μ.w p ≤ 0 then 0 else μ.w p * Real.logb 2 ((μX.w p.1 * μY.w p.2) / μ.w p)) := by
    have hX : entropy μX = ∑ p ∈ μ.supp, (if μ.w p ≤ 0 then 0 else -μ.w p * Real.logb 2 (μX.w p.1)) := by
      unfold entropy
      rw [(Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem Prod.fst hp) _).symm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : μX.w a ≤ 0
      · have ha0 : μX.w a = 0 := le_antisymm ha (μX.w_nonneg a)
        rw [ha0, negMulLog2_zero]
        symm
        apply Finset.sum_eq_zero fun p hp => ?_
        have hsum : ∑ q ∈ μ.supp.filter (fun q => q.1 = a), μ.w q = μX.w a := rfl
        have hle : μ.w p ≤ μX.w a := hsum ▸ Finset.single_le_sum (fun q _ => μ.w_nonneg q) hp
        have hp0 : μ.w p = 0 := by linarith [μ.w_nonneg p]
        simp [hp0]
      · push Not at ha
        rw [negMulLog2_of_pos ha]
        have hinner : ∑ p ∈ μ.supp.filter (fun p => p.1 = a),
            (if μ.w p ≤ 0 then 0 else -μ.w p * Real.logb 2 (μX.w p.1)) =
            ∑ p ∈ μ.supp.filter (fun p => p.1 = a), (-μ.w p * Real.logb 2 (μX.w a)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
          split_ifs with hle
          · have hp0 : μ.w p = 0 := le_antisymm hle (μ.w_nonneg p); simp [hp0]
          · rfl
        rw [hinner, ← Finset.sum_mul, Finset.sum_neg_distrib]
        rfl
    have hY : entropy μY = ∑ p ∈ μ.supp, (if μ.w p ≤ 0 then 0 else -μ.w p * Real.logb 2 (μY.w p.2)) := by
      unfold entropy
      rw [(Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem Prod.snd hp) _).symm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : μY.w b ≤ 0
      · have hb0 : μY.w b = 0 := le_antisymm hb (μY.w_nonneg b)
        rw [hb0, negMulLog2_zero]
        symm
        apply Finset.sum_eq_zero fun p hp => ?_
        have hsum : ∑ q ∈ μ.supp.filter (fun q => q.2 = b), μ.w q = μY.w b := rfl
        have hle : μ.w p ≤ μY.w b := hsum ▸ Finset.single_le_sum (fun q _ => μ.w_nonneg q) hp
        have hp0 : μ.w p = 0 := by linarith [μ.w_nonneg p]
        simp [hp0]
      · push Not at hb
        rw [negMulLog2_of_pos hb]
        have hinner : ∑ p ∈ μ.supp.filter (fun p => p.2 = b),
            (if μ.w p ≤ 0 then 0 else -μ.w p * Real.logb 2 (μY.w p.2)) =
            ∑ p ∈ μ.supp.filter (fun p => p.2 = b), (-μ.w p * Real.logb 2 (μY.w b)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
          split_ifs with hle
          · have hp0 : μ.w p = 0 := le_antisymm hle (μ.w_nonneg p); simp [hp0]
          · rfl
        rw [hinner, ← Finset.sum_mul, Finset.sum_neg_distrib]
        rfl
    rw [mutualInfo, hX, hY]
    unfold entropy
    rw [neg_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    unfold negMulLog2
    split_ifs with hle
    · ring
    · push Not at hle
      have h1 : 0 < μX.w p.1 := lt_of_lt_of_le hle
        (Finset.single_le_sum (fun q _ => μ.w_nonneg q) (Finset.mem_filter.mpr ⟨hp, rfl⟩))
      have h2 : 0 < μY.w p.2 := lt_of_lt_of_le hle
        (Finset.single_le_sum (fun q _ => μ.w_nonneg q) (Finset.mem_filter.mpr ⟨hp, rfl⟩))
      rw [Real.logb_div (ne_of_gt (mul_pos h1 h2)) (ne_of_gt hle),
          Real.logb_mul (ne_of_gt h1) (ne_of_gt h2)]
      ring
  linarith

lemma condEntropy_le_entropy (μ : FinDist (α × β)) :
    condEntropy μ ≤ entropy (μ.map Prod.fst) := by
  have := mutualInfo_nonneg μ
  rw [mutualInfo_eq_sub_condEntropy] at this
  linarith

lemma entropy_le_add_marginals (μ : FinDist (α × β)) :
    entropy μ ≤ entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd) := by
  have := mutualInfo_nonneg μ
  unfold mutualInfo at this
  linarith

/-- Conditioning on a finer variable reduces conditional entropy: `H(X | Y, Z) ≤ H(X | Z)`. -/
lemma condEntropy_le_of_extra (μ : FinDist (α × β × γ)) :
    condEntropy (μ.map (fun t => (t.1, (t.2.1, t.2.2)))) ≤
    condEntropy (μ.map (fun t => (t.1, t.2.2))) := by
  let νZ := μ.map (fun t => t.2.2)
  let μXZ := μ.map (fun t => (t.1, t.2.2))
  let μYZ := μ.map (fun t => (t.2.1, t.2.2))
  let μXYZ := μ.map (fun t => ((t.1, t.2.1), t.2.2))
  have h1 : condEntropy (μ.map (fun t => (t.1, (t.2.1, t.2.2)))) =
      condEntropy μXYZ - condEntropy μYZ := by
    unfold condEntropy
    have he1 : entropy (μ.map (fun t => (t.1, (t.2.1, t.2.2)))) = entropy μXYZ := by
      have hcomp : entropy (μXYZ.map (fun p => (p.1.1, (p.1.2, p.2)))) =
          entropy (μ.map (fun t => (t.1, (t.2.1, t.2.2)))) := entropy_map_comp μ _ _
      rw [← hcomp]
      exact entropy_map_of_injective μXYZ (fun ⟨⟨a₁,b₁⟩,c₁⟩ ⟨⟨a₂,b₂⟩,c₂⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    have he2 : entropy ((μ.map (fun t => (t.1, (t.2.1, t.2.2)))).map Prod.snd) = entropy μYZ :=
      entropy_map_comp μ _ _
    have he3 : entropy (μXYZ.map Prod.snd) = entropy (μYZ.map Prod.snd) := by
      rw [entropy_map_comp, entropy_map_comp]; rfl
    linarith
  rw [h1, condEntropy_eq_sum_fiber μXYZ, condEntropy_eq_sum_fiber μYZ, condEntropy_eq_sum_fiber μXZ]
  have hsupp1 : (μXYZ.map Prod.snd).supp = νZ.supp := by
    ext z; simp only [μXYZ, νZ, FinDist.map, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hc⟩ => ⟨t, ht, hc⟩, fun ⟨t, ht, hc⟩ => ⟨_, ⟨t, ht, rfl⟩, hc⟩⟩
  have hsupp2 : (μYZ.map Prod.snd).supp = νZ.supp := by
    ext z; simp only [μYZ, νZ, FinDist.map, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hc⟩ => ⟨t, ht, hc⟩, fun ⟨t, ht, hc⟩ => ⟨_, ⟨t, ht, rfl⟩, hc⟩⟩
  have hsupp3 : (μXZ.map Prod.snd).supp = νZ.supp := by
    ext z; simp only [μXZ, νZ, FinDist.map, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hc⟩ => ⟨t, ht, hc⟩, fun ⟨t, ht, hc⟩ => ⟨_, ⟨t, ht, rfl⟩, hc⟩⟩
  rw [hsupp1, hsupp2, hsupp3, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have hw1 : (μXYZ.map Prod.snd).w z = νZ.w z := μ.map_comp_w _ _ z
  have hw2 : (μYZ.map Prod.snd).w z = νZ.w z := μ.map_comp_w _ _ z
  have hw3 : (μXZ.map Prod.snd).w z = νZ.w z := μ.map_comp_w _ _ z
  split_ifs with hz1 hz2 hz3
  · have hz : 0 < νZ.w z := hw1 ▸ hz1
    have hgoal : entropy (μXYZ.fiber z hz1) - entropy (μYZ.fiber z hz2) ≤
        entropy (μXZ.fiber z hz3) := by
      have hsub := entropy_le_add_marginals (μXYZ.fiber z hz1)
      have hm1 : entropy ((μXYZ.fiber z hz1).map Prod.fst) = entropy (μXZ.fiber z hz3) := by
        refine entropy_congr fun a => ?_
        have hL0 : ((μXYZ.fiber z hz1).map Prod.fst).w a =
            (∑ p ∈ ((μXYZ.supp.filter (fun q => q.2 = z)).image Prod.fst).filter (fun p => p.1 = a),
              μXYZ.w (p, z)) / (μXYZ.map Prod.snd).w z := by
          simp only [FinDist.map, FinDist.fiber, ← Finset.sum_div]
          congr 1
          exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
        have hR0 : (μXZ.fiber z hz3).w a = μXZ.w (a, z) / (μXZ.map Prod.snd).w z := rfl
        rw [hL0, hR0, hw1, hw3]
        congr 1
        have hstep : ∀ p : α × β, μXYZ.w (p, z) =
            ∑ t ∈ μ.supp, if ((t.1, t.2.1), t.2.2) = (p, z) then μ.w t else 0 :=
          fun p => by
            simp only [μXYZ, FinDist.map, Finset.sum_filter]
            exact Finset.sum_congr rfl fun t _ => by by_cases h : ((t.1, t.2.1), t.2.2) = (p, z) <;> simp [h]
        have hL : ∑ p ∈ ((μXYZ.supp.filter (fun q => q.2 = z)).image Prod.fst).filter (fun p => p.1 = a),
            μXYZ.w (p, z) = ∑ t ∈ μ.supp, if t.1 = a ∧ t.2.2 = z then μ.w t else 0 := by
          trans ∑ p ∈ ((μXYZ.supp.filter (fun q => q.2 = z)).image Prod.fst).filter (fun p => p.1 = a),
              ∑ t ∈ μ.supp, if ((t.1, t.2.1), t.2.2) = (p, z) then μ.w t else 0
          · exact Finset.sum_congr (by ext p; simp) (fun p _ => hstep p)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t ht => ?_
            by_cases htz : t.1 = a ∧ t.2.2 = z
            · rw [ite_eq_left htz]
              have hmem : (t.1, t.2.1) ∈ ((μXYZ.supp.filter (fun q => q.2 = z)).image Prod.fst).filter (fun p => p.1 = a) := by
                simp only [Finset.mem_filter, Finset.mem_image, μXYZ, FinDist.map]
                exact ⟨⟨((t.1, t.2.1), t.2.2), ⟨⟨t, ht, rfl⟩, htz.2⟩, rfl⟩, htz.1⟩
              rw [Finset.sum_eq_single (t.1, t.2.1)]
              · simp [htz.2]
              · intro p _ hne
                have : ¬ (((t.1, t.2.1), t.2.2) = (p, z)) := fun heq => hne (Prod.mk.inj heq).1.symm
                simp [this]
              · intro hnot; exact (hnot hmem).elim
            · rw [ite_eq_right htz]
              apply Finset.sum_eq_zero
              intro p hp
              have hpa : p.1 = a := (Finset.mem_filter.mp hp).2
              have : ¬ (((t.1, t.2.1), t.2.2) = (p, z)) := by
                rintro heq
                have h1 := Prod.mk.inj heq
                have h2 := Prod.mk.inj h1.1
                exact htz ⟨h2.1.trans hpa, h1.2⟩
              simp [this]
        have hR : μXZ.w (a, z) = ∑ t ∈ μ.supp, if t.1 = a ∧ t.2.2 = z then μ.w t else 0 := by
          simp only [μXZ, FinDist.map, Finset.sum_filter, Prod.mk.injEq]
        exact hL.trans hR.symm
      have hm2 : entropy ((μXYZ.fiber z hz1).map Prod.snd) = entropy (μYZ.fiber z hz2) := by
        refine entropy_congr fun b => ?_
        have hL0 : ((μXYZ.fiber z hz1).map Prod.snd).w b =
            (∑ p ∈ ((μXYZ.supp.filter (fun q => q.2 = z)).image Prod.fst).filter (fun p => p.2 = b),
              μXYZ.w (p, z)) / (μXYZ.map Prod.snd).w z := by
          simp only [FinDist.map, FinDist.fiber, ← Finset.sum_div]
          congr 1
          exact Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)
        have hR0 : (μYZ.fiber z hz2).w b = μYZ.w (b, z) / (μYZ.map Prod.snd).w z := rfl
        rw [hL0, hR0, hw1, hw2]
        congr 1
        have hstep : ∀ p : α × β, μXYZ.w (p, z) =
            ∑ t ∈ μ.supp, if ((t.1, t.2.1), t.2.2) = (p, z) then μ.w t else 0 :=
          fun p => by
            simp only [μXYZ, FinDist.map, Finset.sum_filter]
            exact Finset.sum_congr rfl fun t _ => by by_cases h : ((t.1, t.2.1), t.2.2) = (p, z) <;> simp [h]
        have hL : ∑ p ∈ ((μXYZ.supp.filter (fun q => q.2 = z)).image Prod.fst).filter (fun p => p.2 = b),
            μXYZ.w (p, z) = ∑ t ∈ μ.supp, if t.2.1 = b ∧ t.2.2 = z then μ.w t else 0 := by
          trans ∑ p ∈ ((μXYZ.supp.filter (fun q => q.2 = z)).image Prod.fst).filter (fun p => p.2 = b),
              ∑ t ∈ μ.supp, if ((t.1, t.2.1), t.2.2) = (p, z) then μ.w t else 0
          · exact Finset.sum_congr (by ext p; simp) (fun p _ => hstep p)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t ht => ?_
            by_cases htz : t.2.1 = b ∧ t.2.2 = z
            · rw [ite_eq_left htz]
              have hmem : (t.1, t.2.1) ∈ ((μXYZ.supp.filter (fun q => q.2 = z)).image Prod.fst).filter (fun p => p.2 = b) := by
                simp only [Finset.mem_filter, Finset.mem_image, μXYZ, FinDist.map]
                exact ⟨⟨((t.1, t.2.1), t.2.2), ⟨⟨t, ht, rfl⟩, htz.2⟩, rfl⟩, htz.1⟩
              rw [Finset.sum_eq_single (t.1, t.2.1)]
              · simp [htz.2]
              · intro p _ hne
                have : ¬ (((t.1, t.2.1), t.2.2) = (p, z)) := fun heq => hne (Prod.mk.inj heq).1.symm
                simp [this]
              · intro hnot; exact (hnot hmem).elim
            · rw [ite_eq_right htz]
              apply Finset.sum_eq_zero
              intro p hp
              have hpb : p.2 = b := (Finset.mem_filter.mp hp).2
              have : ¬ (((t.1, t.2.1), t.2.2) = (p, z)) := by
                rintro heq
                have h1 := Prod.mk.inj heq
                have h2 := Prod.mk.inj h1.1
                exact htz ⟨h2.2.trans hpb, h1.2⟩
              simp [this]
        have hR : μYZ.w (b, z) = ∑ t ∈ μ.supp, if t.2.1 = b ∧ t.2.2 = z then μ.w t else 0 := by
          simp only [μYZ, FinDist.map, Finset.sum_filter, Prod.mk.injEq]
        exact hL.trans hR.symm
      linarith
    have hmul := mul_le_mul_of_nonneg_left hgoal (le_of_lt hz)
    have h1' : (μXYZ.map Prod.snd).w z * entropy (μXYZ.fiber z hz1) = νZ.w z * entropy (μXYZ.fiber z hz1) :=
      congrArg (· * _) hw1
    have h2' : (μYZ.map Prod.snd).w z * entropy (μYZ.fiber z hz2) = νZ.w z * entropy (μYZ.fiber z hz2) :=
      congrArg (· * _) hw2
    have h3' : (μXZ.map Prod.snd).w z * entropy (μXZ.fiber z hz3) = νZ.w z * entropy (μXZ.fiber z hz3) :=
      congrArg (· * _) hw3
    linarith
  all_goals linarith [hw1, hw2, hw3]

/-- Conditional mutual information `I(X; Y | Z) = H(X | Z) + H(Y | Z) - H(X, Y | Z)`. -/
noncomputable def condMutualInfo (μ : FinDist (α × β × γ)) : ℝ :=
  condEntropy (μ.map (fun t => (t.1, t.2.2))) +
  condEntropy (μ.map (fun t => (t.2.1, t.2.2))) -
  condEntropy (μ.map (fun t => ((t.1, t.2.1), t.2.2)))

lemma condMutualInfo_nonneg (μ : FinDist (α × β × γ)) : 0 ≤ condMutualInfo μ := by
  have h := condEntropy_le_of_extra μ
  unfold condMutualInfo
  have hchain : condEntropy (μ.map (fun t => ((t.1, t.2.1), t.2.2))) -
      condEntropy (μ.map (fun t => (t.2.1, t.2.2))) =
      condEntropy (μ.map (fun t => (t.1, (t.2.1, t.2.2)))) := by
    unfold condEntropy
    have he1 : entropy (μ.map (fun t => (t.1, (t.2.1, t.2.2)))) =
        entropy (μ.map (fun t => ((t.1, t.2.1), t.2.2))) := by
      have hcomp : entropy ((μ.map (fun t => ((t.1, t.2.1), t.2.2))).map (fun p => (p.1.1, (p.1.2, p.2)))) =
          entropy (μ.map (fun t => (t.1, (t.2.1, t.2.2)))) := entropy_map_comp μ _ _
      rw [← hcomp]
      exact entropy_map_of_injective _ (fun ⟨⟨a₁,b₁⟩,c₁⟩ ⟨⟨a₂,b₂⟩,c₂⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    have he2 : entropy ((μ.map (fun t => (t.1, (t.2.1, t.2.2)))).map Prod.snd) =
        entropy (μ.map (fun t => (t.2.1, t.2.2))) := entropy_map_comp μ _ _
    have he3 : entropy ((μ.map (fun t => ((t.1, t.2.1), t.2.2))).map Prod.snd) =
        entropy ((μ.map (fun t => (t.2.1, t.2.2))).map Prod.snd) := by
      rw [entropy_map_comp, entropy_map_comp]; rfl
    linarith
  linarith

/-- **Identity (3.5)**: Four-way mutual information decomposition for `U = f(X), V = g(Y)`. -/
lemma mutualInfo_four_way (μ : FinDist (α × β)) (f : α → γ) (g : β → δ) :
    mutualInfo μ =
      mutualInfo (μ.map (fun p => (f p.1, g p.2))) +
      condMutualInfo (μ.map (fun p => (p.1, g p.2, f p.1))) +
      condMutualInfo (μ.map (fun p => (f p.1, p.2, g p.2))) +
      condMutualInfo (μ.map (fun p => (p.1, p.2, (f p.1, g p.2)))) := by
  unfold mutualInfo condMutualInfo condEntropy
  have hXf : entropy (μ.map (fun p => (p.1, f p.1))) = entropy (μ.map Prod.fst) := by
    have hcomp : entropy ((μ.map Prod.fst).map (fun a => (a, f a))) =
        entropy (μ.map (fun p => (p.1, f p.1))) := entropy_map_comp μ _ _
    rw [← hcomp]
    exact entropy_map_of_injective _ (fun a₁ a₂ h => (Prod.mk.inj h).1)
  have hYg : entropy (μ.map (fun p => (p.2, g p.2))) = entropy (μ.map Prod.snd) := by
    have hcomp : entropy ((μ.map Prod.snd).map (fun b => (b, g b))) =
        entropy (μ.map (fun p => (p.2, g p.2))) := entropy_map_comp μ _ _
    rw [← hcomp]
    exact entropy_map_of_injective _ (fun b₁ b₂ h => (Prod.mk.inj h).1)
  have hXYfg : entropy (μ.map (fun p => ((p.1, p.2), (f p.1, g p.2)))) = entropy μ :=
    entropy_map_of_injective μ (fun p₁ p₂ h => (Prod.mk.inj h).1)
  have hXgf : entropy (μ.map (fun p => ((p.1, g p.2), f p.1))) =
      entropy (μ.map (fun p => (p.1, (f p.1, g p.2)))) := by
    have hcomp : entropy ((μ.map (fun p => (p.1, (f p.1, g p.2)))).map (fun q => ((q.1, q.2.2), q.2.1))) =
        entropy (μ.map (fun p => ((p.1, g p.2), f p.1))) := entropy_map_comp μ _ _
    rw [← hcomp]
    exact entropy_map_of_injective _ (fun ⟨a₁,c₁,d₁⟩ ⟨a₂,c₂,d₂⟩ h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2))
  have hYfg : entropy (μ.map (fun p => ((f p.1, p.2), g p.2))) =
      entropy (μ.map (fun p => (p.2, (f p.1, g p.2)))) := by
    have hcomp : entropy ((μ.map (fun p => (p.2, (f p.1, g p.2)))).map (fun q => ((q.2.1, q.1), q.2.2))) =
        entropy (μ.map (fun p => ((f p.1, p.2), g p.2))) := entropy_map_comp μ _ _
    rw [← hcomp]
    exact entropy_map_of_injective _ (fun ⟨b₁,c₁,d₁⟩ ⟨b₂,c₂,d₂⟩ h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.2 (Prod.ext h.1.1 h.2))
  have hgf : entropy (μ.map (fun p => (g p.2, f p.1))) =
      entropy (μ.map (fun p => (f p.1, g p.2))) := by
    have hcomp : entropy ((μ.map (fun p => (f p.1, g p.2))).map Prod.swap) =
        entropy (μ.map (fun p => (g p.2, f p.1))) := entropy_map_comp μ _ _
    rw [← hcomp]
    exact entropy_map_of_injective _ Prod.swap_injective
  simp only [entropy_map_comp]
  change entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd) - entropy μ =
    (entropy (μ.map (fun p => f p.1)) + entropy (μ.map (fun p => g p.2)) -
      entropy (μ.map (fun p => (f p.1, g p.2)))) +
    ((entropy (μ.map (fun p => (p.1, f p.1))) - entropy (μ.map (fun p => f p.1))) +
     (entropy (μ.map (fun p => (g p.2, f p.1))) - entropy (μ.map (fun p => f p.1))) -
     (entropy (μ.map (fun p => ((p.1, g p.2), f p.1))) - entropy (μ.map (fun p => f p.1)))) +
    ((entropy (μ.map (fun p => (f p.1, g p.2))) - entropy (μ.map (fun p => g p.2))) +
     (entropy (μ.map (fun p => (p.2, g p.2))) - entropy (μ.map (fun p => g p.2))) -
     (entropy (μ.map (fun p => ((f p.1, p.2), g p.2))) - entropy (μ.map (fun p => g p.2)))) +
    ((entropy (μ.map (fun p => (p.1, (f p.1, g p.2)))) - entropy (μ.map (fun p => (f p.1, g p.2)))) +
     (entropy (μ.map (fun p => (p.2, (f p.1, g p.2)))) - entropy (μ.map (fun p => (f p.1, g p.2)))) -
     (entropy (μ.map (fun p => ((p.1, p.2), (f p.1, g p.2)))) - entropy (μ.map (fun p => (f p.1, g p.2)))))
  rw [hXf, hYg, hXYfg, hXgf, hYfg, hgf]
  ring

end EntropyAndInfo

section KLAndPinsker

variable {α β : Type*}

/-- Base-2 KL divergence `D_KL(μ ‖ ν) = ∑_a μ(a) log₂(μ(a) / ν(a))`. -/
noncomputable def klDiv (μ ν : FinDist α) : ℝ :=
  ∑ a ∈ μ.supp, if μ.w a ≤ 0 then 0 else μ.w a * Real.logb 2 (μ.w a / ν.w a)

/-- Total variation distance `TV(μ, ν) = (1/2) ∑_a |μ(a) - ν(a)|`. -/
noncomputable def tvDist (μ ν : FinDist α) : ℝ :=
  (1 / 2) * ∑ a ∈ μ.supp ∪ ν.supp, |μ.w a - ν.w a|

lemma tvDist_nonneg (μ ν : FinDist α) : 0 ≤ tvDist μ ν :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma tvDist_symm (μ ν : FinDist α) : tvDist μ ν = tvDist ν μ := by
  unfold tvDist
  rw [Finset.union_comm]
  congr 1
  exact Finset.sum_congr rfl fun a _ => abs_sub_comm _ _

lemma tvDist_eq_sum_of_superset (μ ν : FinDist α) {s : Finset α}
    (hs : μ.supp ∪ ν.supp ⊆ s) :
    tvDist μ ν = (1 / 2) * ∑ a ∈ s, |μ.w a - ν.w a| := by
  unfold tvDist
  congr 1
  exact Finset.sum_subset hs (fun a _ ha => by
    rw [Finset.mem_union, not_or] at ha
    rw [μ.w_zero_of_not_mem a ha.1, ν.w_zero_of_not_mem a ha.2, sub_self, abs_zero])

lemma tvDist_triangle (μ ν π : FinDist α) :
    tvDist μ π ≤ tvDist μ ν + tvDist ν π := by
  let s := μ.supp ∪ ν.supp ∪ π.supp
  have h1 : μ.supp ∪ π.supp ⊆ s := Finset.union_subset
    (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) Finset.subset_union_right
  have h2 : μ.supp ∪ ν.supp ⊆ s := Finset.subset_union_left
  have h3 : ν.supp ∪ π.supp ⊆ s := Finset.union_subset
    (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) Finset.subset_union_right
  rw [tvDist_eq_sum_of_superset μ π h1, tvDist_eq_sum_of_superset μ ν h2,
      tvDist_eq_sum_of_superset ν π h3, ← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun a _ => abs_sub_le (μ.w a) (ν.w a) (π.w a)

/-- `TV(μ, ν) ≥ |μ(P) - ν(P)|` for any event `P`. -/
lemma abs_prob_sub_le_tvDist (μ ν : FinDist α) (P : α → Prop) :
    |μ.prob P - ν.prob P| ≤ tvDist μ ν := by
  let s := μ.supp ∪ ν.supp
  have hPμ : μ.prob P = ∑ a ∈ s, if P a then μ.w a else 0 := by
    rw [μ.prob_eq_sum_of_superset P (Finset.subset_union_left (s₂ := ν.supp)), Finset.sum_filter]
  have hPν : ν.prob P = ∑ a ∈ s, if P a then ν.w a else 0 := by
    rw [ν.prob_eq_sum_of_superset P (Finset.subset_union_right (s₁ := μ.supp)), Finset.sum_filter]
  have hNμ : μ.prob (fun a => ¬ P a) = ∑ a ∈ s, if ¬ P a then μ.w a else 0 := by
    rw [μ.prob_eq_sum_of_superset (fun a => ¬ P a) (Finset.subset_union_left (s₂ := ν.supp)),
        Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : P a <;> simp [h]
  have hNν : ν.prob (fun a => ¬ P a) = ∑ a ∈ s, if ¬ P a then ν.w a else 0 := by
    rw [ν.prob_eq_sum_of_superset (fun a => ¬ P a) (Finset.subset_union_right (s₁ := μ.supp)),
        Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : P a <;> simp [h]
  have hcompl : μ.prob (fun a => ¬ P a) - ν.prob (fun a => ¬ P a) = -(μ.prob P - ν.prob P) := by
    linarith [μ.prob_add_prob_not P, ν.prob_add_prob_not P]
  have h1 : |μ.prob P - ν.prob P| ≤ ∑ a ∈ s, if P a then |μ.w a - ν.w a| else 0 := by
    rw [hPμ, hPν, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
    by_cases h : P a <;> simp [h]
  have h2 : |μ.prob P - ν.prob P| ≤ ∑ a ∈ s, if ¬ P a then |μ.w a - ν.w a| else 0 := by
    rw [← abs_neg, ← hcompl, hNμ, hNν, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
    by_cases h : P a <;> simp [h]
  have hsum : (∑ a ∈ s, if P a then |μ.w a - ν.w a| else 0) +
      (∑ a ∈ s, if ¬ P a then |μ.w a - ν.w a| else 0) = ∑ a ∈ s, |μ.w a - ν.w a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : P a <;> simp [h]
  unfold tvDist
  linarith

lemma tvDist_eq_prob_sub_max (μ ν : FinDist α) :
    tvDist μ ν = μ.prob (fun a => ν.w a ≤ μ.w a) - ν.prob (fun a => ν.w a ≤ μ.w a) := by
  let s := μ.supp ∪ ν.supp
  let P : α → Prop := fun a => ν.w a ≤ μ.w a
  have hPμ : μ.prob P = ∑ a ∈ s, if P a then μ.w a else 0 := by
    rw [μ.prob_eq_sum_of_superset P (Finset.subset_union_left (s₂ := ν.supp)), Finset.sum_filter]
  have hPν : ν.prob P = ∑ a ∈ s, if P a then ν.w a else 0 := by
    rw [ν.prob_eq_sum_of_superset P (Finset.subset_union_right (s₁ := μ.supp)), Finset.sum_filter]
  have hNμ : μ.prob (fun a => ¬ P a) = ∑ a ∈ s, if ¬ P a then μ.w a else 0 := by
    rw [μ.prob_eq_sum_of_superset (fun a => ¬ P a) (Finset.subset_union_left (s₂ := ν.supp)),
        Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : P a <;> simp [h]
  have hNν : ν.prob (fun a => ¬ P a) = ∑ a ∈ s, if ¬ P a then ν.w a else 0 := by
    rw [ν.prob_eq_sum_of_superset (fun a => ¬ P a) (Finset.subset_union_right (s₁ := μ.supp)),
        Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : P a <;> simp [h]
  have hpos : (∑ a ∈ s, if P a then |μ.w a - ν.w a| else 0) = μ.prob P - ν.prob P := by
    rw [hPμ, hPν, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : P a
    · simp only [h, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [h]
  have hneg : (∑ a ∈ s, if ¬ P a then |μ.w a - ν.w a| else 0) =
      ν.prob (fun a => ¬ P a) - μ.prob (fun a => ¬ P a) := by
    rw [hNμ, hNν, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : P a
    · simp [h]
    · have hlt : μ.w a < ν.w a := not_le.mp h
      simp only [h, not_false_eq_true, ↓reduceIte, abs_of_neg (sub_neg.mpr hlt)]
      ring
  have hcompl : ν.prob (fun a => ¬ P a) - μ.prob (fun a => ¬ P a) = μ.prob P - ν.prob P := by
    linarith [μ.prob_add_prob_not P, ν.prob_add_prob_not P]
  have hsum : (∑ a ∈ s, if P a then |μ.w a - ν.w a| else 0) +
      (∑ a ∈ s, if ¬ P a then |μ.w a - ν.w a| else 0) = ∑ a ∈ s, |μ.w a - ν.w a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : P a <;> simp [h]
  unfold tvDist
  rw [← hsum, hpos, hneg, hcompl]
  ring

/-- Log-sum inequality for a single nonnegative block. -/
lemma log_sum_ineq {s : Finset α} {p q : α → ℝ}
    (hp_nn : ∀ a ∈ s, 0 ≤ p a) (hq_nn : ∀ a ∈ s, 0 ≤ q a)
    (habs : ∀ a ∈ s, 0 < p a → 0 < q a) :
    (if ∑ a ∈ s, p a ≤ 0 then 0 else (∑ a ∈ s, p a) * Real.logb 2 ((∑ a ∈ s, p a) / (∑ a ∈ s, q a))) ≤
    ∑ a ∈ s, (if p a ≤ 0 then 0 else p a * Real.logb 2 (p a / q a)) := by
  set P := ∑ a ∈ s, p a
  set Q := ∑ a ∈ s, q a
  by_cases hP : P ≤ 0
  · simp only [ite_eq_left hP]
    have hzero : ∀ a ∈ s, p a = 0 := fun a ha =>
      le_antisymm (le_trans (Finset.single_le_sum hp_nn ha) hP) (hp_nn a ha)
    have : ∑ a ∈ s, (if p a ≤ 0 then 0 else p a * Real.logb 2 (p a / q a)) = 0 :=
      Finset.sum_eq_zero fun a ha => by simp [hzero a ha]
    linarith
  · push Not at hP
    simp only [ite_eq_right (not_le.mpr hP)]
    have hQ : 0 < Q := by
      obtain ⟨a, ha, hpa⟩ : ∃ a ∈ s, 0 < p a := by
        by_contra hall
        push Not at hall
        have hle : P ≤ 0 := Finset.sum_nonpos hall
        linarith
      exact lt_of_lt_of_le (habs a ha hpa) (Finset.single_le_sum hq_nn ha)
    have hgibbs := gibbs_logb_le_zero (s := s) (p := fun a => p a / P) (q := fun a => q a / Q)
      (fun a ha => div_nonneg (hp_nn a ha) (le_of_lt hP))
      (fun a ha => div_nonneg (hq_nn a ha) (le_of_lt hQ))
      (by rw [← Finset.sum_div, div_self (ne_of_gt hP)])
      (by rw [← Finset.sum_div, div_self (ne_of_gt hQ)])
      (fun a ha hpa => div_pos (habs a ha (by
        by_contra hle; push Not at hle
        have := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hP); linarith)) hQ)
    have hmul := mul_le_mul_of_nonneg_left hgibbs (le_of_lt hP)
    rw [mul_zero, Finset.mul_sum] at hmul
    have hrew : ∑ a ∈ s, P * (if p a / P ≤ 0 then 0 else (p a / P) * Real.logb 2 ((q a / Q) / (p a / P))) =
        P * Real.logb 2 (P / Q) - ∑ a ∈ s, (if p a ≤ 0 then 0 else p a * Real.logb 2 (p a / q a)) := by
      have h1 : P * Real.logb 2 (P / Q) =
          ∑ a ∈ s, (if p a ≤ 0 then 0 else p a * Real.logb 2 (P / Q)) := by
        have hPeq : P = ∑ a ∈ s, (if p a ≤ 0 then 0 else p a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          split_ifs with hle
          · exact le_antisymm hle (hp_nn a ha)
          · rfl
        calc P * Real.logb 2 (P / Q)
            = (∑ a ∈ s, (if p a ≤ 0 then 0 else p a)) * Real.logb 2 (P / Q) := by rw [← hPeq]
          _ = ∑ a ∈ s, (if p a ≤ 0 then 0 else p a) * Real.logb 2 (P / Q) := Finset.sum_mul _ _ _
          _ = ∑ a ∈ s, (if p a ≤ 0 then 0 else p a * Real.logb 2 (P / Q)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              split_ifs <;> simp
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      by_cases hpa : p a ≤ 0
      · have hpa0 : p a = 0 := le_antisymm hpa (hp_nn a ha)
        simp [hpa0]
      · push Not at hpa
        have hqa := habs a ha hpa
        have hdiv_pos : 0 < p a / P := div_pos hpa hP
        simp only [ite_eq_right (not_le.mpr hdiv_pos), ite_eq_right (not_le.mpr hpa)]
        have harg : (q a / Q) / (p a / P) = (P / Q) / (p a / q a) := by
          field_simp [ne_of_gt hP, ne_of_gt hQ, ne_of_gt hpa, ne_of_gt hqa]
        rw [harg, Real.logb_div (ne_of_gt (div_pos hP hQ)) (ne_of_gt (div_pos hpa hqa))]
        field_simp [ne_of_gt hP]
    linarith

/-- KL data processing inequality for any event indicator `P`. -/
lemma klDiv_binary_data_processing (μ ν : FinDist α) (P : α → Prop)
    (habs : ∀ a ∈ μ.supp, 0 < μ.w a → 0 < ν.w a) :
    (if μ.prob P ≤ 0 then 0 else μ.prob P * Real.logb 2 (μ.prob P / ν.prob P)) +
    (if μ.prob (fun a => ¬ P a) ≤ 0 then 0
      else μ.prob (fun a => ¬ P a) * Real.logb 2 (μ.prob (fun a => ¬ P a) / ν.prob (fun a => ¬ P a))) ≤
    klDiv μ ν := by
  have h1 := log_sum_ineq (s := μ.supp.filter P) (p := μ.w) (q := ν.w)
    (fun a _ => μ.w_nonneg a) (fun a _ => ν.w_nonneg a)
    (fun a ha => habs a (Finset.mem_filter.mp ha).1)
  have h2 := log_sum_ineq (s := μ.supp.filter (fun a => ¬ P a)) (p := μ.w) (q := ν.w)
    (fun a _ => μ.w_nonneg a) (fun a _ => ν.w_nonneg a)
    (fun a ha => habs a (Finset.mem_filter.mp ha).1)
  have hle_filter : ∀ (Q : α → Prop), ∑ a ∈ μ.supp.filter Q, ν.w a ≤ ν.prob Q := fun Q => by
    rw [ν.prob_eq_sum_of_superset Q (Finset.subset_union_right (s₁ := μ.supp))]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun a ha => by
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_union_left _ ha.1, ha.2⟩)
      (fun a _ _ => ν.w_nonneg a)
  have hstep : ∀ (Q : α → Prop),
      (if μ.prob Q ≤ 0 then 0 else μ.prob Q * Real.logb 2 (μ.prob Q / ν.prob Q)) ≤
      (if ∑ a ∈ μ.supp.filter Q, μ.w a ≤ 0 then 0
        else (∑ a ∈ μ.supp.filter Q, μ.w a) *
          Real.logb 2 ((∑ a ∈ μ.supp.filter Q, μ.w a) / (∑ a ∈ μ.supp.filter Q, ν.w a))) := fun Q => by
    have hprobQ : μ.prob Q = ∑ a ∈ μ.supp.filter Q, μ.w a := rfl
    rw [hprobQ]
    split_ifs with h0
    · rfl
    · push Not at h0
      have hqpos : 0 < ∑ a ∈ μ.supp.filter Q, ν.w a := by
        obtain ⟨a, ha, hpa⟩ : ∃ a ∈ μ.supp.filter Q, 0 < μ.w a := by
          by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
        exact lt_of_lt_of_le (habs a (Finset.mem_filter.mp ha).1 hpa)
          (Finset.single_le_sum (fun x _ => ν.w_nonneg x) ha)
      have hνpos : 0 < ν.prob Q := lt_of_lt_of_le hqpos (hle_filter Q)
      apply mul_le_mul_of_nonneg_left _ (le_of_lt h0)
      exact Real.logb_le_logb_of_le (by norm_num) (div_pos h0 hνpos)
        (div_le_div_of_nonneg_left (le_of_lt h0) hqpos (hle_filter Q))
  have hblock : ∀ (Q : α → Prop),
      (if μ.prob Q ≤ 0 then 0 else μ.prob Q * Real.logb 2 (μ.prob Q / ν.prob Q)) ≤
      ∑ a ∈ μ.supp, if Q a then (if μ.w a ≤ 0 then 0 else μ.w a * Real.logb 2 (μ.w a / ν.w a)) else 0 := fun Q => by
    have hlog := log_sum_ineq (s := μ.supp.filter Q) (p := μ.w) (q := ν.w)
      (fun a _ => μ.w_nonneg a) (fun a _ => ν.w_nonneg a)
      (fun a ha => habs a (Finset.mem_filter.mp ha).1)
    have hle := le_trans (hstep Q) hlog
    rwa [Finset.sum_filter] at hle
  have hsum_kl :
      (∑ a ∈ μ.supp, if P a then (if μ.w a ≤ 0 then 0 else μ.w a * Real.logb 2 (μ.w a / ν.w a)) else 0) +
      (∑ a ∈ μ.supp, if ¬ P a then (if μ.w a ≤ 0 then 0 else μ.w a * Real.logb 2 (μ.w a / ν.w a)) else 0) =
      klDiv μ ν := by
    unfold klDiv
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : P a <;> simp [h]
  have hb1 := hblock P
  have hb2 : (if μ.prob (fun a => ¬ P a) ≤ 0 then 0
        else μ.prob (fun a => ¬ P a) * Real.logb 2 (μ.prob (fun a => ¬ P a) / ν.prob (fun a => ¬ P a))) ≤
      ∑ a ∈ μ.supp, if ¬ P a then (if μ.w a ≤ 0 then 0 else μ.w a * Real.logb 2 (μ.w a / ν.w a)) else 0 := by
    refine le_trans (hblock (fun a => ¬ P a)) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun a _ => by by_cases h : P a <;> simp [h]
  linarith

lemma klDiv_nonneg (μ ν : FinDist α) (habs : ∀ a ∈ μ.supp, 0 < μ.w a → 0 < ν.w a) :
    0 ≤ klDiv μ ν := by
  have hgibbs := gibbs_logb_le_zero (s := μ.supp) (p := μ.w) (q := ν.w)
    (fun a _ => μ.w_nonneg a) (fun a _ => ν.w_nonneg a) μ.sum_w
    (le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun a _ _ => ν.w_nonneg a)) (le_of_eq (ν.sum_w_of_superset Finset.subset_union_right)))
    habs
  have heq : -klDiv μ ν = ∑ a ∈ μ.supp, if μ.w a ≤ 0 then 0 else μ.w a * Real.logb 2 (ν.w a / μ.w a) := by
    unfold klDiv
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with hle
    · simp
    · rw [← mul_neg, ← Real.logb_inv, inv_div]
  linarith

/-- **Pinsker's Inequality in bits**: `2 * TV(μ, ν)^2 ≤ D_KL(μ ‖ ν)`. -/
theorem two_mul_tvDist_sq_le_klDiv (μ ν : FinDist α)
    (habs : ∀ a ∈ μ.supp, 0 < μ.w a → 0 < ν.w a) :
    2 * (tvDist μ ν) ^ 2 ≤ klDiv μ ν := by
  let P : α → Prop := fun a => ν.w a ≤ μ.w a
  have htv := tvDist_eq_prob_sub_max μ ν
  set p := μ.prob P
  set q := ν.prob P
  have hp0 : 0 ≤ p := μ.prob_nonneg P
  have hp1 : p ≤ 1 := μ.prob_le_one P
  have hq0 : 0 ≤ q := ν.prob_nonneg P
  have hq1 : q ≤ 1 := ν.prob_le_one P
  have hdp := klDiv_binary_data_processing μ ν P habs
  have hcp : μ.prob (fun a => ¬ P a) = 1 - p := by linarith [μ.prob_add_prob_not P]
  have hcq : ν.prob (fun a => ¬ P a) = 1 - q := by linarith [ν.prob_add_prob_not P]
  rw [hcp, hcq] at hdp
  by_cases hq_zero : q = 0
  · have hp_zero : p = 0 := by
      apply le_antisymm _ hp0
      have : ∑ a ∈ μ.supp.filter P, μ.w a = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        by_contra hne
        have hpos : 0 < μ.w a := lt_of_le_of_ne (μ.w_nonneg a) (Ne.symm hne)
        have hνpos : 0 < ν.w a := habs a (Finset.mem_filter.mp ha).1 hpos
        have haν : a ∈ ν.supp := by
          by_contra hnot; linarith [ν.w_zero_of_not_mem a hnot]
        have hle : ν.w a ≤ q := Finset.single_le_sum (fun x _ => ν.w_nonneg x)
          (Finset.mem_filter.mpr ⟨haν, (Finset.mem_filter.mp ha).2⟩)
        linarith
      exact le_of_eq this
    rw [htv, hp_zero, hq_zero, sub_self, sq, mul_zero, mul_zero]
    exact klDiv_nonneg μ ν habs
  by_cases hq_one : q = 1
  · have htv0 : tvDist μ ν = 0 := by
      have hle : p - q ≤ 0 := by linarith
      linarith [tvDist_nonneg μ ν, htv]
    rw [htv0, sq, mul_zero, mul_zero]
    exact klDiv_nonneg μ ν habs
  have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
  have hq_lt1 : q < 1 := lt_of_le_of_ne hq1 hq_one
  have hnat := binary_pinsker_nat hp0 hp1 hq_pos hq_lt1
  have hconv : (if p ≤ 0 then 0 else p * Real.logb 2 (p / q)) +
      (if 1 - p ≤ 0 then 0 else (1 - p) * Real.logb 2 ((1 - p) / (1 - q))) =
      ((if p = 0 then 0 else p * Real.log (p / q)) +
       (if p = 1 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q)))) / Real.log 2 := by
    have hA : (if p ≤ 0 then 0 else p * Real.logb 2 (p / q)) =
        (if p = 0 then 0 else p * Real.log (p / q)) / Real.log 2 := by
      by_cases h0 : p = 0
      · simp [h0]
      · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
        simp only [ite_eq_right (not_le.mpr hppos), ite_eq_right h0, logb_two_eq]; ring
    have hB : (if 1 - p ≤ 0 then 0 else (1 - p) * Real.logb 2 ((1 - p) / (1 - q))) =
        (if p = 1 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q))) / Real.log 2 := by
      by_cases h1 : p = 1
      · simp [h1]
      · have hp1pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 h1]
        simp only [ite_eq_right (not_le.mpr hp1pos), ite_eq_right h1, logb_two_eq]; ring
    rw [hA, hB, ← add_div]
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [log_two_lt]
  have hstep : 2 * (p - q) ^ 2 ≤ (2 * (p - q) ^ 2) / Real.log 2 := by
    rw [le_div_iff₀ log2_pos]
    nlinarith [sq_nonneg (p - q)]
  have hdiv := div_le_div_of_nonneg_right hnat (le_of_lt log2_pos)
  rw [htv]
  linarith

/-- Mutual information equals average fiber KL divergence. -/
lemma mutualInfo_eq_sum_klDiv (μ : FinDist (α × β)) :
    mutualInfo μ =
      ∑ b ∈ (μ.map Prod.snd).supp,
        if hb : 0 < (μ.map Prod.snd).w b then
          (μ.map Prod.snd).w b * klDiv (μ.fiber b hb) (μ.map Prod.fst)
        else 0 := by
  set μX := μ.map Prod.fst
  set μY := μ.map Prod.snd
  rw [mutualInfo_eq_sub_condEntropy, condEntropy_eq_sum_fiber]
  have hX_split : entropy μX =
      ∑ b ∈ μY.supp,
        if hb : 0 < μY.w b then
          μY.w b * ∑ a ∈ (μ.fiber b hb).supp,
            if (μ.fiber b hb).w a ≤ 0 then 0 else -(μ.fiber b hb).w a * Real.logb 2 (μX.w a)
        else 0 := by
    have hL : entropy μX = ∑ p ∈ μ.supp, if μ.w p ≤ 0 then 0 else -μ.w p * Real.logb 2 (μX.w p.1) := by
      unfold entropy
      rw [(Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem Prod.fst hp) _).symm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : μX.w a ≤ 0
      · have ha0 : μX.w a = 0 := le_antisymm ha (μX.w_nonneg a)
        rw [ha0, negMulLog2_zero]
        symm
        apply Finset.sum_eq_zero fun p hp => ?_
        have hsum : ∑ q ∈ μ.supp.filter (fun q => q.1 = a), μ.w q = μX.w a := rfl
        have hle : μ.w p ≤ μX.w a := hsum ▸ Finset.single_le_sum (fun q _ => μ.w_nonneg q) hp
        have hp0 : μ.w p = 0 := by linarith [μ.w_nonneg p]
        simp [hp0]
      · push Not at ha
        rw [negMulLog2_of_pos ha]
        have hinner : ∑ p ∈ μ.supp.filter (fun p => p.1 = a),
            (if μ.w p ≤ 0 then 0 else -μ.w p * Real.logb 2 (μX.w p.1)) =
            ∑ p ∈ μ.supp.filter (fun p => p.1 = a), (-μ.w p * Real.logb 2 (μX.w a)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
          split_ifs with hle
          · have hp0 : μ.w p = 0 := le_antisymm hle (μ.w_nonneg p); simp [hp0]
          · rfl
        rw [hinner, ← Finset.sum_mul, Finset.sum_neg_distrib]
        rfl
    rw [hL, (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem Prod.snd hp) _).symm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · have hinj : Set.InjOn Prod.fst (μ.supp.filter (fun p => p.2 = b) : Set (α × β)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
      have hsupp : (μ.fiber b hb).supp = (μ.supp.filter (fun p => p.2 = b)).image Prod.fst := rfl
      rw [hsupp, Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpeq : (p.1, b) = p := Prod.ext rfl (Finset.mem_filter.mp hp).2.symm
      have hwf : (μ.fiber b hb).w p.1 = μ.w p / μY.w b := by
        change μ.w (p.1, b) / μY.w b = μ.w p / μY.w b
        rw [hpeq]
      by_cases hp0 : μ.w p ≤ 0
      · have h0 : μ.w p = 0 := le_antisymm hp0 (μ.w_nonneg p)
        have hwf0 : (μ.fiber b hb).w p.1 = 0 := by rw [hwf, h0, zero_div]
        simp [h0, hwf0]
      · push Not at hp0
        have hdiv : 0 < (μ.fiber b hb).w p.1 := by rw [hwf]; exact div_pos hp0 hb
        rw [ite_eq_right (not_le.mpr hp0), ite_eq_right (not_le.mpr hdiv), hwf]
        field_simp [ne_of_gt hb]
    · have hb0 : μY.w b = 0 := le_antisymm (not_lt.mp hb) (μY.w_nonneg b)
      apply Finset.sum_eq_zero fun p hp => ?_
      have hsum : ∑ q ∈ μ.supp.filter (fun q => q.2 = b), μ.w q = μY.w b := rfl
      have hle : μ.w p ≤ μY.w b := hsum ▸ Finset.single_le_sum (fun q _ => μ.w_nonneg q) hp
      have hp0 : μ.w p = 0 := by linarith [μ.w_nonneg p]
      simp [hp0]
  rw [hX_split, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rw [← mul_sub]
    congr 1
    unfold entropy klDiv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold negMulLog2
    split_ifs with hle
    · ring
    · push Not at hle
      have hpos : 0 < μ.w (a, b) := (div_pos_iff_of_pos_right hb).mp hle
      have ha_mem : (a, b) ∈ μ.supp := by
        by_contra hnot; linarith [μ.w_zero_of_not_mem (a, b) hnot]
      have hXpos : 0 < μX.w a := lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun q _ => μ.w_nonneg q) (Finset.mem_filter.mpr ⟨ha_mem, rfl⟩))
      rw [Real.logb_div (ne_of_gt hle) (ne_of_gt hXpos)]
      ring
  · ring

end KLAndPinsker

section OptErrAndJensen

variable {α β : Type*}

/-- Optimal single-point prediction error `a(μ) = 1 - max_a μ(a)`. -/
noncomputable def optErr (μ : FinDist α) : ℝ :=
  1 - μ.supp.sup' μ.supp_nonempty μ.w

lemma optErr_nonneg (μ : FinDist α) : 0 ≤ optErr μ := by
  unfold optErr
  have hle : μ.supp.sup' μ.supp_nonempty μ.w ≤ 1 :=
    Finset.sup'_le μ.supp_nonempty μ.w (fun a _ => μ.w_le_one a)
  linarith

lemma optErr_le_one (μ : FinDist α) : optErr μ ≤ 1 := by
  unfold optErr
  obtain ⟨a, ha⟩ := μ.supp_nonempty
  have hnn : 0 ≤ μ.supp.sup' μ.supp_nonempty μ.w :=
    le_trans (μ.w_nonneg a) (Finset.le_sup' μ.w ha)
  linarith

/-- `a(μ) ≤ H(μ)` (in bits). -/
lemma optErr_le_entropy (μ : FinDist α) : optErr μ ≤ entropy μ := by
  set pmax := μ.supp.sup' μ.supp_nonempty μ.w
  have hpmax_pos : 0 < pmax := by
    by_contra hle
    push Not at hle
    have h0 : ∑ a ∈ μ.supp, μ.w a ≤ 0 :=
      Finset.sum_nonpos fun a ha => le_trans (Finset.le_sup' μ.w ha) hle
    linarith [μ.sum_w]
  have hH_ge : -Real.logb 2 pmax ≤ entropy μ := by
    unfold entropy
    have hterm : ∀ a ∈ μ.supp, μ.w a * (-Real.logb 2 pmax) ≤ negMulLog2 (μ.w a) := by
      intro a ha
      by_cases h0 : μ.w a ≤ 0
      · have h0' : μ.w a = 0 := le_antisymm h0 (μ.w_nonneg a)
        simp [h0', negMulLog2_zero]
      · push Not at h0
        rw [negMulLog2_of_pos h0]
        have hle : Real.logb 2 (μ.w a) ≤ Real.logb 2 pmax :=
          Real.logb_le_logb_of_le (by norm_num) h0 (Finset.le_sup' μ.w ha)
        nlinarith
    calc -Real.logb 2 pmax = (∑ a ∈ μ.supp, μ.w a) * (-Real.logb 2 pmax) := by rw [μ.sum_w, one_mul]
      _ = ∑ a ∈ μ.supp, μ.w a * (-Real.logb 2 pmax) := Finset.sum_mul _ _ _
      _ ≤ ∑ a ∈ μ.supp, negMulLog2 (μ.w a) := Finset.sum_le_sum hterm
  have hpmax_le1 : pmax ≤ 1 := Finset.sup'_le μ.supp_nonempty μ.w (fun a _ => μ.w_le_one a)
  have hlog_ge : 1 - pmax ≤ -Real.logb 2 pmax := by
    have hln : Real.log pmax ≤ pmax - 1 := Real.log_le_sub_one_of_pos hpmax_pos
    rw [logb_two_eq, le_neg, div_le_iff₀ log2_pos]
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [log_two_lt]
    nlinarith
  exact le_trans hlog_ge hH_ge

/-- Collision inequality: `a(μ) ≤ 1 - ∑_a μ(a)^2`. -/
lemma optErr_le_one_sub_sum_sq (μ : FinDist α) :
    optErr μ ≤ 1 - ∑ a ∈ μ.supp, (μ.w a) ^ 2 := by
  unfold optErr
  set pmax := μ.supp.sup' μ.supp_nonempty μ.w
  have hsq : ∑ a ∈ μ.supp, (μ.w a) ^ 2 ≤ pmax := by
    calc ∑ a ∈ μ.supp, (μ.w a) ^ 2
        ≤ ∑ a ∈ μ.supp, μ.w a * pmax :=
          Finset.sum_le_sum fun a ha => by
            rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.le_sup' μ.w ha) (μ.w_nonneg a)
      _ = (∑ a ∈ μ.supp, μ.w a) * pmax := (Finset.sum_mul _ _ _).symm
      _ = pmax := by rw [μ.sum_w, one_mul]
  linarith

/-- Weighted Jensen collision-count inequality (used in Theorem 8.3 / §126). -/
theorem collision_sum_sq_ge {G : Finset α} (hG : G.Nonempty) (f : α → β) :
    (G.card : ℝ) * (2 : ℝ) ^ (condEntropy ((FinDist.uniform G hG).map (fun a => (a, f a)))) ≤
    ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) ^ 2 := by
  let U := FinDist.uniform G hG
  let μ := U.map (fun a => (a, f a))
  have hGpos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hG)
  have hH_eq : condEntropy μ =
      ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
        Real.logb 2 ((G.filter (fun a => f a = v)).card : ℝ) := by
    unfold condEntropy
    have hH1 : entropy μ = Real.logb 2 (G.card : ℝ) := by
      rw [entropy_map_of_injective U (fun a₁ a₂ h => (Prod.mk.inj h).1), entropy_uniform]
    have hH2 : entropy (μ.map Prod.snd) =
        ∑ v ∈ G.image f, negMulLog2 (((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ)) := by
      have hcongr : entropy (μ.map Prod.snd) = entropy (U.map f) := entropy_map_comp U _ _
      rw [hcongr]
      show ∑ v ∈ G.image f, negMulLog2 (∑ a ∈ G.filter (fun a => f a = v),
          if a ∈ G then (G.card : ℝ)⁻¹ else 0) = _
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      calc ∑ a ∈ G.filter (fun a => f a = v), (if a ∈ G then (G.card : ℝ)⁻¹ else 0)
          = ∑ _a ∈ G.filter (fun a => f a = v), (G.card : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).1]
        _ = ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hH1, hH2]
    have hsum_k : ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) = 1 := by
      rw [← Finset.sum_div]
      have hc : ∑ v ∈ G.image f, (G.filter (fun a => f a = v)).card = G.card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := G) (t := G.image f)
          (fun a ha => Finset.mem_image_of_mem f ha)).symm
      rw [← Nat.cast_sum, hc, div_self (ne_of_gt hGpos)]
    calc Real.logb 2 (G.card : ℝ) -
          ∑ v ∈ G.image f, negMulLog2 (((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ))
        = (∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ)) *
            Real.logb 2 (G.card : ℝ) -
          ∑ v ∈ G.image f, negMulLog2 (((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ)) := by
            rw [hsum_k, one_mul]
      _ = ∑ v ∈ G.image f, (((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
            Real.logb 2 (G.card : ℝ) -
            negMulLog2 (((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ))) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      _ = ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
            Real.logb 2 ((G.filter (fun a => f a = v)).card : ℝ) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
            have hk_pos : (0 : ℝ) < ((G.filter (fun x => f x = f a)).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩)
            rw [negMulLog2_of_pos (div_pos hk_pos hGpos),
                Real.logb_div (ne_of_gt hk_pos) (ne_of_gt hGpos)]
            ring
  set S2 := ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) ^ 2
  have hS2_pos : 0 < S2 := by
    rcases hG with ⟨a, ha⟩
    have hk_pos : (0 : ℝ) < ((G.filter (fun x => f x = f a)).card : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((G.filter (fun x => f x = f a)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩)
      positivity
    exact lt_of_lt_of_le hk_pos
      (Finset.single_le_sum (f := fun v => ((G.filter (fun x => f x = v)).card : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_image_of_mem f ha))
  have havg_pos : 0 < S2 / (G.card : ℝ) := div_pos hS2_pos hGpos
  have hjensen : condEntropy μ ≤ Real.logb 2 (S2 / (G.card : ℝ)) := by
    rw [hH_eq]
    have hsum_w : ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) = 1 := by
      rw [← Finset.sum_div]
      have hc : ∑ v ∈ G.image f, (G.filter (fun a => f a = v)).card = G.card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := G) (t := G.image f)
          (fun a ha => Finset.mem_image_of_mem f ha)).symm
      rw [← Nat.cast_sum, hc, div_self (ne_of_gt hGpos)]
    have hnat : ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
        Real.log (((G.filter (fun a => f a = v)).card : ℝ) / (S2 / (G.card : ℝ))) ≤ 0 := by
      calc ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
            Real.log (((G.filter (fun a => f a = v)).card : ℝ) / (S2 / (G.card : ℝ)))
          ≤ ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
              (((G.filter (fun a => f a = v)).card : ℝ) / (S2 / (G.card : ℝ)) - 1) := by
            refine Finset.sum_le_sum fun v hv => ?_
            rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
            have hk_pos : (0 : ℝ) < ((G.filter (fun x => f x = f a)).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩)
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos hk_pos havg_pos))
              (div_nonneg (le_of_lt hk_pos) (le_of_lt hGpos))
        _ = (∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) ^ 2) / S2 -
            ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) := by
            have hdiv2 : (∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) ^ 2) / S2 =
                ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) ^ 2 / S2 :=
              Finset.sum_div _ _ _
            rw [hdiv2, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            field_simp [ne_of_gt hGpos, ne_of_gt hS2_pos]
        _ = 0 := by rw [div_self (ne_of_gt hS2_pos), hsum_w, sub_self]
    have hsplit : ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
        Real.log (((G.filter (fun a => f a = v)).card : ℝ) / (S2 / (G.card : ℝ))) =
        (∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
          Real.log ((G.filter (fun a => f a = v)).card : ℝ)) - Real.log (S2 / (G.card : ℝ)) := by
      calc ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
            Real.log (((G.filter (fun a => f a = v)).card : ℝ) / (S2 / (G.card : ℝ)))
          = ∑ v ∈ G.image f, (((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
              Real.log ((G.filter (fun a => f a = v)).card : ℝ) -
              ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) * Real.log (S2 / (G.card : ℝ))) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
            have hk_pos : (0 : ℝ) < ((G.filter (fun x => f x = f a)).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩)
            rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt havg_pos)]; ring
        _ = (∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
              Real.log ((G.filter (fun a => f a = v)).card : ℝ)) -
            (∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ)) *
              Real.log (S2 / (G.card : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = _ := by rw [hsum_w, one_mul]
    have hdiv := div_le_div_of_nonneg_right
      (show ∑ v ∈ G.image f, ((G.filter (fun a => f a = v)).card : ℝ) / (G.card : ℝ) *
        Real.log ((G.filter (fun a => f a = v)).card : ℝ) ≤ Real.log (S2 / (G.card : ℝ)) by linarith)
      (le_of_lt log2_pos)
    rw [Finset.sum_div] at hdiv
    simpa [logb_two_eq, mul_div_assoc] using hdiv
  have hrpow : (2 : ℝ) ^ (condEntropy μ) ≤ S2 / (G.card : ℝ) := by
    calc (2 : ℝ) ^ (condEntropy μ)
        ≤ (2 : ℝ) ^ (Real.logb 2 (S2 / (G.card : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hjensen
      _ = S2 / (G.card : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) havg_pos
  have hmul := mul_le_mul_of_nonneg_left hrpow (le_of_lt hGpos)
  rwa [mul_div_cancel₀ _ (ne_of_gt hGpos)] at hmul

/-- Hölder's inequality `(3/2, 3)` on `Finset`: `(∑ m_r)^3 ≤ (∑ √m_r)^2 * (∑ m_r^2)`. -/
theorem holder_cube_le_sqrt_sq_mul_sum_sq {ι : Type*} (s : Finset ι) (m : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) :
    (∑ i ∈ s, m i) ^ 3 ≤ (∑ i ∈ s, Real.sqrt (m i)) ^ 2 * (∑ i ∈ s, (m i) ^ 2) := by
  set M1 := ∑ i ∈ s, m i
  set Mh := ∑ i ∈ s, Real.sqrt (m i)
  set M2 := ∑ i ∈ s, (m i) ^ 2
  set M32 := ∑ i ∈ s, m i * Real.sqrt (m i)
  by_cases hM1 : M1 = 0
  · rw [hM1, zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hM1_nn : 0 ≤ M1 := Finset.sum_nonneg hm
  have hM1_pos : 0 < M1 := lt_of_le_of_ne hM1_nn (Ne.symm hM1)
  have hcs1 : M1 ^ 2 ≤ Mh * M32 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (Real.sqrt (m i)))
      (fun i => Real.sqrt (m i * Real.sqrt (m i)))
    have hL : ∑ i ∈ s, Real.sqrt (Real.sqrt (m i)) * Real.sqrt (m i * Real.sqrt (m i)) = M1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hmi := hm i hi
      rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← mul_assoc, mul_comm (Real.sqrt (m i)) (m i),
          mul_assoc, Real.mul_self_sqrt hmi, Real.sqrt_mul_self hmi]
    have hR1 : ∑ i ∈ s, (Real.sqrt (Real.sqrt (m i))) ^ 2 = Mh :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Real.sqrt_nonneg _)
    have hR2 : ∑ i ∈ s, (Real.sqrt (m i * Real.sqrt (m i))) ^ 2 = M32 :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hm i hi) (Real.sqrt_nonneg _))
    rwa [hL, hR1, hR2] at h
  have hcs2 : M32 ^ 2 ≤ M1 * M2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (m i)) (fun i => m i)
    have hL : ∑ i ∈ s, Real.sqrt (m i) * m i = M32 :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hR1 : ∑ i ∈ s, (Real.sqrt (m i)) ^ 2 = M1 :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hm i hi)
    rwa [hL, hR1] at h
  have hM1_4 : M1 ^ 4 ≤ Mh ^ 2 * (M1 * M2) := by
    calc M1 ^ 4 = (M1 ^ 2) ^ 2 := by ring
      _ ≤ (Mh * M32) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = Mh ^ 2 * M32 ^ 2 := by ring
      _ ≤ Mh ^ 2 * (M1 * M2) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
  nlinarith

end OptErrAndJensen

end Erdos52
end SourceInfoTheory

/- Erdos52/FourthProduct.lean -/
section SourceFourthProduct
/-!
# Section 7 (Unconditional): Four-Term Additive Relations and Fourth-Product Entropy Gain

This module is **100% unconditional** (zero dependence on Hypothesis V). It formalizes:

* **Lemma 7.1 (`halfline_tv_lower`)**: For any finite integer distribution `μ` and integer `t ≥ 1`,
  `TV(μ, τ_t μ) ≥ (1/3) * Pr(|U - U'| ≤ t)`.
* **Lemma 7.2 (`correlated_int_add_entropy`)**: For ANY (possibly correlated) pair `(U, V)` of
  finitely supported integer random variables with `S₀ = U + V`,
  `a(U) + a(V) ≤ 144 * [2 I(U; V) + I(U; S₀) + I(V; S₀)]`.
* **Lemma 7.3 (`four_term_entropy_surplus`)**: For `B = (B₁, B₂, B₃, B₄) ∈ ℤ⁴` with
  `B₁ + B₄ = B₂ + B₃`, letting `Δᵢ = ∑_{j ≠ i} H(Bⱼ) - H(B)`,
  `Δ₁ + Δ₂ + Δ₃ + Δ₄ ≥ (a(B₁) + a(B₄)) / 144`.
* **Theorem 7.4 (`fourth_product_entropy_gain`)**: For `X, Y, Z, W` i.i.d. uniform on a finite
  positive rational set `D` with deterministic label `χ`, `P = (XZ, YZ, XW, YW)`, and
  prime-by-prime conditional mode prediction error `M_χ`,
  `H(P | χ(X), χ(Y), χ(Z), χ(W)) ≤ 3 * H(XZ | χ(X), χ(Z)) - M_χ / 288`.
-/

open scoped BigOperators Classical

namespace Erdos52

section HalflineTV

/-- Equal pointwise probability weights imply equal total variation distance. -/
lemma tvDist_congr {α : Type*} (μ₁ μ₂ ν₁ ν₂ : FinDist α)
    (h1 : ∀ x, μ₁.w x = μ₂.w x) (h2 : ∀ x, ν₁.w x = ν₂.w x) :
    tvDist μ₁ ν₁ = tvDist μ₂ ν₂ := by
  let S := (μ₁.supp ∪ ν₁.supp) ∪ (μ₂.supp ∪ ν₂.supp)
  rw [tvDist_eq_sum_of_superset μ₁ ν₁ (s := S) Finset.subset_union_left,
      tvDist_eq_sum_of_superset μ₂ ν₂ (s := S) Finset.subset_union_right]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [h1 x, h2 x]

/-- Injections preserve total variation distance. -/
lemma tvDist_map_of_injective {α β : Type*} (μ ν : FinDist α) (f : α → β)
    (hinj : Function.Injective f) :
    tvDist (μ.map f) (ν.map f) = tvDist μ ν := by
  have hw : ∀ (π : FinDist α) (x : α), (π.map f).w (f x) = π.w x := by
    intro π x
    simp only [FinDist.map, Finset.sum_filter]
    by_cases hx : x ∈ π.supp
    · rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hne; simp [show f a ≠ f x from fun h => hne (hinj h)]
      · intro hnot; exact (hnot hx).elim
    · rw [π.w_zero_of_not_mem x hx]
      exact Finset.sum_eq_zero fun a ha => by
        simp [show f a ≠ f x from fun h => hx (hinj h ▸ ha)]
  unfold tvDist
  congr 1
  have hunion : (μ.map f).supp ∪ (ν.map f).supp = (μ.supp ∪ ν.supp).image f := by
    ext y
    simp only [FinDist.map, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨a, Or.inl ha, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
    · rintro ⟨a, ha | ha, rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, rfl⟩
  rw [hunion, Finset.sum_image (fun a _ b _ h => hinj h)]
  exact Finset.sum_congr rfl fun x _ => by rw [hw μ x, hw ν x]

/-- Maps that are injective on `μ.supp` preserve Shannon entropy. -/
lemma entropy_map_of_injOn {α β : Type*} (μ : FinDist α) (f : α → β)
    (hinj : Set.InjOn f (μ.supp : Set α)) :
    entropy (μ.map f) = entropy μ := by
  unfold entropy FinDist.map
  dsimp only
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun a ha => ?_
  congr 1
  rw [Finset.sum_filter, Finset.sum_eq_single a]
  · simp
  · intro x hx hne
    have : f x ≠ f a := fun h => hne (hinj hx ha h)
    simp [this]
  · intro hnot; exact (hnot ha).elim

/-- Translation invariance of total variation distance under `· + u` on `ℤ`. -/
lemma tvDist_map_add (μ ν : FinDist ℤ) (u : ℤ) :
    tvDist (μ.map (· + u)) (ν.map (· + u)) = tvDist μ ν :=
  tvDist_map_of_injective μ ν (· + u) (add_left_injective u)

/-- Translating `ν` by `u` vs `u'` has the same TV distance as `ν` vs `ν + |u - u'|`. -/
lemma tvDist_translate_pair (ν : FinDist ℤ) (u u' : ℤ) :
    tvDist (ν.map (· + u)) (ν.map (· + u')) = tvDist ν (ν.map (· + |u - u'|)) := by
  rcases le_total u u' with hle | hle
  · have habs : |u - u'| = u' - u := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs, ← tvDist_map_add ν (ν.map (· + (u' - u))) u]
    refine tvDist_congr _ _ _ _ (fun _ => rfl) (fun a => ?_)
    rw [FinDist.map_comp_w]
    have hfn : (fun x : ℤ => x + u) ∘ (fun x : ℤ => x + (u' - u)) = fun x : ℤ => x + u' := by
      ext x; simp; ring
    rw [hfn]
  · have habs : |u - u'| = u - u' := abs_of_nonneg (by linarith)
    rw [habs, tvDist_symm (ν.map (· + u)) (ν.map (· + u')),
        ← tvDist_map_add ν (ν.map (· + (u - u'))) u']
    refine tvDist_congr _ _ _ _ (fun _ => rfl) (fun a => ?_)
    rw [FinDist.map_comp_w]
    have hfn : (fun x : ℤ => x + u') ∘ (fun x : ℤ => x + (u - u')) = fun x : ℤ => x + u := by
      ext x; simp; ring
    rw [hfn]

/-- **Lemma 7.1 (Half-line TV lower bound)**: For any `μ : FinDist ℤ` and integer `t ≥ 1`,
`(1/3) * Pr_{u, u' ~ μ}(|u - u'| ≤ t) ≤ TV(μ, τ_t μ)`. -/
theorem halfline_tv_lower (μ : FinDist ℤ) {t : ℤ} (ht : 1 ≤ t) :
    (μ.prod μ).prob (fun p => |p.1 - p.2| ≤ t) ≤ 3 * tvDist μ (μ.map (· + t)) := by
  -- Step 1: For every `s : ℤ`, `μ.prob (fun u => s < u ∧ u ≤ s + t) ≤ tvDist μ (μ.map (· + t))`
  have hinterval : ∀ s : ℤ, μ.prob (fun u => s < u ∧ u ≤ s + t) ≤ tvDist μ (μ.map (· + t)) := by
    intro s
    have htv := abs_prob_sub_le_tvDist μ (μ.map (· + t)) (fun x => x ≤ s + t)
    have hshift : (μ.map (· + t)).prob (fun x => x ≤ s + t) = μ.prob (fun u => u ≤ s) := by
      unfold FinDist.prob
      rw [Finset.sum_filter, Finset.sum_filter]
      have h1 := μ.expect_map (· + t) (fun x => if x ≤ s + t then (1 : ℝ) else 0)
      unfold FinDist.expect at h1
      simp only [mul_ite, mul_one, mul_zero] at h1
      trans (∑ x ∈ (μ.map (· + t)).supp, if x ≤ s + t then (μ.map (· + t)).w x else 0)
      · exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ≤ s + t <;> simp [hx]
      · rw [h1]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : u ≤ s
        · simp [h, show u + t ≤ s + t by omega]
        · simp [h, show ¬ (u + t ≤ s + t) by omega]
    have hdiff : μ.prob (fun u => u ≤ s + t) - μ.prob (fun u => u ≤ s) =
        μ.prob (fun u => s < u ∧ u ≤ s + t) := by
      unfold FinDist.prob
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : u ≤ s <;> by_cases h2 : u ≤ s + t
      · simp [h1, h2]
      · omega
      · simp [h1, h2, show s < u ∧ u ≤ s + t by omega]
      · simp [h1, h2]
    rw [hshift, hdiff] at htv
    exact le_trans (le_abs_self _) htv
  -- Step 2: For any fixed `u' : ℤ`, `[u' - t, u' + t]` is covered by 3 length-`t` half-open intervals
  have hfix : ∀ u' : ℤ, μ.prob (fun u => |u - u'| ≤ t) ≤ 3 * tvDist μ (μ.map (· + t)) := by
    intro u'
    have hcov : μ.prob (fun u => |u - u'| ≤ t) ≤
        μ.prob (fun u => u' - t - 1 < u ∧ u ≤ u' - 1) +
        μ.prob (fun u => u' - 1 < u ∧ u ≤ u' - 1 + t) +
        μ.prob (fun u => u' - 1 + t < u ∧ u ≤ u' - 1 + t + t) := by
      unfold FinDist.prob
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      have hw := μ.w_nonneg u
      by_cases h : |u - u'| ≤ t
      · have hbounds : u' - t ≤ u ∧ u ≤ u' + t := by
          rw [abs_le] at h; omega
        by_cases c1 : u ≤ u' - 1
        · have hc1 : u' - t - 1 < u ∧ u ≤ u' - 1 := by omega
          simp [h, hc1]; split_ifs <;> linarith
        · by_cases c2 : u ≤ u' - 1 + t
          · have hc2 : u' - 1 < u ∧ u ≤ u' - 1 + t := by omega
            simp [h, hc2]; split_ifs <;> linarith
          · have hc3 : u' - 1 + t < u ∧ u ≤ u' - 1 + t + t := by omega
            simp [h, hc3]; split_ifs <;> linarith
      · simp [h]; split_ifs <;> linarith
    have b1 := hinterval (u' - t - 1)
    have b1' : μ.prob (fun u => u' - t - 1 < u ∧ u ≤ u' - 1) ≤ tvDist μ (μ.map (· + t)) := by
      convert b1 using 2; ext u; omega
    have b2 := hinterval (u' - 1)
    have b3 := hinterval (u' - 1 + t)
    linarith
  -- Step 3: Average over `u' ~ μ`
  have hprod : (μ.prod μ).prob (fun p => |p.1 - p.2| ≤ t) =
      ∑ u' ∈ μ.supp, μ.w u' * μ.prob (fun u => |u - u'| ≤ t) := by
    unfold FinDist.prob FinDist.prod
    dsimp only
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [hprod]
  calc ∑ u' ∈ μ.supp, μ.w u' * μ.prob (fun u => |u - u'| ≤ t)
      ≤ ∑ u' ∈ μ.supp, μ.w u' * (3 * tvDist μ (μ.map (· + t))) :=
        Finset.sum_le_sum fun u' _ => mul_le_mul_of_nonneg_left (hfix u') (μ.w_nonneg u')
    _ = (∑ u' ∈ μ.supp, μ.w u') * (3 * tvDist μ (μ.map (· + t))) := (Finset.sum_mul _ _ _).symm
    _ = 3 * tvDist μ (μ.map (· + t)) := by rw [μ.sum_w, one_mul]

end HalflineTV

section CorrelatedIntAdd

/-- Auxiliary: one-sided translation-TV squared bound
`E_{u, u' ~ μ_U}[TV(τ_u ν, τ_{u'} ν)²] ≤ 4 * (I(U; V) + I(U; U + V))`. -/
lemma expect_tv_translate_sq_le (μ : FinDist (ℤ × ℤ)) :
    let μU := μ.map Prod.fst
    let μV := μ.map Prod.snd
    let μUS := μ.map (fun p => (p.1, p.1 + p.2))
    ∑ u ∈ μU.supp, ∑ u' ∈ μU.supp, μU.w u * μU.w u' *
      (tvDist (μV.map (· + u)) (μV.map (· + u'))) ^ 2 ≤
    4 * (mutualInfo μ + mutualInfo μUS) := by
  intro μU μV μUS
  let π := μ.map (fun p => p.1 + p.2)
  -- First prove: `∑ u, μU.w u * TV(τ_u μV, π)^2 ≤ I(U; V) + I(U; U + V)`
  have hsingle : ∑ u ∈ μU.supp, μU.w u * (tvDist (μV.map (· + u)) π) ^ 2 ≤
      mutualInfo μ + mutualInfo μUS := by
    -- Express `I(U; V)` and `I(U; S₀)` via fiber KL divergence conditioned on `U = u` (swap to use `fiber`)
    let μ_sw := μ.map Prod.swap
    let μUS_sw := μUS.map Prod.swap
    have hI1 : mutualInfo μ = mutualInfo μ_sw := by
      unfold mutualInfo
      have e0 : entropy μ_sw = entropy μ := entropy_map_of_injective μ Prod.swap_injective
      have e1 : entropy (μ_sw.map Prod.fst) = entropy μV := entropy_map_comp μ _ _
      have e2 : entropy (μ_sw.map Prod.snd) = entropy μU := entropy_map_comp μ _ _
      linarith
    have hI2 : mutualInfo μUS = mutualInfo μUS_sw := by
      unfold mutualInfo
      have e0 : entropy μUS_sw = entropy μUS := entropy_map_of_injective μUS Prod.swap_injective
      have e1 : entropy (μUS_sw.map Prod.fst) = entropy (μUS.map Prod.snd) := entropy_map_comp μUS _ _
      have e2 : entropy (μUS_sw.map Prod.snd) = entropy (μUS.map Prod.fst) := entropy_map_comp μUS _ _
      linarith
    rw [hI1, hI2, mutualInfo_eq_sum_klDiv μ_sw, mutualInfo_eq_sum_klDiv μUS_sw]
    have hsupp1 : (μ_sw.map Prod.snd).supp = μU.supp := by
      ext u; simp only [μ_sw, μU, FinDist.map, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hc⟩ => ⟨p, hp, hc⟩, fun ⟨p, hp, hc⟩ => ⟨_, ⟨p, hp, rfl⟩, hc⟩⟩
    have hsupp2 : (μUS_sw.map Prod.snd).supp = μU.supp := by
      ext u; simp only [μUS_sw, μUS, μU, FinDist.map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hc⟩; exact ⟨p, hp, hc⟩
      · rintro ⟨p, hp, hc⟩; exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hc⟩
    rw [hsupp1, hsupp2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hw1 : (μ_sw.map Prod.snd).w u = μU.w u := μ.map_comp_w Prod.swap Prod.snd u
    have hw2 : (μUS_sw.map Prod.snd).w u = μU.w u := by
      rw [FinDist.map_comp_w, FinDist.map_comp_w]; rfl
    by_cases hu : 0 < μU.w u
    · have hu1 : 0 < (μ_sw.map Prod.snd).w u := hw1.symm ▸ hu
      have hu2 : 0 < (μUS_sw.map Prod.snd).w u := hw2.symm ▸ hu
      rw [dite_eq_left_of_eq_true (eq_true hu1), dite_eq_left_of_eq_true (eq_true hu2)]
      have h1' : (μ_sw.map Prod.snd).w u * klDiv (μ_sw.fiber u hu1) (μ_sw.map Prod.fst) =
          μU.w u * klDiv (μ_sw.fiber u hu1) (μ_sw.map Prod.fst) := congrArg (· * _) hw1
      have h2' : (μUS_sw.map Prod.snd).w u * klDiv (μUS_sw.fiber u hu2) (μUS_sw.map Prod.fst) =
          μU.w u * klDiv (μUS_sw.fiber u hu2) (μUS_sw.map Prod.fst) := congrArg (· * _) hw2
      rw [h1', h2', ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hu)
      -- Compare `μUS_sw.fiber u hu2` with `(μ_sw.fiber u hu1).map (· + u)`!
      let F_V := μ_sw.fiber u hu1
      let F_S := μUS_sw.fiber u hu2
      have hFS_eq : ∀ s : ℤ, F_S.w s = (F_V.map (· + u)).w s := by
        intro s
        have hL : F_S.w s = μ.w (u, s - u) / μU.w u := by
          change μUS_sw.w (s, u) / (μUS_sw.map Prod.snd).w u = _
          rw [hw2]
          congr 1
          have hcomp : μUS_sw.w (s, u) = (μ.map (fun p => (p.1 + p.2, p.1))).w (s, u) :=
            μ.map_comp_w _ _ (s, u)
          rw [hcomp]
          simp only [FinDist.map, Finset.sum_filter]
          by_cases hmem : (u, s - u) ∈ μ.supp
          · rw [Finset.sum_eq_single (u, s - u)]
            · simp
            · rintro ⟨a, b⟩ _ hne
              have : (a + b, a) ≠ (s, u) := by
                intro heq; simp only [Prod.mk.injEq] at heq
                exact hne (Prod.ext heq.2 (by omega))
              simp [this]
            · intro hnot; exact (hnot hmem).elim
          · rw [μ.w_zero_of_not_mem _ hmem]
            exact Finset.sum_eq_zero fun ⟨a, b⟩ hab => by
              have : (a + b, a) ≠ (s, u) := by
                intro heq; simp only [Prod.mk.injEq] at heq
                have heq2 : (u, s - u) = (a, b) := Prod.ext heq.2.symm (by omega)
                exact hmem (heq2 ▸ hab)
              simp [this]
        have hR : (F_V.map (· + u)).w s = μ.w (u, s - u) / μU.w u := by
          have hFV : ∀ v : ℤ, F_V.w v = μ.w (u, v) / μU.w u := by
            intro v
            change μ_sw.w (v, u) / (μ_sw.map Prod.snd).w u = _
            rw [hw1]; congr 1
            simp only [μ_sw, FinDist.map, Finset.sum_filter]
            by_cases hm : (u, v) ∈ μ.supp
            · rw [Finset.sum_eq_single (u, v)]
              · simp
              · rintro ⟨a, b⟩ _ hne
                have : (b, a) ≠ (v, u) := by
                  intro heq; simp only [Prod.mk.injEq] at heq
                  exact hne (Prod.ext heq.2 heq.1)
                simp [Prod.swap, this]
              · intro hnot; exact (hnot hm).elim
            · rw [μ.w_zero_of_not_mem _ hm]
              exact Finset.sum_eq_zero fun ⟨a, b⟩ hab => by
                have : (b, a) ≠ (v, u) := by
                  intro heq; simp only [Prod.mk.injEq] at heq
                  have hEq : (u, v) = (a, b) := Prod.ext heq.2.symm heq.1.symm
                  exact hm (hEq ▸ hab)
                simp [Prod.swap, this]
          simp only [FinDist.map, Finset.sum_filter]
          by_cases hm : s - u ∈ F_V.supp
          · rw [Finset.sum_eq_single (s - u)]
            · simp [hFV]
            · intro v _ hne; simp [show v + u ≠ s by omega]
            · intro hnot; exact (hnot hm).elim
          · have h0 := F_V.w_zero_of_not_mem (s - u) hm
            rw [hFV] at h0
            rw [h0]
            exact Finset.sum_eq_zero fun v hv => by
              have hne : v + u ≠ s := fun h => hm (show s - u ∈ F_V.supp by rwa [show s - u = v by omega])
              simp [hne]
        rw [hL, hR]
      -- Now compare TV(τ_u μV, π)^2 ≤ 2 TV(τ_u μV, F_S)^2 + 2 TV(F_S, π)^2
      have htv_eq1 : tvDist (μV.map (· + u)) F_S = tvDist (μ_sw.map Prod.fst) F_V := by
        have htv1 : tvDist (μV.map (· + u)) F_S = tvDist (μV.map (· + u)) (F_V.map (· + u)) :=
          tvDist_congr _ _ _ _ (fun _ => rfl) hFS_eq
        rw [htv1, tvDist_map_add]
        exact tvDist_congr _ _ _ _ (fun v => (μ.map_comp_w Prod.swap Prod.fst v).symm) (fun _ => rfl)
      have htv_eq2 : tvDist F_S π = tvDist F_S (μUS_sw.map Prod.fst) := by
        refine tvDist_congr _ _ _ _ (fun _ => rfl) (fun s => ?_)
        rw [FinDist.map_comp_w, FinDist.map_comp_w]; rfl
      have htri := tvDist_triangle (μV.map (· + u)) F_S π
      have hsq : (tvDist (μV.map (· + u)) π) ^ 2 ≤
          2 * (tvDist (μV.map (· + u)) F_S) ^ 2 + 2 * (tvDist F_S π) ^ 2 := by
        have h1 := tvDist_nonneg (μV.map (· + u)) π
        have h2 := tvDist_nonneg (μV.map (· + u)) F_S
        have h3 := tvDist_nonneg F_S π
        nlinarith [sq_nonneg (tvDist (μV.map (· + u)) F_S - tvDist F_S π)]
      have hp1 : 2 * (tvDist F_V (μ_sw.map Prod.fst)) ^ 2 ≤ klDiv F_V (μ_sw.map Prod.fst) := by
        apply two_mul_tvDist_sq_le_klDiv
        intro v _ hvpos
        have hpos : 0 < μ_sw.w (v, u) := (div_pos_iff_of_pos_right hu1).mp hvpos
        have hmem : (v, u) ∈ μ_sw.supp := by
          by_contra hnot; linarith [μ_sw.w_zero_of_not_mem (v, u) hnot]
        have hle : μ_sw.w (v, u) ≤ (μ_sw.map Prod.fst).w v := by
          simp only [FinDist.map, Finset.sum_filter]
          have h1 := Finset.single_le_sum
            (f := fun q => if q.1 = v then μ_sw.w q else 0)
            (fun q _ => by split_ifs <;> [exact μ_sw.w_nonneg q; exact le_rfl]) hmem
          simp only [↓reduceIte] at h1
          exact le_trans h1 (le_of_eq (Finset.sum_congr rfl fun q _ => by by_cases h : q.1 = v <;> simp [h]))
        linarith
      have hp2 : 2 * (tvDist F_S (μUS_sw.map Prod.fst)) ^ 2 ≤ klDiv F_S (μUS_sw.map Prod.fst) := by
        apply two_mul_tvDist_sq_le_klDiv
        intro s _ hspos
        have hpos : 0 < μUS_sw.w (s, u) := (div_pos_iff_of_pos_right hu2).mp hspos
        have hmem : (s, u) ∈ μUS_sw.supp := by
          by_contra hnot; linarith [μUS_sw.w_zero_of_not_mem (s, u) hnot]
        have hle : μUS_sw.w (s, u) ≤ (μUS_sw.map Prod.fst).w s := by
          simp only [FinDist.map, Finset.sum_filter]
          have h1 := Finset.single_le_sum
            (f := fun q => if q.1 = s then μUS_sw.w q else 0)
            (fun q _ => by split_ifs <;> [exact μUS_sw.w_nonneg q; exact le_rfl]) hmem
          simp only [↓reduceIte] at h1
          exact le_trans h1 (le_of_eq (Finset.sum_congr rfl fun q _ => by by_cases h : q.1 = s <;> simp [h]))
        linarith
      rw [htv_eq1, tvDist_symm (μ_sw.map Prod.fst) F_V, htv_eq2] at hsq
      linarith
    · have hu0 : μU.w u = 0 := le_antisymm (not_lt.mp hu) (μU.w_nonneg u)
      have hu1 : ¬ 0 < (μ_sw.map Prod.snd).w u := hw1.symm ▸ hu
      have hu2 : ¬ 0 < (μUS_sw.map Prod.snd).w u := hw2.symm ▸ hu
      rw [dite_eq_right_of_eq_false (eq_false hu1), dite_eq_right_of_eq_false (eq_false hu2),
          hu0, zero_mul, add_zero]
  -- Now average over independent `u, u' ~ μU` using `TV(τ_u ν, τ_{u'} ν)^2 ≤ 2 TV(τ_u ν, π)^2 + 2 TV(τ_{u'} ν, π)^2`
  calc ∑ u ∈ μU.supp, ∑ u' ∈ μU.supp, μU.w u * μU.w u' * (tvDist (μV.map (· + u)) (μV.map (· + u'))) ^ 2
      ≤ ∑ u ∈ μU.supp, ∑ u' ∈ μU.supp, μU.w u * μU.w u' *
          (2 * (tvDist (μV.map (· + u)) π) ^ 2 + 2 * (tvDist (μV.map (· + u')) π) ^ 2) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ =>
          mul_le_mul_of_nonneg_left ?_ (mul_nonneg (μU.w_nonneg u) (μU.w_nonneg u'))
        have htri := tvDist_triangle (μV.map (· + u)) π (μV.map (· + u'))
        rw [tvDist_symm π (μV.map (· + u'))] at htri
        have hnn0 := tvDist_nonneg (μV.map (· + u)) (μV.map (· + u'))
        have hnn1 := tvDist_nonneg (μV.map (· + u)) π
        have hnn2 := tvDist_nonneg (μV.map (· + u')) π
        nlinarith [sq_nonneg (tvDist (μV.map (· + u)) π - tvDist (μV.map (· + u')) π)]
    _ = 4 * ∑ u ∈ μU.supp, μU.w u * (tvDist (μV.map (· + u)) π) ^ 2 := by
        have hsplit : ∑ u ∈ μU.supp, ∑ u' ∈ μU.supp, μU.w u * μU.w u' *
            (2 * (tvDist (μV.map (· + u)) π) ^ 2 + 2 * (tvDist (μV.map (· + u')) π) ^ 2) =
            (∑ u ∈ μU.supp, (∑ u' ∈ μU.supp, μU.w u') * (2 * μU.w u * (tvDist (μV.map (· + u)) π) ^ 2)) +
            (∑ u' ∈ μU.supp, (∑ u ∈ μU.supp, μU.w u) * (2 * μU.w u' * (tvDist (μV.map (· + u')) π) ^ 2)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u' _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u' _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by ring
        rw [hsplit]
        simp_rw [μU.sum_w, one_mul]
        have hfactor : ∀ s : Finset ℤ, ∑ u ∈ s, 2 * μU.w u * (tvDist (μV.map (· + u)) π) ^ 2 =
            2 * ∑ u ∈ s, μU.w u * (tvDist (μV.map (· + u)) π) ^ 2 := fun s => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        rw [hfactor]
        ring
    _ ≤ 4 * (mutualInfo μ + mutualInfo μUS) := by linarith

/-- **Lemma 7.2 (Correlated Integer Addition Entropy, eq. (7.2) / (253))**:
For ANY joint distribution `μ : FinDist (ℤ × ℤ)` (not necessarily independent),
`a(U) + a(V) ≤ 144 * (2 I(U; V) + I(U; U + V) + I(V; U + V))`. -/
theorem correlated_int_add_entropy (μ : FinDist (ℤ × ℤ)) :
    let μU := μ.map Prod.fst
    let μV := μ.map Prod.snd
    let μUS := μ.map (fun p => (p.1, p.1 + p.2))
    let μVS := μ.map (fun p => (p.2, p.1 + p.2))
    optErr μU + optErr μV ≤ 144 * (2 * mutualInfo μ + mutualInfo μUS + mutualInfo μVS) := by
  intro μU μV μUS μVS
  have hU_up := expect_tv_translate_sq_le μ
  -- Apply `expect_tv_translate_sq_le` to `μ.map Prod.swap` for the symmetric V-bound!
  have hV_up : ∑ v ∈ μV.supp, ∑ v' ∈ μV.supp, μV.w v * μV.w v' *
      (tvDist (μU.map (· + v)) (μU.map (· + v'))) ^ 2 ≤
      4 * (mutualInfo μ + mutualInfo μVS) := by
    have hsw := expect_tv_translate_sq_le (μ.map Prod.swap)
    have hI1 : mutualInfo (μ.map Prod.swap) = mutualInfo μ := by
      unfold mutualInfo
      rw [entropy_map_of_injective μ Prod.swap_injective, entropy_map_comp, entropy_map_comp]
      have h1 : (Prod.fst ∘ Prod.swap : ℤ × ℤ → ℤ) = Prod.snd := rfl
      have h2 : (Prod.snd ∘ Prod.swap : ℤ × ℤ → ℤ) = Prod.fst := rfl
      rw [h1, h2]; ring
    have hI2 : mutualInfo ((μ.map Prod.swap).map (fun p => (p.1, p.1 + p.2))) = mutualInfo μVS := by
      have heq : ∀ x, ((μ.map Prod.swap).map (fun p => (p.1, p.1 + p.2))).w x = μVS.w x := by
        intro x; rw [FinDist.map_comp_w]
        have hfn : (fun p : ℤ × ℤ => (p.1, p.1 + p.2)) ∘ Prod.swap = fun p : ℤ × ℤ => (p.2, p.1 + p.2) := by
          ext ⟨a, b⟩ <;> simp [add_comm]
        rw [hfn]
      unfold mutualInfo
      have e0 : entropy ((μ.map Prod.swap).map (fun p => (p.1, p.1 + p.2))) = entropy μVS := entropy_congr heq
      have e1 : entropy (((μ.map Prod.swap).map (fun p => (p.1, p.1 + p.2))).map Prod.fst) =
          entropy (μVS.map Prod.fst) := entropy_congr fun a => by
        rw [FinDist.map_comp_w, FinDist.map_comp_w, FinDist.map_comp_w]; rfl
      have e2 : entropy (((μ.map Prod.swap).map (fun p => (p.1, p.1 + p.2))).map Prod.snd) =
          entropy (μVS.map Prod.snd) := entropy_congr fun a => by
        rw [FinDist.map_comp_w, FinDist.map_comp_w, FinDist.map_comp_w]
        have hfn : Prod.snd ∘ (fun p : ℤ × ℤ => (p.1, p.1 + p.2)) ∘ Prod.swap =
            Prod.snd ∘ (fun p : ℤ × ℤ => (p.2, p.1 + p.2)) := by ext ⟨a, b⟩; simp [add_comm]
        change (μ.map (Prod.snd ∘ (fun p : ℤ × ℤ => (p.1, p.1 + p.2)) ∘ Prod.swap)).w a = _
        rw [hfn]
      linarith
    have hLHS : ∑ v ∈ ((μ.map Prod.swap).map Prod.fst).supp, ∑ v' ∈ ((μ.map Prod.swap).map Prod.fst).supp,
        ((μ.map Prod.swap).map Prod.fst).w v * ((μ.map Prod.swap).map Prod.fst).w v' *
        (tvDist (((μ.map Prod.swap).map Prod.snd).map (· + v)) (((μ.map Prod.swap).map Prod.snd).map (· + v'))) ^ 2 =
        ∑ v ∈ μV.supp, ∑ v' ∈ μV.supp, μV.w v * μV.w v' *
        (tvDist (μU.map (· + v)) (μU.map (· + v'))) ^ 2 := by
      have hsupp : ((μ.map Prod.swap).map Prod.fst).supp = μV.supp := by
        ext v; simp only [μV, FinDist.map, Finset.mem_image]
        exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hc⟩ => ⟨p, hp, hc⟩, fun ⟨p, hp, hc⟩ => ⟨_, ⟨p, hp, rfl⟩, hc⟩⟩
      rw [hsupp]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
      have hwv : ((μ.map Prod.swap).map Prod.fst).w v = μV.w v := μ.map_comp_w _ _ v
      have hwv' : ((μ.map Prod.swap).map Prod.fst).w v' = μV.w v' := μ.map_comp_w _ _ v'
      have htv : tvDist (((μ.map Prod.swap).map Prod.snd).map (· + v))
          (((μ.map Prod.swap).map Prod.snd).map (· + v')) =
          tvDist (μU.map (· + v)) (μU.map (· + v')) :=
        tvDist_congr _ _ _ _
          (fun a => by rw [FinDist.map_comp_w, FinDist.map_comp_w, FinDist.map_comp_w]; rfl)
          (fun a => by rw [FinDist.map_comp_w, FinDist.map_comp_w, FinDist.map_comp_w]; rfl)
      rw [hwv, hwv', htv]
    linarith [hsw, hI1, hI2, hLHS]
  -- Now lower-bound the two LHS sums using Lemma 7.1 + Cauchy-Schwarz!
  let μU2 := μU.prod μU
  let μV2 := μV.prod μV
  let μ4 := μU2.prod μV2
  set qU := μU2.prob (fun p => p.1 ≠ p.2)
  set qV := μV2.prob (fun p => p.1 ≠ p.2)
  set pU := μ4.prob (fun t => t.1.1 ≠ t.1.2 ∧ |t.2.1 - t.2.2| ≤ |t.1.1 - t.1.2|)
  set pV := μ4.prob (fun t => t.2.1 ≠ t.2.2 ∧ |t.1.1 - t.1.2| ≤ |t.2.1 - t.2.2|)
  have hqU_ge : optErr μU ≤ qU := by
    have hqeq : qU = 1 - ∑ u ∈ μU.supp, (μU.w u) ^ 2 := by
      have hdiag : μU2.prob (fun p => p.1 = p.2) = ∑ u ∈ μU.supp, (μU.w u) ^ 2 := by
        unfold FinDist.prob μU2 FinDist.prod
        dsimp only
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.sum_eq_single u]
        · simp [sq]
        · intro u' _ hne; simp [hne.symm]
        · intro hnot; exact (hnot hu).elim
      have hsum := μU2.prob_add_prob_not (fun p => p.1 = p.2)
      linarith
    rw [hqeq]
    exact optErr_le_one_sub_sum_sq μU
  have hqV_ge : optErr μV ≤ qV := by
    have hqeq : qV = 1 - ∑ v ∈ μV.supp, (μV.w v) ^ 2 := by
      have hdiag : μV2.prob (fun p => p.1 = p.2) = ∑ v ∈ μV.supp, (μV.w v) ^ 2 := by
        unfold FinDist.prob μV2 FinDist.prod
        dsimp only
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.sum_eq_single v]
        · simp [sq]
        · intro v' _ hne; simp [hne.symm]
        · intro hnot; exact (hnot hv).elim
      have hsum := μV2.prob_add_prob_not (fun p => p.1 = p.2)
      linarith
    rw [hqeq]
    exact optErr_le_one_sub_sum_sq μV
  -- Lower bound `pU^2 ≤ 9 * qU * LHS_U` and `pV^2 ≤ 9 * qV * LHS_V`
  have hlow_gen : ∀ (A B : FinDist ℤ),
      ((A.prod A).prod (B.prod B)).prob (fun t => t.1.1 ≠ t.1.2 ∧ |t.2.1 - t.2.2| ≤ |t.1.1 - t.1.2|) ^ 2 ≤
      9 * (A.prod A).prob (fun p => p.1 ≠ p.2) *
      (∑ u ∈ A.supp, ∑ u' ∈ A.supp, A.w u * A.w u' * (tvDist (B.map (· + u)) (B.map (· + u'))) ^ 2) := by
    intro A B
    let A2 := A.prod A
    let B2 := B.prod B
    have hp_eq : (A2.prod B2).prob (fun t => t.1.1 ≠ t.1.2 ∧ |t.2.1 - t.2.2| ≤ |t.1.1 - t.1.2|) =
        ∑ p ∈ A2.supp.filter (fun p => p.1 ≠ p.2),
          A2.w p * B2.prob (fun q => |q.1 - q.2| ≤ |p.1 - p.2|) := by
      unfold FinDist.prob FinDist.prod
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hne : p.1 ≠ p.2
      · rw [ite_eq_left_iff.mpr (fun h => (h hne).elim), Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by by_cases hle : |q.1 - q.2| ≤ |p.1 - p.2| <;> simp [hne, hle]
      · rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)]
        exact Finset.sum_eq_zero fun q _ => by simp [hne]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (A2.supp.filter (fun p => p.1 ≠ p.2))
      (fun p => Real.sqrt (A2.w p))
      (fun p => Real.sqrt (A2.w p) * B2.prob (fun q => |q.1 - q.2| ≤ |p.1 - p.2|))
    have hL : ∑ p ∈ A2.supp.filter (fun p => p.1 ≠ p.2),
        Real.sqrt (A2.w p) * (Real.sqrt (A2.w p) * B2.prob (fun q => |q.1 - q.2| ≤ |p.1 - p.2|)) =
        (A2.prod B2).prob (fun t => t.1.1 ≠ t.1.2 ∧ |t.2.1 - t.2.2| ≤ |t.1.1 - t.1.2|) := by
      rw [hp_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (A2.w_nonneg p)]
    have hR1 : ∑ p ∈ A2.supp.filter (fun p => p.1 ≠ p.2), (Real.sqrt (A2.w p)) ^ 2 =
        A2.prob (fun p => p.1 ≠ p.2) := by
      unfold FinDist.prob
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp [Real.sq_sqrt (A2.w_nonneg p)]
    have hR2 : ∑ p ∈ A2.supp.filter (fun p => p.1 ≠ p.2),
        (Real.sqrt (A2.w p) * B2.prob (fun q => |q.1 - q.2| ≤ |p.1 - p.2|)) ^ 2 ≤
        9 * ∑ u ∈ A.supp, ∑ u' ∈ A.supp, A.w u * A.w u' * (tvDist (B.map (· + u)) (B.map (· + u'))) ^ 2 := by
      have hterm : ∀ p ∈ A2.supp.filter (fun p => p.1 ≠ p.2),
          (Real.sqrt (A2.w p) * B2.prob (fun q => |q.1 - q.2| ≤ |p.1 - p.2|)) ^ 2 ≤
          9 * (A2.w p * (tvDist (B.map (· + p.1)) (B.map (· + p.2))) ^ 2) := by
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        have ht1 : (1 : ℤ) ≤ |p.1 - p.2| := by
          have : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
          omega
        have hhl := halfline_tv_lower B ht1
        rw [← tvDist_translate_pair B p.1 p.2] at hhl
        rw [mul_pow, Real.sq_sqrt (A2.w_nonneg p)]
        have hbp_nn : 0 ≤ B2.prob (fun q => |q.1 - q.2| ≤ |p.1 - p.2|) := B2.prob_nonneg _
        have hsq : B2.prob (fun q => |q.1 - q.2| ≤ |p.1 - p.2|) ^ 2 ≤
            (3 * tvDist (B.map (· + p.1)) (B.map (· + p.2))) ^ 2 :=
          pow_le_pow_left₀ hbp_nn hhl 2
        have hAw := A2.w_nonneg p
        nlinarith
      calc ∑ p ∈ A2.supp.filter (fun p => p.1 ≠ p.2),
            (Real.sqrt (A2.w p) * B2.prob (fun q => |q.1 - q.2| ≤ |p.1 - p.2|)) ^ 2
          ≤ ∑ p ∈ A2.supp.filter (fun p => p.1 ≠ p.2),
              9 * (A2.w p * (tvDist (B.map (· + p.1)) (B.map (· + p.2))) ^ 2) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ p ∈ A2.supp, 9 * (A2.w p * (tvDist (B.map (· + p.1)) (B.map (· + p.2))) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun p _ _ => mul_nonneg (by norm_num) (mul_nonneg (A2.w_nonneg p) (sq_nonneg _)))
        _ = 9 * ∑ u ∈ A.supp, ∑ u' ∈ A.supp, A.w u * A.w u' * (tvDist (B.map (· + u)) (B.map (· + u'))) ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_product _ _ _
    rw [hL, hR1] at hcs
    have hq_nn : 0 ≤ A2.prob (fun p => p.1 ≠ p.2) := A2.prob_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hR2 hq_nn
    linarith
  have hlowU : pU ^ 2 ≤ 9 * qU * (4 * (mutualInfo μ + mutualInfo μUS)) := by
    have h1 := hlow_gen μU μV
    have hq_nn : 0 ≤ qU := μU2.prob_nonneg _
    nlinarith [hU_up]
  have hlowV : pV ^ 2 ≤ 9 * qV * (4 * (mutualInfo μ + mutualInfo μVS)) := by
    have h1 := hlow_gen μV μU
    have hpV_eq : ((μV.prod μV).prod (μU.prod μU)).prob
        (fun t => t.1.1 ≠ t.1.2 ∧ |t.2.1 - t.2.2| ≤ |t.1.1 - t.1.2|) = pV := by
      dsimp only [pV, μ4, μU2, μV2]
      unfold FinDist.prob FinDist.prod
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter,
          Finset.sum_product (μV.supp ×ˢ μV.supp) (μU.supp ×ˢ μU.supp),
          Finset.sum_product (μU.supp ×ˢ μU.supp) (μV.supp ×ˢ μV.supp),
          Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : b.1 ≠ b.2 ∧ |a.1 - a.2| ≤ |b.1 - b.2|
      · simp [h]; ring
      · simp [h]
    rw [hpV_eq] at h1
    have hq_nn : 0 ≤ qV := μV2.prob_nonneg _
    nlinarith [hV_up]
  -- Show `pU + pV ≥ (qU + qV) / 2`!
  have hpU_plus_pV : (qU + qV) / 2 ≤ pU + pV := by
    have hgeU : qU ≤ pU + pV := by
      have hqU_lift : qU = μ4.prob (fun t => t.1.1 ≠ t.1.2) := by
        dsimp only [qU, μ4]
        unfold FinDist.prob FinDist.prod
        dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : p.1 ≠ p.2
        · simp [h, ← Finset.mul_sum, μV2.sum_w]
        · simp [h]
      rw [hqU_lift]
      dsimp only [pU, pV]
      unfold FinDist.prob
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      have hw := μ4.w_nonneg t
      by_cases h1 : t.1.1 ≠ t.1.2
      · by_cases hle : |t.2.1 - t.2.2| ≤ |t.1.1 - t.1.2|
        · simp [h1, hle]; split_ifs <;> linarith
        · have h2 : t.2.1 ≠ t.2.2 := by intro heq; rw [heq, sub_self, abs_zero] at hle; exact hle (abs_nonneg _)
          have hle2 : |t.1.1 - t.1.2| ≤ |t.2.1 - t.2.2| := le_of_not_ge hle
          simp [h1, h2, hle, hle2]
      · simp [h1]; split_ifs <;> linarith
    have hgeV : qV ≤ pU + pV := by
      have hqV_lift : qV = μ4.prob (fun t => t.2.1 ≠ t.2.2) := by
        dsimp only [qV, μ4]
        unfold FinDist.prob FinDist.prod
        dsimp only
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : q.1 ≠ q.2
        · simp [h, ← Finset.sum_mul, μU2.sum_w]
        · simp [h]
      rw [hqV_lift]
      dsimp only [pU, pV]
      unfold FinDist.prob
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      have hw := μ4.w_nonneg t
      by_cases h2 : t.2.1 ≠ t.2.2
      · by_cases hle : |t.1.1 - t.1.2| ≤ |t.2.1 - t.2.2|
        · simp [h2, hle]; split_ifs <;> linarith
        · have h1 : t.1.1 ≠ t.1.2 := by intro heq; rw [heq, sub_self, abs_zero] at hle; exact hle (abs_nonneg _)
          have hle1 : |t.2.1 - t.2.2| ≤ |t.1.1 - t.1.2| := le_of_not_ge hle
          simp [h1, h2, hle, hle1]
      · simp [h2]; split_ifs <;> linarith
    linarith
  -- Combine `pU^2 ≤ 36 qU * I_U`, `pV^2 ≤ 36 qV * I_V`, and `(qU + qV)/2 ≤ pU + pV`!
  set IU := mutualInfo μ + mutualInfo μUS
  set IV := mutualInfo μ + mutualInfo μVS
  have hIU_nn : 0 ≤ IU := add_nonneg (mutualInfo_nonneg _) (mutualInfo_nonneg _)
  have hIV_nn : 0 ≤ IV := add_nonneg (mutualInfo_nonneg _) (mutualInfo_nonneg _)
  have hqU_nn : 0 ≤ qU := μU2.prob_nonneg _
  have hqV_nn : 0 ≤ qV := μV2.prob_nonneg _
  have hpU_nn : 0 ≤ pU := μ4.prob_nonneg _
  have hpV_nn : 0 ≤ pV := μ4.prob_nonneg _
  -- `(pU + pV)^2 ≤ (√(36 qU IU) + √(36 qV IV))^2 ≤ 36 (qU + qV) (IU + IV)` by Cauchy-Schwarz!
  have hpU_le : pU ≤ Real.sqrt (36 * qU * IU) := by
    rw [← Real.sqrt_sq hpU_nn]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpV_le : pV ≤ Real.sqrt (36 * qV * IV) := by
    rw [← Real.sqrt_sq hpV_nn]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcs_2 : (Real.sqrt (36 * qU * IU) + Real.sqrt (36 * qV * IV)) ^ 2 ≤
      36 * (qU + qV) * (IU + IV) := by
    have ha : 0 ≤ 36 * qU * IU := by positivity
    have hb : 0 ≤ 36 * qV * IV := by positivity
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    -- `2 √(36 qU IU) √(36 qV IV) ≤ 36 qU IV + 36 qV IU` by AM-GM!
    have hamgm : 2 * Real.sqrt (36 * qU * IU) * Real.sqrt (36 * qV * IV) ≤
        36 * qU * IV + 36 * qV * IU := by
      have hprod : Real.sqrt (36 * qU * IU) * Real.sqrt (36 * qV * IV) =
          Real.sqrt (36 * qU * IV) * Real.sqrt (36 * qV * IU) := by
        rw [← Real.sqrt_mul ha, ← Real.sqrt_mul (by positivity : 0 ≤ 36 * qU * IV)]
        congr 1; ring
      rw [mul_assoc, hprod]
      have hsq := sq_nonneg (Real.sqrt (36 * qU * IV) - Real.sqrt (36 * qV * IU))
      rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
      linarith
    linarith
  have hmain_sq : ((qU + qV) / 2) ^ 2 ≤ 36 * (qU + qV) * (IU + IV) := by
    calc ((qU + qV) / 2) ^ 2 ≤ (pU + pV) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hpU_plus_pV 2
      _ ≤ (Real.sqrt (36 * qU * IU) + Real.sqrt (36 * qV * IV)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ ≤ 36 * (qU + qV) * (IU + IV) := hcs_2
  have hq_bound : qU + qV ≤ 144 * (IU + IV) := by
    by_cases h0 : qU + qV = 0
    · rw [h0]; positivity
    · have hpos : 0 < qU + qV := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      nlinarith
  have hIeq : IU + IV = 2 * mutualInfo μ + mutualInfo μUS + mutualInfo μVS := by ring
  linarith

end CorrelatedIntAdd

section FourTermRelation

/-- **Lemma 7.3 (Four-term additive relation entropy surplus, eq. (7.4) / (254))**:
For `B = (B₁, B₂, B₃, B₄) ∈ ℤ⁴` satisfying `B₁ + B₄ = B₂ + B₃`,
`∑_{i=1}^4 (∑_{j≠i} H(B_j) - H(B)) ≥ (a(B₁) + a(B₄)) / 144`. -/
theorem four_term_entropy_surplus (μ : FinDist (ℤ × ℤ × ℤ × ℤ))
    (hrel : ∀ b ∈ μ.supp, b.1 + b.2.2.2 = b.2.1 + b.2.2.1) :
    let B1 := μ.map (fun b => b.1)
    let B2 := μ.map (fun b => b.2.1)
    let B3 := μ.map (fun b => b.2.2.1)
    let B4 := μ.map (fun b => b.2.2.2)
    (optErr B1 + optErr B4) / 144 ≤
      3 * (entropy B1 + entropy B2 + entropy B3 + entropy B4) - 4 * entropy μ := by
  intro B1 B2 B3 B4
  let μ14 := μ.map (fun b => (b.1, b.2.2.2))
  have h72 := correlated_int_add_entropy μ14
  -- Match marginals of `μ14` with `B1, B4`
  have hB1 : ∀ x, (μ14.map Prod.fst).w x = B1.w x := fun x => μ.map_comp_w _ _ x
  have hB4 : ∀ x, (μ14.map Prod.snd).w x = B4.w x := fun x => μ.map_comp_w _ _ x
  have hopt1 : optErr (μ14.map Prod.fst) = optErr B1 := by
    unfold optErr
    have hs : (μ14.map Prod.fst).supp = B1.supp := by
      ext x; simp only [μ14, B1, FinDist.map, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hc⟩ => ⟨b, hb, hc⟩, fun ⟨b, hb, hc⟩ => ⟨_, ⟨b, hb, rfl⟩, hc⟩⟩
    congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun x hx => ?_
      rw [hB1 x]; exact Finset.le_sup' B1.w (hs ▸ hx)
    · refine Finset.sup'_le _ _ fun x hx => ?_
      rw [← hB1 x]; exact Finset.le_sup' (μ14.map Prod.fst).w (hs.symm ▸ hx)
  have hopt4 : optErr (μ14.map Prod.snd) = optErr B4 := by
    unfold optErr
    have hs : (μ14.map Prod.snd).supp = B4.supp := by
      ext x; simp only [μ14, B4, FinDist.map, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hc⟩ => ⟨b, hb, hc⟩, fun ⟨b, hb, hc⟩ => ⟨_, ⟨b, hb, rfl⟩, hc⟩⟩
    congr 1
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun x hx => ?_
      rw [hB4 x]; exact Finset.le_sup' B4.w (hs ▸ hx)
    · refine Finset.sup'_le _ _ fun x hx => ?_
      rw [← hB4 x]; exact Finset.le_sup' (μ14.map Prod.snd).w (hs.symm ▸ hx)
  dsimp only at h72
  rw [hopt1, hopt4] at h72
  -- Show any 3 coordinates determine all 4 on `μ.supp`, hence their joint entropy equals `entropy μ`!
  have hH_drop : ∀ (f : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ),
      Set.InjOn f (μ.supp : Set (ℤ × ℤ × ℤ × ℤ)) → entropy (μ.map f) = entropy μ :=
    fun f hinj => entropy_map_of_injOn μ f hinj
  have h134 : entropy (μ.map (fun b => (b.1, b.2.2.1, b.2.2.2))) = entropy μ := by
    apply hH_drop
    intro a ha b hb heq
    simp only [Prod.mk.injEq] at heq
    have ra := hrel a ha; have rb := hrel b hb
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
    dsimp only at heq ra rb
    rcases heq with ⟨rfl, rfl, rfl⟩
    have : a2 = b2 := by omega
    rw [this]
  have h124 : entropy (μ.map (fun b => (b.1, b.2.1, b.2.2.2))) = entropy μ := by
    apply hH_drop
    intro a ha b hb heq
    simp only [Prod.mk.injEq] at heq
    have ra := hrel a ha; have rb := hrel b hb
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
    dsimp only at heq ra rb
    rcases heq with ⟨rfl, rfl, rfl⟩
    have : a3 = b3 := by omega
    rw [this]
  have h123 : entropy (μ.map (fun b => (b.1, b.2.1, b.2.2.1))) = entropy μ := by
    apply hH_drop
    intro a ha b hb heq
    simp only [Prod.mk.injEq] at heq
    have ra := hrel a ha; have rb := hrel b hb
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
    dsimp only at heq ra rb
    rcases heq with ⟨rfl, rfl, rfl⟩
    have : a4 = b4 := by omega
    rw [this]
  have h234 : entropy (μ.map (fun b => (b.2.1, b.2.2.1, b.2.2.2))) = entropy μ := by
    apply hH_drop
    intro a ha b hb heq
    simp only [Prod.mk.injEq] at heq
    have ra := hrel a ha; have rb := hrel b hb
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
    dsimp only at heq ra rb
    rcases heq with ⟨rfl, rfl, rfl⟩
    have : a1 = b1 := by omega
    rw [this]
  -- Bound the four mutual info terms by Δ₂, Δ₃, Δ₄, Δ₁!
  -- 1) `I(B1; B4) ≤ Δ₂ = H(B1) + H(B3) + H(B4) - H(μ)`
  have hd2 : mutualInfo μ14 ≤ entropy B1 + entropy B3 + entropy B4 - entropy μ := by
    have hsub := entropy_le_add_marginals (μ.map (fun b => ((b.1, b.2.2.2), b.2.2.1)))
    have e0 : entropy (μ.map (fun b => ((b.1, b.2.2.2), b.2.2.1))) = entropy μ := by
      rw [← h134]
      have hc : entropy ((μ.map (fun b => (b.1, b.2.2.1, b.2.2.2))).map (fun t => ((t.1, t.2.2), t.2.1))) =
          entropy (μ.map (fun b => ((b.1, b.2.2.2), b.2.2.1))) := entropy_map_comp μ _ _
      rw [← hc]
      exact entropy_map_of_injective _ (fun ⟨a1,a3,a4⟩ ⟨b1,b3,b4⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2))
    have e1 : entropy ((μ.map (fun b => ((b.1, b.2.2.2), b.2.2.1))).map Prod.fst) = entropy μ14 :=
      entropy_map_comp μ _ _
    have e2 : entropy ((μ.map (fun b => ((b.1, b.2.2.2), b.2.2.1))).map Prod.snd) = entropy B3 :=
      entropy_map_comp μ _ _
    unfold mutualInfo
    rw [entropy_congr hB1, entropy_congr hB4]
    linarith
  -- 2) `I(B1; B4) ≤ Δ₃ = H(B1) + H(B2) + H(B4) - H(μ)`
  have hd3 : mutualInfo μ14 ≤ entropy B1 + entropy B2 + entropy B4 - entropy μ := by
    have hsub := entropy_le_add_marginals (μ.map (fun b => ((b.1, b.2.2.2), b.2.1)))
    have e0 : entropy (μ.map (fun b => ((b.1, b.2.2.2), b.2.1))) = entropy μ := by
      rw [← h124]
      have hc : entropy ((μ.map (fun b => (b.1, b.2.1, b.2.2.2))).map (fun t => ((t.1, t.2.2), t.2.1))) =
          entropy (μ.map (fun b => ((b.1, b.2.2.2), b.2.1))) := entropy_map_comp μ _ _
      rw [← hc]
      exact entropy_map_of_injective _ (fun ⟨a1,a2,a4⟩ ⟨b1,b2,b4⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2))
    have e1 : entropy ((μ.map (fun b => ((b.1, b.2.2.2), b.2.1))).map Prod.fst) = entropy μ14 :=
      entropy_map_comp μ _ _
    have e2 : entropy ((μ.map (fun b => ((b.1, b.2.2.2), b.2.1))).map Prod.snd) = entropy B2 :=
      entropy_map_comp μ _ _
    unfold mutualInfo
    rw [entropy_congr hB1, entropy_congr hB4]
    linarith
  -- 3) `I(B1; B1 + B4) ≤ I(B1; (B2, B3)) ≤ Δ₄ = H(B1) + H(B2) + H(B3) - H(μ)`
  have hd4 : mutualInfo (μ14.map (fun p => (p.1, p.1 + p.2))) ≤
      entropy B1 + entropy B2 + entropy B3 - entropy μ := by
    -- By data processing: H(B1 | B2, B3) ≤ H(B1 | B2 + B3) = H(B1 | B1 + B4)!
    have hdp := condEntropy_le_of_extra (μ.map (fun b => (b.1, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1)))
    -- Note `(B1, (B2, B3), B2 + B3)` has `H(B1, (B2, B3), B2+B3) = H(B1, B2, B3) = H(μ)`
    have hH_top : entropy ((μ.map (fun b => (b.1, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map
        (fun t => (t.1, (t.2.1, t.2.2)))) = entropy μ := by
      rw [entropy_map_comp, ← h123]
      have hc : entropy ((μ.map (fun b => (b.1, b.2.1, b.2.2.1))).map (fun t => (t.1, ((t.2.1, t.2.2), t.2.1 + t.2.2)))) =
          entropy (μ.map ((fun t => (t.1, (t.2.1, t.2.2))) ∘ (fun b => (b.1, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1)))) :=
        entropy_map_comp μ _ _
      rw [← hc]
      exact entropy_map_of_injective _ (fun ⟨a1,a2,a3⟩ ⟨b1,b2,b3⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1.1 h.2.1.2))
    have hH_mid : entropy (((μ.map (fun b => (b.1, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map
        (fun t => (t.1, (t.2.1, t.2.2)))).map Prod.snd) ≤ entropy B2 + entropy B3 := by
      rw [entropy_map_comp, entropy_map_comp]
      have h23 := entropy_le_add_marginals (μ.map (fun b => (b.2.1, b.2.2.1)))
      have heq : entropy (μ.map ((Prod.snd ∘ fun t => (t.1, (t.2.1, t.2.2))) ∘
          (fun b => (b.1, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1)))) =
          entropy (μ.map (fun b => (b.2.1, b.2.2.1))) := by
        have hc : entropy ((μ.map (fun b => (b.2.1, b.2.2.1))).map (fun p => (p, p.1 + p.2))) =
            entropy (μ.map ((fun p => (p, p.1 + p.2)) ∘ fun b => (b.2.1, b.2.2.1))) :=
          entropy_map_comp μ _ _
        change entropy (μ.map ((fun p => (p, p.1 + p.2)) ∘ fun b => (b.2.1, b.2.2.1))) = _
        rw [← hc]
        exact entropy_map_of_injective _ (fun p1 p2 h => (Prod.mk.inj h).1)
      have hm1 : entropy ((μ.map (fun b => (b.2.1, b.2.2.1))).map Prod.fst) = entropy B2 := entropy_map_comp μ _ _
      have hm2 : entropy ((μ.map (fun b => (b.2.1, b.2.2.1))).map Prod.snd) = entropy B3 := entropy_map_comp μ _ _
      linarith
    -- Match `(B1, B2 + B3)` with `(B1, B1 + B4)` using `hrel`!
    have hS_eq : ∀ x, ((μ.map (fun b => (b.1, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map
        (fun t => (t.1, t.2.2))).w x = (μ14.map (fun p => (p.1, p.1 + p.2))).w x := by
      intro x
      rw [FinDist.map_comp_w, FinDist.map_comp_w]
      simp only [FinDist.map, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hrb := hrel b hb
      have heq : ((b.1, b.2.1 + b.2.2.1) = x) ↔ ((b.1, b.1 + b.2.2.2) = x) := by rw [hrb]
      by_cases h : (b.1, b.2.1 + b.2.2.1) = x
      · simp [h, heq.mp h]
      · simp [h, mt heq.mpr h]
    have hH_rhs : condEntropy ((μ.map (fun b => (b.1, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map
        (fun t => (t.1, t.2.2))) = condEntropy (μ14.map (fun p => (p.1, p.1 + p.2))) := by
      unfold condEntropy
      have e1 : entropy ((μ.map (fun b => (b.1, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map (fun t => (t.1, t.2.2))) =
          entropy (μ14.map (fun p => (p.1, p.1 + p.2))) := entropy_congr hS_eq
      have e2 : entropy (((μ.map (fun b => (b.1, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map (fun t => (t.1, t.2.2))).map Prod.snd) =
          entropy ((μ14.map (fun p => (p.1, p.1 + p.2))).map Prod.snd) := by
        refine entropy_congr fun s => ?_
        rw [FinDist.map_comp_w, FinDist.map_comp_w, FinDist.map_comp_w, FinDist.map_comp_w]
        simp only [FinDist.map, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hrb := hrel b hb
        simp only [Function.comp_apply]
        by_cases h : b.2.1 + b.2.2.1 = s
        · simp [h, hrb.trans h]
        · simp [h, show b.1 + b.2.2.2 ≠ s by rw [hrb]; exact h]
      linarith
    rw [mutualInfo_eq_sub_condEntropy]
    have hm1 : entropy ((μ14.map (fun p => (p.1, p.1 + p.2))).map Prod.fst) = entropy B1 := by
      rw [entropy_map_comp, entropy_map_comp]; rfl
    rw [hH_rhs] at hdp
    unfold condEntropy at hdp ⊢
    linarith
  -- 4) `I(B4; B1 + B4) ≤ I(B4; (B2, B3)) ≤ Δ₁ = H(B2) + H(B3) + H(B4) - H(μ)`
  have hd1 : mutualInfo (μ14.map (fun p => (p.2, p.1 + p.2))) ≤
      entropy B2 + entropy B3 + entropy B4 - entropy μ := by
    have hdp := condEntropy_le_of_extra (μ.map (fun b => (b.2.2.2, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1)))
    have hH_top : entropy ((μ.map (fun b => (b.2.2.2, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map
        (fun t => (t.1, (t.2.1, t.2.2)))) = entropy μ := by
      rw [entropy_map_comp, ← h234]
      have hc : entropy ((μ.map (fun b => (b.2.1, b.2.2.1, b.2.2.2))).map (fun t => (t.2.2, ((t.1, t.2.1), t.1 + t.2.1)))) =
          entropy (μ.map ((fun t => (t.1, (t.2.1, t.2.2))) ∘ (fun b => (b.2.2.2, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1)))) :=
        entropy_map_comp μ _ _
      rw [← hc]
      exact entropy_map_of_injective _ (fun ⟨a2,a3,a4⟩ ⟨b2,b3,b4⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1.1 (Prod.ext h.2.1.2 h.1))
    have hH_mid : entropy (((μ.map (fun b => (b.2.2.2, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map
        (fun t => (t.1, (t.2.1, t.2.2)))).map Prod.snd) ≤ entropy B2 + entropy B3 := by
      rw [entropy_map_comp, entropy_map_comp]
      have h23 := entropy_le_add_marginals (μ.map (fun b => (b.2.1, b.2.2.1)))
      have heq : entropy (μ.map ((Prod.snd ∘ fun t => (t.1, (t.2.1, t.2.2))) ∘
          (fun b => (b.2.2.2, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1)))) =
          entropy (μ.map (fun b => (b.2.1, b.2.2.1))) := by
        have hc : entropy ((μ.map (fun b => (b.2.1, b.2.2.1))).map (fun p => (p, p.1 + p.2))) =
            entropy (μ.map ((fun p => (p, p.1 + p.2)) ∘ fun b => (b.2.1, b.2.2.1))) :=
          entropy_map_comp μ _ _
        change entropy (μ.map ((fun p => (p, p.1 + p.2)) ∘ fun b => (b.2.1, b.2.2.1))) = _
        rw [← hc]
        exact entropy_map_of_injective _ (fun p1 p2 h => (Prod.mk.inj h).1)
      have hm1 : entropy ((μ.map (fun b => (b.2.1, b.2.2.1))).map Prod.fst) = entropy B2 := entropy_map_comp μ _ _
      have hm2 : entropy ((μ.map (fun b => (b.2.1, b.2.2.1))).map Prod.snd) = entropy B3 := entropy_map_comp μ _ _
      linarith
    have hS_eq : ∀ x, ((μ.map (fun b => (b.2.2.2, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map
        (fun t => (t.1, t.2.2))).w x = (μ14.map (fun p => (p.2, p.1 + p.2))).w x := by
      intro x
      rw [FinDist.map_comp_w, FinDist.map_comp_w]
      simp only [FinDist.map, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hrb := hrel b hb
      have heq : ((b.2.2.2, b.2.1 + b.2.2.1) = x) ↔ ((b.2.2.2, b.1 + b.2.2.2) = x) := by rw [hrb]
      by_cases h : (b.2.2.2, b.2.1 + b.2.2.1) = x
      · simp [h, heq.mp h]
      · simp [h, mt heq.mpr h]
    have hH_rhs : condEntropy ((μ.map (fun b => (b.2.2.2, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map
        (fun t => (t.1, t.2.2))) = condEntropy (μ14.map (fun p => (p.2, p.1 + p.2))) := by
      unfold condEntropy
      have e1 : entropy ((μ.map (fun b => (b.2.2.2, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map (fun t => (t.1, t.2.2))) =
          entropy (μ14.map (fun p => (p.2, p.1 + p.2))) := entropy_congr hS_eq
      have e2 : entropy (((μ.map (fun b => (b.2.2.2, (b.2.1, b.2.2.1), b.2.1 + b.2.2.1))).map (fun t => (t.1, t.2.2))).map Prod.snd) =
          entropy ((μ14.map (fun p => (p.2, p.1 + p.2))).map Prod.snd) := by
        refine entropy_congr fun s => ?_
        rw [FinDist.map_comp_w, FinDist.map_comp_w, FinDist.map_comp_w, FinDist.map_comp_w]
        simp only [FinDist.map, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hrb := hrel b hb
        simp only [Function.comp_apply]
        by_cases h : b.2.1 + b.2.2.1 = s
        · simp [h, hrb.trans h]
        · simp [h, show b.1 + b.2.2.2 ≠ s by rw [hrb]; exact h]
      linarith
    rw [mutualInfo_eq_sub_condEntropy]
    have hm4 : entropy ((μ14.map (fun p => (p.2, p.1 + p.2))).map Prod.fst) = entropy B4 := by
      rw [entropy_map_comp, entropy_map_comp]; rfl
    rw [hH_rhs] at hdp
    unfold condEntropy at hdp ⊢
    linarith
  linarith

end FourTermRelation

section FourthProductGain

variable {L : Type*}

/-- Expected conditional optimal prediction error `E_{y}[a(X | Y = y)]` of `X` given `Y`. -/
noncomputable def condOptErr {α β : Type*} (μ : FinDist (α × β)) : ℝ :=
  ∑ b ∈ (μ.map Prod.snd).supp,
    if hb : 0 < (μ.map Prod.snd).w b then
      (μ.map Prod.snd).w b * optErr (μ.fiber b hb)
    else 0

/-- Express `1 - condOptErr ν` as the sum over fibers of the maximum joint atom probability. -/
lemma one_sub_condOptErr_eq_sum_sup {α β : Type*} (ν : FinDist (α × β)) :
    1 - condOptErr ν =
      ∑ b ∈ (ν.map Prod.snd).supp,
        if hb : 0 < (ν.map Prod.snd).w b then
          ((ν.fiber b hb).supp.sup' (ν.fiber b hb).supp_nonempty (fun a => ν.w (a, b)))
        else 0 := by
  unfold condOptErr
  rw [← (ν.map Prod.snd).sum_w, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · unfold optErr
    rw [mul_sub, mul_one, sub_sub_cancel]
    have hsup : (ν.map Prod.snd).w b *
        ((ν.fiber b hb).supp.sup' (ν.fiber b hb).supp_nonempty (ν.fiber b hb).w) =
        (ν.fiber b hb).supp.sup' (ν.fiber b hb).supp_nonempty (fun a => ν.w (a, b)) := by
      apply le_antisymm
      · rw [mul_comm, ← le_div_iff₀ hb]
        refine Finset.sup'_le _ _ fun a ha => ?_
        change ν.w (a, b) / (ν.map Prod.snd).w b ≤ _
        exact div_le_div_of_nonneg_right (Finset.le_sup' (fun x => ν.w (x, b)) ha) (le_of_lt hb)
      · refine Finset.sup'_le _ _ fun a ha => ?_
        have hEq : ν.w (a, b) = (ν.map Prod.snd).w b * (ν.fiber b hb).w a := by
          change ν.w (a, b) = (ν.map Prod.snd).w b * (ν.w (a, b) / (ν.map Prod.snd).w b)
          rw [mul_div_cancel₀ _ (ne_of_gt hb)]
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (ν.fiber b hb).w ha) (le_of_lt hb)
    exact hsup
  · have h0 : (ν.map Prod.snd).w b = 0 := le_antisymm (not_lt.mp hb) ((ν.map Prod.snd).w_nonneg b)
    linarith

/-- For any `a, b`, the joint mass `ν.w (a, b)` is bounded by the fiber max-mass term. -/
lemma joint_w_le_fiber_sup {α β : Type*} (ν : FinDist (α × β)) (a : α) (b : β) :
    ν.w (a, b) ≤
      if hb : 0 < (ν.map Prod.snd).w b then
        (ν.fiber b hb).supp.sup' (ν.fiber b hb).supp_nonempty (fun x => ν.w (x, b))
      else 0 := by
  by_cases hb : 0 < (ν.map Prod.snd).w b
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    by_cases hmem : (a, b) ∈ ν.supp
    · have ha : a ∈ (ν.fiber b hb).supp := by
        simp only [FinDist.fiber, Finset.mem_image, Finset.mem_filter]
        exact ⟨(a, b), ⟨hmem, rfl⟩, rfl⟩
      exact Finset.le_sup' (fun x => ν.w (x, b)) ha
    · rw [ν.w_zero_of_not_mem (a, b) hmem]
      obtain ⟨x₀, hx₀⟩ := (ν.fiber b hb).supp_nonempty
      exact le_trans (ν.w_nonneg (x₀, b)) (Finset.le_sup' (fun x => ν.w (x, b)) hx₀)
  · rw [dite_eq_right_of_eq_false (eq_false hb)]
    have h0 : (ν.map Prod.snd).w b = 0 := le_antisymm (not_lt.mp hb) ((ν.map Prod.snd).w_nonneg b)
    by_cases hmem : (a, b) ∈ ν.supp
    · have hle : ν.w (a, b) ≤ (ν.map Prod.snd).w b := by
        simp only [FinDist.map, Finset.sum_filter]
        have := Finset.single_le_sum
          (f := fun p => if p.2 = b then ν.w p else 0)
          (fun p _ => by split_ifs <;> [exact ν.w_nonneg p; exact le_rfl]) hmem
        simpa using this
      linarith
    · rw [ν.w_zero_of_not_mem (a, b) hmem]

/-- Data processing for `condOptErr`: coarsening the conditioning variable via `g : β → γ`
can only increase the expected optimal prediction error. -/
lemma condOptErr_le_of_map_snd {α β γ : Type*} (μ : FinDist (α × β)) (g : β → γ) :
    condOptErr μ ≤ condOptErr (μ.map (fun p => (p.1, g p.2))) := by
  let ν := μ.map (fun p => (p.1, g p.2))
  suffices h : 1 - condOptErr ν ≤ 1 - condOptErr μ by linarith
  rw [one_sub_condOptErr_eq_sum_sup ν, one_sub_condOptErr_eq_sum_sup μ]
  -- Partition `(μ.map Prod.snd).supp` by fibers of `g`
  let fB : β → ℝ := fun b =>
    if hb : 0 < (μ.map Prod.snd).w b then
      (μ.fiber b hb).supp.sup' (μ.fiber b hb).supp_nonempty (fun x => μ.w (x, b))
    else 0
  have hpart : ∑ b ∈ (μ.map Prod.snd).supp, fB b =
      ∑ c ∈ (ν.map Prod.snd).supp, ∑ b ∈ (μ.map Prod.snd).supp.filter (fun b => g b = c), fB b := by
    have hmaps : ∀ b ∈ (μ.map Prod.snd).supp, g b ∈ (ν.map Prod.snd).supp := by
      intro b hb
      simp only [FinDist.map, Finset.mem_image] at hb ⊢
      rcases hb with ⟨p, hp, rfl⟩
      refine ⟨(p.1, g p.2), ?_, rfl⟩
      simp only [ν, FinDist.map, Finset.mem_image]
      exact ⟨p, hp, rfl⟩
    exact (Finset.sum_fiberwise_of_maps_to hmaps fB).symm
  rw [hpart]
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs with hc
  · refine Finset.sup'_le _ _ fun a _ => ?_
    -- Rewrite `ν.w (a, c)` as `∑ b ∈ (μ.map Prod.snd).supp with g b = c, μ.w (a, b)`
    have hνw : ν.w (a, c) = ∑ b ∈ (μ.map Prod.snd).supp.filter (fun b => g b = c), μ.w (a, b) := by
      simp only [ν, FinDist.map]
      rw [Finset.sum_filter, Finset.sum_filter]
      have hmaps : ∀ p ∈ μ.supp, p.2 ∈ (μ.map Prod.snd).supp := fun p hp =>
        Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hfib := Finset.sum_fiberwise_of_maps_to hmaps
        (fun p => if (p.1, g p.2) = (a, c) then μ.w p else 0)
      trans (∑ b ∈ (μ.map Prod.snd).supp, ∑ p ∈ μ.supp.filter (fun p => p.2 = b),
          if (p.1, g p.2) = (a, c) then μ.w p else 0)
      · rw [hfib]
        exact Finset.sum_congr rfl fun p _ => by by_cases h : (p.1, g p.2) = (a, c) <;> simp [h]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hgb : g b = c
      · rw [ite_eq_left_iff.mpr (fun h => (h hgb).elim)]
        rw [Finset.sum_filter]
        by_cases hmem : (a, b) ∈ μ.supp
        · rw [Finset.sum_eq_single (a, b)]
          · simp [hgb]
          · rintro ⟨a', b'⟩ _ hne
            by_cases hb' : b' = b
            · subst hb'
              have ha' : a' ≠ a := fun h => hne (by rw [h])
              simp [ha']
            · simp [hb']
          · intro hnot; exact (hnot hmem).elim
        · rw [μ.w_zero_of_not_mem (a, b) hmem]
          refine Finset.sum_eq_zero fun p hp => ?_
          by_cases hb' : p.2 = b
          · by_cases ha' : p.1 = a
            · exfalso; exact hmem (by rcases p with ⟨p1, p2⟩; dsimp only at ha' hb'; rw [← ha', ← hb']; exact hp)
            · simp [hb', ha']
          · simp [hb']
      · rw [ite_eq_right_iff.mpr (fun h => (hgb h).elim), Finset.sum_filter]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hb' : p.2 = b
        · simp [hb', hgb]
        · simp [hb']
    rw [hνw]
    exact Finset.sum_le_sum fun b _ => joint_w_le_fiber_sup μ a b
  · refine Finset.sum_nonneg fun b _ => ?_
    dsimp only [fB]
    split_ifs with hb
    · obtain ⟨x₀, hx₀⟩ := (μ.fiber b hb).supp_nonempty
      exact le_trans (μ.w_nonneg (x₀, b)) (Finset.le_sup' (fun x => μ.w (x, b)) hx₀)
    · exact le_rfl

/-- Data processing for `condEntropy`: coarsening the conditioning variable via `g : β → γ`
can only increase conditional entropy. -/
lemma condEntropy_le_of_map_snd {α β γ : Type*} (μ : FinDist (α × β)) (g : β → γ) :
    condEntropy μ ≤ condEntropy (μ.map (fun p => (p.1, g p.2))) := by
  have h := condEntropy_le_of_extra (μ.map (fun p => (p.1, p.2, g p.2)))
  have hL : condEntropy ((μ.map (fun p => (p.1, p.2, g p.2))).map (fun t => (t.1, (t.2.1, t.2.2)))) =
      condEntropy μ := by
    unfold condEntropy
    have e1 : entropy ((μ.map (fun p => (p.1, p.2, g p.2))).map (fun t => (t.1, (t.2.1, t.2.2)))) =
        entropy μ := by
      rw [entropy_map_comp]
      exact entropy_map_of_injective μ (fun p₁ p₂ hp => by
        simp only [Function.comp_apply, Prod.mk.injEq] at hp
        exact Prod.ext hp.1 hp.2.1)
    have e2 : entropy (((μ.map (fun p => (p.1, p.2, g p.2))).map (fun t => (t.1, (t.2.1, t.2.2)))).map Prod.snd) =
        entropy (μ.map Prod.snd) := by
      rw [entropy_map_comp, entropy_map_comp]
      have hc : entropy ((μ.map Prod.snd).map (fun b => (b, g b))) =
          entropy (μ.map ((fun b => (b, g b)) ∘ Prod.snd)) := entropy_map_comp μ _ _
      change entropy (μ.map ((fun b => (b, g b)) ∘ Prod.snd)) = entropy (μ.map Prod.snd)
      rw [← hc]
      exact entropy_map_of_injective (μ.map Prod.snd) (fun b₁ b₂ hb => (Prod.mk.inj hb).1)
    linarith
  have hR : condEntropy ((μ.map (fun p => (p.1, p.2, g p.2))).map (fun t => (t.1, t.2.2))) =
      condEntropy (μ.map (fun p => (p.1, g p.2))) := by
    unfold condEntropy
    have e1 : entropy ((μ.map (fun p => (p.1, p.2, g p.2))).map (fun t => (t.1, t.2.2))) =
        entropy (μ.map (fun p => (p.1, g p.2))) := entropy_map_comp μ _ _
    have e2 : entropy (((μ.map (fun p => (p.1, p.2, g p.2))).map (fun t => (t.1, t.2.2))).map Prod.snd) =
        entropy ((μ.map (fun p => (p.1, g p.2))).map Prod.snd) := by
      rw [entropy_map_comp, entropy_map_comp, entropy_map_comp]; rfl
    linarith
  linarith

/-- Chain rule for conditional entropy along a list of coordinates `L`. -/
lemma condEntropy_list_chain {Ω ι β γ : Type*} (μ : FinDist Ω)
    (F : Ω → ι → β) (C : Ω → γ) (L : List ι) :
    condEntropy (μ.map (fun ω => (L.map (F ω), C ω))) =
      ∑ t : Fin L.length,
        condEntropy (μ.map (fun ω => (F ω L[t], (C ω, (L.take t.1).map (F ω))))) := by
  induction L using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    unfold condEntropy
    have e1 : entropy (μ.map (fun ω => (([] : List β), C ω))) = entropy (μ.map C) := by
      have hc : entropy ((μ.map C).map (fun c => (([] : List β), c))) =
          entropy (μ.map ((fun c => (([] : List β), c)) ∘ C)) := entropy_map_comp μ _ _
      change entropy (μ.map ((fun c => (([] : List β), c)) ∘ C)) = entropy (μ.map C)
      rw [← hc]
      exact entropy_map_of_injective _ (fun c₁ c₂ h => (Prod.mk.inj h).2)
    have e2 : entropy ((μ.map (fun ω => (([] : List β), C ω))).map Prod.snd) = entropy (μ.map C) :=
      entropy_map_comp μ _ _
    linarith
  | append_singleton L' a ih =>
    have hlen : (L' ++ [a]).length = L'.length + 1 := by simp
    have hsum : ∑ t : Fin (L' ++ [a]).length,
          condEntropy (μ.map (fun ω => (F ω (L' ++ [a])[t], (C ω, ((L' ++ [a]).take t.1).map (F ω))))) =
        (∑ t : Fin L'.length,
          condEntropy (μ.map (fun ω => (F ω L'[t], (C ω, (L'.take t.1).map (F ω)))))) +
        condEntropy (μ.map (fun ω => (F ω a, (C ω, L'.map (F ω))))) := by
      let e : Fin (L'.length + 1) ≃ Fin (L' ++ [a]).length := finCongr hlen.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hidx : (L' ++ [a])[e t.castSucc] = L'[t] := by
          simp [e, List.getElem_append_left t.2]
        have htake : (L' ++ [a]).take (e t.castSucc).1 = L'.take t.1 := by
          simp [e, List.take_append_of_le_length (le_of_lt t.2)]
        simp only [hidx, htake]
      · have hidx : (L' ++ [a])[e (Fin.last L'.length)] = a := by
          simp [e]
        have htake : (L' ++ [a]).take (e (Fin.last L'.length)).1 = L' := by
          simp [e]
        simp only [hidx, htake]
    rw [hsum, ← ih]
    -- Now verify chain rule: `H(L' ++ [a] | C) = H(L' | C) + H(a | C, L')`
    unfold condEntropy
    have h1 : entropy (μ.map (fun ω => ((L' ++ [a]).map (F ω), C ω))) =
        entropy (μ.map (fun ω => (F ω a, (C ω, L'.map (F ω))))) := by
      have hc : entropy ((μ.map (fun ω => (F ω a, (C ω, L'.map (F ω))))).map
          (fun t => (t.2.2 ++ [t.1], t.2.1))) =
          entropy (μ.map (fun ω => ((L' ++ [a]).map (F ω), C ω))) := by
        rw [entropy_map_comp]
        refine entropy_congr fun x => ?_
        have hfn : (fun t : β × γ × List β => (t.2.2 ++ [t.1], t.2.1)) ∘
            (fun ω => (F ω a, (C ω, L'.map (F ω)))) =
            fun ω => ((L' ++ [a]).map (F ω), C ω) := by
          ext ω <;> simp
        rw [hfn]
      rw [← hc]
      exact entropy_map_of_injective _ (fun ⟨b₁, c₁, l₁⟩ ⟨b₂, c₂, l₂⟩ h => by
        simp only [Prod.mk.injEq] at h
        have hlen : l₁.length = l₂.length := by
          have := congrArg List.length h.1; simp at this; exact this
        have hinj := List.append_inj h.1 hlen
        have hb : b₁ = b₂ := by simpa using hinj.2
        exact Prod.ext hb (Prod.ext h.2 hinj.1))
    have h2 : entropy ((μ.map (fun ω => (F ω a, (C ω, L'.map (F ω))))).map Prod.snd) =
        entropy (μ.map (fun ω => (L'.map (F ω), C ω))) := by
      rw [entropy_map_comp]
      have hc : entropy ((μ.map (fun ω => (L'.map (F ω), C ω))).map Prod.swap) =
          entropy (μ.map (Prod.swap ∘ fun ω => (L'.map (F ω), C ω))) :=
        entropy_map_comp μ _ _
      change entropy (μ.map (Prod.swap ∘ fun ω => (L'.map (F ω), C ω))) = _
      rw [← hc]
      exact entropy_map_of_injective _ Prod.swap_injective
    have h3 : entropy ((μ.map (fun ω => ((L' ++ [a]).map (F ω), C ω))).map Prod.snd) =
        entropy ((μ.map (fun ω => (L'.map (F ω), C ω))).map Prod.snd) := by
      rw [entropy_map_comp, entropy_map_comp]; rfl
    linarith

/-- Adding an independent random variable in `ℤ` can only increase optimal prediction error,
even under coordinatewise conditioning on a 4-fold i.i.d. sample. -/
lemma condOptErr_iid4_add_ge {Ω γ : Type*} (μ : FinDist Ω) (v : Ω → ℤ) (c : Ω → γ) :
    let μ4 := (μ.prod μ).prod (μ.prod μ)
    let G := fun q : (Ω × Ω) × (Ω × Ω) => (c q.1.1, c q.1.2, c q.2.1, c q.2.2)
    condOptErr (μ.map (fun x => (v x, c x))) ≤
      condOptErr (μ4.map (fun q => (v q.1.1 + v q.2.1, G q))) := by
  intro μ4 G
  let ν1 := μ.map (fun x => (v x, c x))
  let ν4 := μ4.map (fun q => (v q.1.1 + v q.2.1, G q))
  suffices h : 1 - condOptErr ν4 ≤ 1 - condOptErr ν1 by linarith
  rw [one_sub_condOptErr_eq_sum_sup ν4, one_sub_condOptErr_eq_sum_sup ν1]
  let μC := μ.map c
  let M : γ → ℝ := fun cx =>
    if hcx : 0 < (ν1.map Prod.snd).w cx then
      (ν1.fiber cx hcx).supp.sup' (ν1.fiber cx hcx).supp_nonempty (fun u => ν1.w (u, cx))
    else 0
  have hμC_eq : ∀ g, (ν1.map Prod.snd).w g = μC.w g := fun g => μ.map_comp_w _ _ g
  have hsupp_eq : (ν1.map Prod.snd).supp = μC.supp := by
    ext g; simp only [ν1, μC, FinDist.map, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hc⟩ => ⟨x, hx, hc⟩, fun ⟨x, hx, hc⟩ => ⟨_, ⟨x, hx, rfl⟩, hc⟩⟩
  -- For any `s : ℤ` and `g = (cx, cy, cz, cw)`, bound `ν4.w (s, g) ≤ M cx * μC.w cy * μC.w cz * μC.w cw`
  have hpt : ∀ (s : ℤ) (g : γ × γ × γ × γ),
      ν4.w (s, g) ≤ M g.1 * μC.w g.2.1 * μC.w g.2.2.1 * μC.w g.2.2.2 := by
    intro s ⟨cx, cy, cz, cw⟩
    -- Expand `ν4.w (s, (cx, cy, cz, cw))` as a 4-fold sum over `μ.supp`
    have hexp : ν4.w (s, (cx, cy, cz, cw)) =
        (∑ y ∈ μ.supp, if c y = cy then μ.w y else 0) *
        (∑ w ∈ μ.supp, if c w = cw then μ.w w else 0) *
        (∑ z ∈ μ.supp, (if c z = cz then μ.w z else 0) * ν1.w (s - v z, cx)) := by
      simp only [ν4, μ4, G, FinDist.map, FinDist.prod]
      rw [Finset.sum_filter, Finset.sum_product]
      simp_rw [Finset.sum_product]
      -- Simplify `ν1.w (s - v z, cx)` on RHS
      have hν1_sub : ∀ z : Ω, ν1.w (s - v z, cx) =
          ∑ x ∈ μ.supp, if v x + v z = s ∧ c x = cx then μ.w x else 0 := by
        intro z
        simp only [ν1, FinDist.map, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : ((v x, c x) = (s - v z, cx)) ↔ (v x + v z = s ∧ c x = cx) := by
          simp only [Prod.mk.injEq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        by_cases h : v x + v z = s ∧ c x = cx
        · have h1 : v x = s - v z := by omega
          simp [h, h1]
        · simp [h, mt hiff.mp h]
      simp_rw [hν1_sub]
      calc ∑ x ∈ μ.supp, ∑ y ∈ μ.supp, ∑ z ∈ μ.supp, ∑ w ∈ μ.supp,
              (if (v x + v z, c x, c y, c z, c w) = (s, cx, cy, cz, cw) then
                μ.w x * μ.w y * (μ.w z * μ.w w) else 0)
          = ∑ y ∈ μ.supp, ∑ w ∈ μ.supp, ∑ z ∈ μ.supp, ∑ x ∈ μ.supp,
              (if c y = cy then μ.w y else 0) * (if c w = cw then μ.w w else 0) *
              ((if c z = cz then μ.w z else 0) * (if v x + v z = s ∧ c x = cx then μ.w x else 0)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            trans ∑ x ∈ μ.supp, ∑ w ∈ μ.supp, ∑ z ∈ μ.supp,
                (if (v x + v z, c x, c y, c z, c w) = (s, cx, cy, cz, cw) then
                  μ.w x * μ.w y * (μ.w z * μ.w w) else 0)
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
            by_cases h1 : c y = cy <;> by_cases h2 : c w = cw <;>
              by_cases h3 : c z = cz <;> by_cases h4 : v x + v z = s <;> by_cases h5 : c x = cx <;>
              simp [h1, h2, h3, h4, h5]
            ring
        _ = (∑ y ∈ μ.supp, if c y = cy then μ.w y else 0) *
            (∑ w ∈ μ.supp, if c w = cw then μ.w w else 0) *
            (∑ z ∈ μ.supp, (if c z = cz then μ.w z else 0) *
              ∑ x ∈ μ.supp, if v x + v z = s ∧ c x = cx then μ.w x else 0) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul_sum]
    rw [hexp]
    have hcy : ∑ y ∈ μ.supp, (if c y = cy then μ.w y else 0) = μC.w cy := by
      simp [μC, FinDist.map, Finset.sum_filter]
    have hcw : ∑ w ∈ μ.supp, (if c w = cw then μ.w w else 0) = μC.w cw := by
      simp [μC, FinDist.map, Finset.sum_filter]
    have hcz : ∑ z ∈ μ.supp, (if c z = cz then μ.w z else 0) = μC.w cz := by
      simp [μC, FinDist.map, Finset.sum_filter]
    rw [hcy, hcw]
    have hsum_le : ∑ z ∈ μ.supp, (if c z = cz then μ.w z else 0) * ν1.w (s - v z, cx) ≤
        μC.w cz * M cx := by
      calc ∑ z ∈ μ.supp, (if c z = cz then μ.w z else 0) * ν1.w (s - v z, cx)
          ≤ ∑ z ∈ μ.supp, (if c z = cz then μ.w z else 0) * M cx := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
              (joint_w_le_fiber_sup ν1 (s - v z) cx) (by split_ifs <;> [exact μ.w_nonneg z; exact le_rfl])
        _ = (∑ z ∈ μ.supp, if c z = cz then μ.w z else 0) * M cx := (Finset.sum_mul _ _ _).symm
        _ = μC.w cz * M cx := by rw [hcz]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (μC.w_nonneg cy) (μC.w_nonneg cw))
    linarith
  -- Sum over `g ∈ (ν4.map Prod.snd).supp ⊆ μC.supp ×ˢ μC.supp ×ˢ μC.supp ×ˢ μC.supp`
  let S4 := μC.supp ×ˢ (μC.supp ×ˢ (μC.supp ×ˢ μC.supp))
  have hsub : (ν4.map Prod.snd).supp ⊆ S4 := by
    intro g hg
    simp only [ν4, μ4, G, FinDist.map, FinDist.prod, Finset.mem_image, Finset.mem_product] at hg
    rcases hg with ⟨_, ⟨⟨⟨x, y⟩, ⟨z, w⟩⟩, ⟨⟨hx, hy⟩, ⟨hz, hw⟩⟩, rfl⟩, rfl⟩
    simp only [S4, μC, FinDist.map, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩
  have hM_nn : ∀ cx, 0 ≤ M cx := fun cx => by
    dsimp only [M]
    split_ifs with hcx
    · obtain ⟨u₀, hu₀⟩ := (ν1.fiber cx hcx).supp_nonempty
      exact le_trans (ν1.w_nonneg (u₀, cx)) (Finset.le_sup' (fun u => ν1.w (u, cx)) hu₀)
    · exact le_rfl
  calc ∑ g ∈ (ν4.map Prod.snd).supp,
        (if hg : 0 < (ν4.map Prod.snd).w g then
          (ν4.fiber g hg).supp.sup' (ν4.fiber g hg).supp_nonempty (fun s => ν4.w (s, g))
        else 0)
      ≤ ∑ g ∈ (ν4.map Prod.snd).supp, M g.1 * μC.w g.2.1 * μC.w g.2.2.1 * μC.w g.2.2.2 := by
        refine Finset.sum_le_sum fun g _ => ?_
        split_ifs with hg
        · exact Finset.sup'_le _ _ fun s _ => hpt s g
        · exact mul_nonneg (mul_nonneg (mul_nonneg (hM_nn g.1) (μC.w_nonneg g.2.1))
            (μC.w_nonneg g.2.2.1)) (μC.w_nonneg g.2.2.2)
    _ ≤ ∑ g ∈ S4, M g.1 * μC.w g.2.1 * μC.w g.2.2.1 * μC.w g.2.2.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (hM_nn g.1) (μC.w_nonneg g.2.1))
            (μC.w_nonneg g.2.2.1)) (μC.w_nonneg g.2.2.2)
    _ = ∑ cx ∈ μC.supp, M cx := by
        simp only [S4, Finset.sum_product]
        refine Finset.sum_congr rfl fun cx _ => ?_
        calc ∑ cy ∈ μC.supp, ∑ cz ∈ μC.supp, ∑ cw ∈ μC.supp,
                M cx * μC.w cy * μC.w cz * μC.w cw
            = ∑ cy ∈ μC.supp, ∑ cz ∈ μC.supp,
                (M cx * μC.w cy * μC.w cz) * ∑ cw ∈ μC.supp, μC.w cw := by
              refine Finset.sum_congr rfl fun cy _ => Finset.sum_congr rfl fun cz _ =>
                (Finset.mul_sum _ _ _).symm
          _ = ∑ cy ∈ μC.supp, M cx * μC.w cy := by
              refine Finset.sum_congr rfl fun cy _ => ?_
              simp_rw [μC.sum_w, mul_one]
              rw [← Finset.mul_sum, μC.sum_w, mul_one]
          _ = M cx := by
              rw [← Finset.mul_sum, μC.sum_w, mul_one]
    _ = ∑ cx ∈ (ν1.map Prod.snd).supp, M cx := by rw [hsupp_eq]

/-- Equal pointwise probability weights imply equal pushforward weights under any map `f`. -/
lemma map_w_congr {α β : Type*} (μ₁ μ₂ : FinDist α) (f : α → β)
    (h : ∀ a, μ₁.w a = μ₂.w a) (b : β) :
    (μ₁.map f).w b = (μ₂.map f).w b := by
  simp only [FinDist.map, Finset.sum_filter]
  have h1 : ∑ a ∈ μ₁.supp, (if f a = b then μ₁.w a else 0) =
      ∑ a ∈ μ₁.supp ∪ μ₂.supp, (if f a = b then μ₁.w a else 0) :=
    Finset.sum_subset Finset.subset_union_left fun a _ hna => by
      simp [μ₁.w_zero_of_not_mem a hna]
  have h2 : ∑ a ∈ μ₂.supp, (if f a = b then μ₂.w a else 0) =
      ∑ a ∈ μ₁.supp ∪ μ₂.supp, (if f a = b then μ₂.w a else 0) :=
    Finset.sum_subset Finset.subset_union_right fun a _ hna => by
      simp [μ₂.w_zero_of_not_mem a hna]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun a _ => by rw [h a]

/-- Equal pointwise probability weights imply equal `optErr`. -/
lemma optErr_congr {α : Type*} (μ₁ μ₂ : FinDist α) (hw : ∀ a, μ₁.w a = μ₂.w a) :
    optErr μ₁ = optErr μ₂ := by
  unfold optErr
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a _ => ?_
    rw [hw a]
    by_cases hm : a ∈ μ₂.supp
    · exact Finset.le_sup' μ₂.w hm
    · rw [μ₂.w_zero_of_not_mem a hm]
      obtain ⟨x₀, hx₀⟩ := μ₂.supp_nonempty
      exact le_trans (μ₂.w_nonneg x₀) (Finset.le_sup' μ₂.w hx₀)
  · refine Finset.sup'_le _ _ fun a _ => ?_
    rw [← hw a]
    by_cases hm : a ∈ μ₁.supp
    · exact Finset.le_sup' μ₁.w hm
    · rw [μ₁.w_zero_of_not_mem a hm]
      obtain ⟨x₀, hx₀⟩ := μ₁.supp_nonempty
      exact le_trans (μ₁.w_nonneg x₀) (Finset.le_sup' μ₁.w hx₀)

/-- Equal pointwise probability weights imply equal `condEntropy`. -/
lemma condEntropy_congr {α β : Type*} (ν₁ ν₂ : FinDist (α × β))
    (hw : ∀ p, ν₁.w p = ν₂.w p) :
    condEntropy ν₁ = condEntropy ν₂ := by
  unfold condEntropy
  rw [entropy_congr hw, entropy_congr (map_w_congr ν₁ ν₂ Prod.snd hw)]

/-- Equal pointwise probability weights imply equal `condOptErr`. -/
lemma condOptErr_congr {α β : Type*} (ν₁ ν₂ : FinDist (α × β))
    (hw : ∀ p, ν₁.w p = ν₂.w p) :
    condOptErr ν₁ = condOptErr ν₂ := by
  have hw2 : ∀ b, (ν₁.map Prod.snd).w b = (ν₂.map Prod.snd).w b := map_w_congr ν₁ ν₂ Prod.snd hw
  suffices h : 1 - condOptErr ν₁ = 1 - condOptErr ν₂ by linarith
  rw [one_sub_condOptErr_eq_sum_sup ν₁, one_sub_condOptErr_eq_sum_sup ν₂]
  let S := (ν₁.map Prod.snd).supp ∪ (ν₂.map Prod.snd).supp
  have hL : ∑ b ∈ (ν₁.map Prod.snd).supp,
      (if hb : 0 < (ν₁.map Prod.snd).w b then
        (ν₁.fiber b hb).supp.sup' (ν₁.fiber b hb).supp_nonempty (fun a => ν₁.w (a, b)) else 0) =
      ∑ b ∈ S,
      (if hb : 0 < (ν₁.map Prod.snd).w b then
        (ν₁.fiber b hb).supp.sup' (ν₁.fiber b hb).supp_nonempty (fun a => ν₁.w (a, b)) else 0) :=
    Finset.sum_subset Finset.subset_union_left fun b _ hnb => by
      have h0 : (ν₁.map Prod.snd).w b = 0 := (ν₁.map Prod.snd).w_zero_of_not_mem b hnb
      simp [h0]
  have hR : ∑ b ∈ (ν₂.map Prod.snd).supp,
      (if hb : 0 < (ν₂.map Prod.snd).w b then
        (ν₂.fiber b hb).supp.sup' (ν₂.fiber b hb).supp_nonempty (fun a => ν₂.w (a, b)) else 0) =
      ∑ b ∈ S,
      (if hb : 0 < (ν₂.map Prod.snd).w b then
        (ν₂.fiber b hb).supp.sup' (ν₂.fiber b hb).supp_nonempty (fun a => ν₂.w (a, b)) else 0) :=
    Finset.sum_subset Finset.subset_union_right fun b _ hnb => by
      have h0 : (ν₂.map Prod.snd).w b = 0 := (ν₂.map Prod.snd).w_zero_of_not_mem b hnb
      simp [h0]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : 0 < (ν₂.map Prod.snd).w b
  · have hb1 : 0 < (ν₁.map Prod.snd).w b := (hw2 b).symm ▸ hb
    rw [dite_eq_left_of_eq_true (eq_true hb1), dite_eq_left_of_eq_true (eq_true hb)]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun a _ => ?_
      rw [hw (a, b)]
      simpa [dite_eq_left_of_eq_true (eq_true hb)] using joint_w_le_fiber_sup ν₂ a b
    · refine Finset.sup'_le _ _ fun a _ => ?_
      rw [← hw (a, b)]
      simpa [dite_eq_left_of_eq_true (eq_true hb1)] using joint_w_le_fiber_sup ν₁ a b
  · have hb1 : ¬ 0 < (ν₁.map Prod.snd).w b := (hw2 b).symm ▸ hb
    rw [dite_eq_right_of_eq_false (eq_false hb1), dite_eq_right_of_eq_false (eq_false hb)]

/-- Mapping the first coordinate of a joint distribution maps each conditional fiber by `π`. -/
lemma fiber_map_fst_w {α β γ : Type*} (ν : FinDist (α × β)) (π : α → γ)
    (f : β) (hf : 0 < (ν.map Prod.snd).w f)
    (hf' : 0 < ((ν.map (fun p => (π p.1, p.2))).map Prod.snd).w f) (z : γ) :
    ((ν.map (fun p => (π p.1, p.2))).fiber f hf').w z = ((ν.fiber f hf).map π).w z := by
  have hw : ((ν.map (fun p => (π p.1, p.2))).map Prod.snd).w f = (ν.map Prod.snd).w f :=
    ν.map_comp_w _ _ f
  change (ν.map (fun p => (π p.1, p.2))).w (z, f) /
      ((ν.map (fun p => (π p.1, p.2))).map Prod.snd).w f =
    ∑ b ∈ (ν.fiber f hf).supp.filter (fun b => π b = z), ν.w (b, f) / (ν.map Prod.snd).w f
  rw [hw, ← Finset.sum_div]
  congr 1
  simp only [FinDist.map, FinDist.fiber]
  rw [Finset.sum_filter, Finset.sum_filter]
  have hsub_eq : ∑ p ∈ ν.supp, (if (π p.1, p.2) = (z, f) then ν.w p else 0) =
      ∑ p ∈ ν.supp.filter (fun p => p.2 = f), if π p.1 = z then ν.w p else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by by_cases h1 : p.2 = f <;> by_cases h2 : π p.1 = z <;> simp [h1, h2]
  rw [hsub_eq]
  have hinj : Set.InjOn Prod.fst ((ν.supp.filter (fun p => p.2 = f) : Finset (α × β)) : Set (α × β)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_eq : (p.1, f) = p := Prod.ext rfl (Finset.mem_filter.mp hp).2.symm
  rw [hp_eq]

/-- Conditional entropy of `(π X, Y)` expressed via fiber pushforwards of `(X, Y)`. -/
lemma condEntropy_map_fst_eq_sum_fiber {α β γ : Type*} (ν : FinDist (α × β)) (π : α → γ) :
    condEntropy (ν.map (fun p => (π p.1, p.2))) =
      ∑ f ∈ (ν.map Prod.snd).supp,
        if hf : 0 < (ν.map Prod.snd).w f then
          (ν.map Prod.snd).w f * entropy ((ν.fiber f hf).map π)
        else 0 := by
  rw [condEntropy_eq_sum_fiber]
  have hs : ((ν.map (fun p => (π p.1, p.2))).map Prod.snd).supp = (ν.map Prod.snd).supp := by
    ext f; simp only [FinDist.map, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hc⟩ => ⟨p, hp, hc⟩, fun ⟨p, hp, hc⟩ => ⟨_, ⟨p, hp, rfl⟩, hc⟩⟩
  rw [hs]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hw : ((ν.map (fun p => (π p.1, p.2))).map Prod.snd).w f = (ν.map Prod.snd).w f :=
    ν.map_comp_w _ _ f
  by_cases hf : 0 < (ν.map Prod.snd).w f
  · have hf' := hw.symm ▸ hf
    rw [dite_eq_left_of_eq_true (eq_true hf'), dite_eq_left_of_eq_true (eq_true hf)]
    exact congrArg₂ (· * ·) hw (entropy_congr (fiber_map_fst_w ν π f hf hf'))
  · have hf' : ¬ 0 < ((ν.map (fun p => (π p.1, p.2))).map Prod.snd).w f := hw.symm ▸ hf
    rw [dite_eq_right_of_eq_false (eq_false hf'), dite_eq_right_of_eq_false (eq_false hf)]

/-- Conditional optimal prediction error of `(π X, Y)` expressed via fiber pushforwards of `(X, Y)`. -/
lemma condOptErr_map_fst_eq_sum_fiber {α β γ : Type*} (ν : FinDist (α × β)) (π : α → γ) :
    condOptErr (ν.map (fun p => (π p.1, p.2))) =
      ∑ f ∈ (ν.map Prod.snd).supp,
        if hf : 0 < (ν.map Prod.snd).w f then
          (ν.map Prod.snd).w f * optErr ((ν.fiber f hf).map π)
        else 0 := by
  unfold condOptErr
  have hs : ((ν.map (fun p => (π p.1, p.2))).map Prod.snd).supp = (ν.map Prod.snd).supp := by
    ext f; simp only [FinDist.map, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hc⟩ => ⟨p, hp, hc⟩, fun ⟨p, hp, hc⟩ => ⟨_, ⟨p, hp, rfl⟩, hc⟩⟩
  rw [hs]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hw : ((ν.map (fun p => (π p.1, p.2))).map Prod.snd).w f = (ν.map Prod.snd).w f :=
    ν.map_comp_w _ _ f
  by_cases hf : 0 < (ν.map Prod.snd).w f
  · have hf' := hw.symm ▸ hf
    rw [dite_eq_left_of_eq_true (eq_true hf'), dite_eq_left_of_eq_true (eq_true hf)]
    exact congrArg₂ (· * ·) hw (optErr_congr _ _ (fiber_map_fst_w ν π f hf hf'))
  · have hf' : ¬ 0 < ((ν.map (fun p => (π p.1, p.2))).map Prod.snd).w f := hw.symm ▸ hf
    rw [dite_eq_right_of_eq_false (eq_false hf'), dite_eq_right_of_eq_false (eq_false hf)]

/-- Symmetric `(Y, W)` version of `condOptErr_iid4_add_ge`. -/
lemma condOptErr_iid4_add_ge_yw {Ω γ : Type*} (μ : FinDist Ω) (v : Ω → ℤ) (c : Ω → γ) :
    let μ4 := (μ.prod μ).prod (μ.prod μ)
    let G := fun q : (Ω × Ω) × (Ω × Ω) => (c q.1.1, c q.1.2, c q.2.1, c q.2.2)
    condOptErr (μ.map (fun x => (v x, c x))) ≤
      condOptErr (μ4.map (fun q => (v q.1.2 + v q.2.2, G q))) := by
  intro μ4 G
  have h1 := condOptErr_iid4_add_ge μ v c
  dsimp only at h1
  let sw4 : (Ω × Ω) × (Ω × Ω) → (Ω × Ω) × (Ω × Ω) := fun q => ((q.1.2, q.1.1), (q.2.2, q.2.1))
  let swG : γ × γ × γ × γ → γ × γ × γ × γ := fun g => (g.2.1, g.1, g.2.2.2, g.2.2.1)
  have hsw4_law : ∀ q, (μ4.map sw4).w q = μ4.w q := by
    intro ⟨⟨x, y⟩, ⟨z, w⟩⟩
    simp only [μ4, sw4, FinDist.map, FinDist.prod, Finset.sum_filter]
    by_cases hm : ((y, x), (w, z)) ∈ (μ.supp ×ˢ μ.supp) ×ˢ (μ.supp ×ˢ μ.supp)
    · rw [Finset.sum_eq_single ((y, x), (w, z))]
      · simp; ring
      · rintro ⟨⟨a, b⟩, ⟨c', d⟩⟩ _ hne
        have : ((b, a), (d, c')) ≠ ((x, y), (z, w)) := fun h => by
          simp only [Prod.mk.injEq] at h
          exact hne (Prod.ext (Prod.ext h.1.2 h.1.1) (Prod.ext h.2.2 h.2.1))
        simp [this]
      · intro hnot; exact (hnot hm).elim
    · have hnot : ((x, y), (z, w)) ∉ μ4.supp := by
        simp only [μ4, FinDist.prod, Finset.mem_product] at hm ⊢; tauto
      have h0 : μ.w x * μ.w y * (μ.w z * μ.w w) = 0 := μ4.w_zero_of_not_mem _ hnot
      rw [h0]
      exact Finset.sum_eq_zero fun ⟨⟨a, b⟩, ⟨c', d⟩⟩ hab => by
        have : ((b, a), (d, c')) ≠ ((x, y), (z, w)) := fun h => by
          simp only [Prod.mk.injEq] at h
          have hEq : ((y, x), (w, z)) = ((a, b), (c', d)) :=
            Prod.ext (Prod.ext h.1.2.symm h.1.1.symm) (Prod.ext h.2.2.symm h.2.1.symm)
          exact hm (hEq ▸ hab)
        simp [this]
  have hdp1 := condOptErr_le_of_map_snd (μ4.map (fun q => (v q.1.2 + v q.2.2, G q))) swG
  have hdp2 := condOptErr_le_of_map_snd
    ((μ4.map (fun q => (v q.1.2 + v q.2.2, G q))).map (fun p => (p.1, swG p.2))) swG
  have heq_xz : condOptErr ((μ4.map (fun q => (v q.1.2 + v q.2.2, G q))).map (fun p => (p.1, swG p.2))) =
      condOptErr (μ4.map (fun q => (v q.1.1 + v q.2.1, G q))) := by
    refine condOptErr_congr _ _ fun x => ?_
    rw [FinDist.map_comp_w]
    have hcomp : (fun p : ℤ × (γ × γ × γ × γ) => (p.1, swG p.2)) ∘ (fun q => (v q.1.2 + v q.2.2, G q)) =
        (fun q => (v q.1.1 + v q.2.1, G q)) ∘ sw4 := by ext ⟨⟨a, b⟩, ⟨c', d⟩⟩ <;> rfl
    change (μ4.map ((fun p : ℤ × (γ × γ × γ × γ) => (p.1, swG p.2)) ∘ _)).w x = _
    rw [hcomp, ← FinDist.map_comp_w]
    exact map_w_congr (μ4.map sw4) μ4 _ hsw4_law x
  have heq_back : condOptErr (((μ4.map (fun q => (v q.1.2 + v q.2.2, G q))).map
      (fun p => (p.1, swG p.2))).map (fun p => (p.1, swG p.2))) =
      condOptErr (μ4.map (fun q => (v q.1.2 + v q.2.2, G q))) := by
    let ν := μ4.map (fun q => (v q.1.2 + v q.2.2, G q))
    change condOptErr ((ν.map (fun p => (p.1, swG p.2))).map (fun p => (p.1, swG p.2))) = condOptErr ν
    refine condOptErr_congr _ _ fun x => ?_
    rw [FinDist.map_comp_w]
    have hid : (fun p : ℤ × (γ × γ × γ × γ) => (p.1, swG p.2)) ∘
        (fun p : ℤ × (γ × γ × γ × γ) => (p.1, swG p.2)) = id := by
      ext ⟨a, ⟨g1, g2, g3, g4⟩⟩ <;> rfl
    change (ν.map ((fun p : ℤ × (γ × γ × γ × γ) => (p.1, swG p.2)) ∘
        (fun p : ℤ × (γ × γ × γ × γ) => (p.1, swG p.2)))).w x = ν.w x
    rw [hid]
    unfold FinDist.map
    dsimp only [id_eq]
    rw [Finset.sum_filter]
    by_cases hx : x ∈ ν.supp
    · rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hne; simp [hne]
      · intro hnot; exact (hnot hx).elim
    · rw [ν.w_zero_of_not_mem x hx]
      exact Finset.sum_eq_zero fun a ha => by simp [show a ≠ x from fun h => hx (h ▸ ha)]
  linarith

/-- Prefix list of `p`-adic valuations of `x : ℚ` along the first `t` primes in `primes`. -/
noncomputable def valPrefix (primes : List ℕ) (t : ℕ) (x : ℚ) : List ℤ :=
  (primes.take t).map (fun p => padicValRat p x)

/-- Total expected conditional prime-valuation prediction error `M_χ` of a uniform sample
`X ~ Uniform(D)` given its label `χ(X)` and prefix valuations along the prime ordering `primes`. -/
noncomputable def primePredErr {L : Type*} (D : Finset ℚ) (hD : D.Nonempty)
    (χ : ℚ → L) (primes : List ℕ) : ℝ :=
  let μD := FinDist.uniform D hD
  ∑ t : Fin primes.length,
    condOptErr (μD.map (fun x => (padicValRat primes[t] x, (χ x, valPrefix primes t.1 x))))

/-- **Theorem 7.4 (Fourth-Product Entropy Gain, eq. (7.5) / (255))**:
For `D ⊂ ℚ_{>0}` finite nonempty, deterministic label `χ : ℚ → L`, prime ordering `primes`
covering `⋃ x ∈ D, (valVec x).support`, and `X, Y, Z, W` i.i.d. uniform on `D`,
`H((XZ, YZ, XW, YW) | (χ X, χ Y, χ Z, χ W)) ≤ 3 * H(XZ | (χ X, χ Z)) - M_χ / 288`. -/
theorem fourth_product_entropy_gain {L : Type*} (D : Finset ℚ) (hD : D.Nonempty)
    (hDpos : ∀ x ∈ D, 0 < x)
    (χ : ℚ → L) (primes : List ℕ)
    (hprimes_prime : ∀ p ∈ primes, Nat.Prime p)
    (hprimes_cov : ∀ x ∈ D, ∀ p ∈ (valVec x).support, p ∈ primes) :
    let μD := FinDist.uniform D hD
    let μ4 := (μD.prod μD).prod (μD.prod μD)
    let P_vec := fun q : (ℚ × ℚ) × (ℚ × ℚ) =>
      (q.1.1 * q.2.1, q.1.2 * q.2.1, q.1.1 * q.2.2, q.1.2 * q.2.2)
    let χ_vec := fun q : (ℚ × ℚ) × (ℚ × ℚ) => (χ q.1.1, χ q.1.2, χ q.2.1, χ q.2.2)
    condEntropy (μ4.map (fun q => (P_vec q, χ_vec q))) ≤
      3 * condEntropy ((μD.prod μD).map (fun p => (p.1 * p.2, (χ p.1, χ p.2)))) -
        primePredErr D hD χ primes / 288 := by
  intro μD μ4 P_vec χ_vec
  set h := condEntropy ((μD.prod μD).map (fun p => (p.1 * p.2, (χ p.1, χ p.2))))
  -- Valuation of a product equals sum of valuations on `D`
  have hv_mul : ∀ p ∈ primes, ∀ x ∈ D, ∀ z ∈ D,
      padicValRat p (x * z) = padicValRat p x + padicValRat p z := by
    intro p hp x hx z hz
    have : Fact p.Prime := ⟨hprimes_prime p hp⟩
    exact padicValRat.mul (ne_of_gt (hDpos x hx)) (ne_of_gt (hDpos z hz))
  -- A product `x * z` (`x, z ∈ D`) is uniquely determined by its valuations along `primes`
  have hprod_inj : ∀ x₁ ∈ D, ∀ z₁ ∈ D, ∀ x₂ ∈ D, ∀ z₂ ∈ D,
      primes.map (fun p => padicValRat p (x₁ * z₁)) =
      primes.map (fun p => padicValRat p (x₂ * z₂)) → x₁ * z₁ = x₂ * z₂ := by
    intro x₁ hx₁ z₁ hz₁ x₂ hx₂ z₂ hz₂ hmap
    apply eq_of_valVec_eq_pos (mul_pos (hDpos x₁ hx₁) (hDpos z₁ hz₁))
      (mul_pos (hDpos x₂ hx₂) (hDpos z₂ hz₂))
    ext p
    by_cases hp : p ∈ primes
    · rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
      have h1 : (primes.map (fun q => padicValRat q (x₁ * z₁)))[i]'(by simpa using hi) =
          (primes.map (fun q => padicValRat q (x₂ * z₂)))[i]'(by simpa using hi) := by
        simp [hmap]
      simp only [List.getElem_map] at h1
      simp only [valVec_apply, hprimes_prime _ hp, ↓reduceIte, h1]
    · have h0 : ∀ a ∈ D, ∀ b ∈ D, valVec (a * b) p = 0 := by
        intro a ha b hb
        rw [valVec_mul (ne_of_gt (hDpos a ha)) (ne_of_gt (hDpos b hb)), Finsupp.add_apply]
        have ha0 : valVec a p = 0 := by
          by_contra hne; exact hp (hprimes_cov a ha p (Finsupp.mem_support_iff.mpr hne))
        have hb0 : valVec b p = 0 := by
          by_contra hne; exact hp (hprimes_cov b hb p (Finsupp.mem_support_iff.mpr hne))
        omega
      rw [h0 x₁ hx₁ z₁ hz₁, h0 x₂ hx₂ z₂ hz₂]
  -- Define per-prime 4-tuple of product valuations
  let B_vec : ((ℚ × ℚ) × (ℚ × ℚ)) → ℕ → (ℤ × ℤ × ℤ × ℤ) := fun q p =>
    (padicValRat p (P_vec q).1, padicValRat p (P_vec q).2.1,
     padicValRat p (P_vec q).2.2.1, padicValRat p (P_vec q).2.2.2)
  -- Step 1: Chain rule for `H(P_vec | χ_vec)`
  have hH_Pvec : condEntropy (μ4.map (fun q => (P_vec q, χ_vec q))) =
      ∑ t : Fin primes.length,
        condEntropy (μ4.map (fun q => (B_vec q primes[t], (χ_vec q, (primes.take t.1).map (B_vec q))))) := by
    rw [← condEntropy_list_chain μ4 B_vec χ_vec primes]
    unfold condEntropy
    have heq_snd : entropy ((μ4.map (fun q => (P_vec q, χ_vec q))).map Prod.snd) =
        entropy ((μ4.map (fun q => (primes.map (B_vec q), χ_vec q))).map Prod.snd) := by
      rw [entropy_map_comp, entropy_map_comp]; rfl
    have heq_joint : entropy (μ4.map (fun q => (P_vec q, χ_vec q))) =
        entropy (μ4.map (fun q => (primes.map (B_vec q), χ_vec q))) := by
      let ψ : (ℚ × ℚ × ℚ × ℚ) × (L × L × L × L) →
          List (ℤ × ℤ × ℤ × ℤ) × (L × L × L × L) := fun t =>
        (primes.map (fun p => (padicValRat p t.1.1, padicValRat p t.1.2.1,
          padicValRat p t.1.2.2.1, padicValRat p t.1.2.2.2)), t.2)
      have hcomp : entropy ((μ4.map (fun q => (P_vec q, χ_vec q))).map ψ) =
          entropy (μ4.map (ψ ∘ fun q => (P_vec q, χ_vec q))) := entropy_map_comp μ4 _ _
      change entropy (μ4.map (fun q => (P_vec q, χ_vec q))) = entropy (μ4.map (ψ ∘ fun q => (P_vec q, χ_vec q)))
      rw [← hcomp]
      refine (entropy_map_of_injOn _ ψ ?_).symm
      intro a ha b hb hψ
      simp only [Finset.mem_coe, FinDist.map, Finset.mem_image] at ha hb
      rcases ha with ⟨⟨⟨x₁, y₁⟩, ⟨z₁, w₁⟩⟩, h1, rfl⟩
      rcases hb with ⟨⟨⟨x₂, y₂⟩, ⟨z₂, w₂⟩⟩, h2, rfl⟩
      simp only [μ4, μD, FinDist.prod, FinDist.uniform, Finset.mem_product] at h1 h2
      rcases h1 with ⟨⟨hx₁, hy₁⟩, ⟨hz₁, hw₁⟩⟩
      rcases h2 with ⟨⟨hx₂, hy₂⟩, ⟨hz₂, hw₂⟩⟩
      simp only [ψ, Prod.mk.injEq] at hψ
      rcases hψ with ⟨hmap, hχ⟩
      have h1_m : primes.map (fun p => padicValRat p (x₁ * z₁)) = primes.map (fun p => padicValRat p (x₂ * z₂)) := by
        simpa [P_vec, List.map_map] using congrArg (List.map (fun t => t.1)) hmap
      have h2_m : primes.map (fun p => padicValRat p (y₁ * z₁)) = primes.map (fun p => padicValRat p (y₂ * z₂)) := by
        simpa [P_vec, List.map_map] using congrArg (List.map (fun t => t.2.1)) hmap
      have h3_m : primes.map (fun p => padicValRat p (x₁ * w₁)) = primes.map (fun p => padicValRat p (x₂ * w₂)) := by
        simpa [P_vec, List.map_map] using congrArg (List.map (fun t => t.2.2.1)) hmap
      have h4_m : primes.map (fun p => padicValRat p (y₁ * w₁)) = primes.map (fun p => padicValRat p (y₂ * w₂)) := by
        simpa [P_vec, List.map_map] using congrArg (List.map (fun t => t.2.2.2)) hmap
      exact Prod.ext (Prod.ext (hprod_inj x₁ hx₁ z₁ hz₁ x₂ hx₂ z₂ hz₂ h1_m)
        (Prod.ext (hprod_inj y₁ hy₁ z₁ hz₁ y₂ hy₂ z₂ hz₂ h2_m)
          (Prod.ext (hprod_inj x₁ hx₁ w₁ hw₁ x₂ hx₂ w₂ hw₂ h3_m)
            (hprod_inj y₁ hy₁ w₁ hw₁ y₂ hy₂ w₂ hw₂ h4_m)))) hχ
    linarith
  -- Step 2: Upper-bound each single product's chain sum by `h`
  have hsingle_le : ∀ (f₁ f₂ : ((ℚ × ℚ) × (ℚ × ℚ)) → ℚ)
      (hpair : ∀ x, (μ4.map (fun q => (f₁ q, f₂ q))).w x = (μD.prod μD).w x)
      (hχ_proj : ∃ π : (L × L × L × L) → (L × L), ∀ q, π (χ_vec q) = (χ (f₁ q), χ (f₂ q)))
      (hB_proj : ∃ ρ : (ℤ × ℤ × ℤ × ℤ) → ℤ, ∀ q p, ρ (B_vec q p) = padicValRat p (f₁ q * f₂ q)),
      ∑ t : Fin primes.length,
        condEntropy (μ4.map (fun q => (padicValRat primes[t] (f₁ q * f₂ q),
          (χ_vec q, (primes.take t.1).map (B_vec q))))) ≤ h := by
    intro f₁ f₂ hpair ⟨π, hπ⟩ ⟨ρ, hρ⟩
    have hstep_le : ∀ t : Fin primes.length,
        condEntropy (μ4.map (fun q => (padicValRat primes[t] (f₁ q * f₂ q),
          (χ_vec q, (primes.take t.1).map (B_vec q))))) ≤
        condEntropy (μ4.map (fun q => (padicValRat primes[t] (f₁ q * f₂ q),
          ((χ (f₁ q), χ (f₂ q)), (primes.take t.1).map (fun p => padicValRat p (f₁ q * f₂ q)))))) := by
      intro t
      refine le_trans (condEntropy_le_of_map_snd _ (fun s => (π s.1, s.2.map ρ))) (le_of_eq ?_)
      refine condEntropy_congr _ _ fun x => ?_
      rw [FinDist.map_comp_w]
      have hfn : (fun p : ℤ × (L × L × L × L) × List (ℤ × ℤ × ℤ × ℤ) => (p.1, (π p.2.1, p.2.2.map ρ))) ∘
          (fun q => (padicValRat primes[t] (f₁ q * f₂ q), (χ_vec q, (primes.take t.1).map (B_vec q)))) =
          fun q => (padicValRat primes[t] (f₁ q * f₂ q),
            ((χ (f₁ q), χ (f₂ q)), (primes.take t.1).map (fun p => padicValRat p (f₁ q * f₂ q)))) := by
        funext q
        simp only [Function.comp_apply, hπ q, List.map_map]
        exact Prod.ext rfl (Prod.ext rfl (List.map_congr_left fun p _ => hρ q p))
      change (μ4.map ((fun p : ℤ × (L × L × L × L) × List (ℤ × ℤ × ℤ × ℤ) =>
          (p.1, (π p.2.1, p.2.2.map ρ))) ∘ _)).w x = _
      rw [hfn]
    calc ∑ t : Fin primes.length,
          condEntropy (μ4.map (fun q => (padicValRat primes[t] (f₁ q * f₂ q),
            (χ_vec q, (primes.take t.1).map (B_vec q)))))
        ≤ ∑ t : Fin primes.length,
          condEntropy (μ4.map (fun q => (padicValRat primes[t] (f₁ q * f₂ q),
            ((χ (f₁ q), χ (f₂ q)), (primes.take t.1).map (fun p => padicValRat p (f₁ q * f₂ q)))))) :=
          Finset.sum_le_sum fun t _ => hstep_le t
      _ = condEntropy (μ4.map (fun q => (primes.map (fun p => padicValRat p (f₁ q * f₂ q)),
            (χ (f₁ q), χ (f₂ q))))) :=
          (condEntropy_list_chain μ4 (fun q p => padicValRat p (f₁ q * f₂ q))
            (fun q => (χ (f₁ q), χ (f₂ q))) primes).symm
      _ = condEntropy ((μD.prod μD).map (fun p => (primes.map (fun r => padicValRat r (p.1 * p.2)),
            (χ p.1, χ p.2)))) := by
          let Ψ : ℚ × ℚ → List ℤ × (L × L) := fun p =>
            (primes.map (fun r => padicValRat r (p.1 * p.2)), (χ p.1, χ p.2))
          refine condEntropy_congr _ _ fun y => ?_
          have hc : (μ4.map (Ψ ∘ fun q => (f₁ q, f₂ q))).w y =
              ((μ4.map (fun q => (f₁ q, f₂ q))).map Ψ).w y := (μ4.map_comp_w _ _ y).symm
          change (μ4.map (Ψ ∘ fun q => (f₁ q, f₂ q))).w y = _
          rw [hc]
          exact map_w_congr _ (μD.prod μD) Ψ hpair y
      _ = h := by
          unfold h condEntropy
          have e2 : entropy (((μD.prod μD).map (fun p => (primes.map (fun r => padicValRat r (p.1 * p.2)),
              (χ p.1, χ p.2)))).map Prod.snd) =
              entropy (((μD.prod μD).map (fun p => (p.1 * p.2, (χ p.1, χ p.2)))).map Prod.snd) := by
            rw [entropy_map_comp, entropy_map_comp]; rfl
          have e1 : entropy ((μD.prod μD).map (fun p => (primes.map (fun r => padicValRat r (p.1 * p.2)),
              (χ p.1, χ p.2)))) =
              entropy ((μD.prod μD).map (fun p => (p.1 * p.2, (χ p.1, χ p.2)))) := by
            let ψ : ℚ × (L × L) → List ℤ × (L × L) := fun t =>
              (primes.map (fun r => padicValRat r t.1), t.2)
            have hcomp := entropy_map_comp (μD.prod μD) (fun p => (p.1 * p.2, (χ p.1, χ p.2))) ψ
            change entropy ((μD.prod μD).map (ψ ∘ fun p => (p.1 * p.2, (χ p.1, χ p.2)))) = _
            rw [← hcomp]
            refine entropy_map_of_injOn _ ψ fun a ha b hb hψ => ?_
            simp only [Finset.mem_coe, FinDist.map, Finset.mem_image, FinDist.prod, μD, FinDist.uniform,
              Finset.mem_product] at ha hb
            rcases ha with ⟨⟨x₁, z₁⟩, ⟨hx₁, hz₁⟩, rfl⟩
            rcases hb with ⟨⟨x₂, z₂⟩, ⟨hx₂, hz₂⟩, rfl⟩
            simp only [ψ, Prod.mk.injEq] at hψ
            exact Prod.ext (hprod_inj x₁ hx₁ z₁ hz₁ x₂ hx₂ z₂ hz₂ hψ.1) (Prod.ext hψ.2.1 hψ.2.2)
          linarith
  -- Pair marginals of `μ4`
  have hfst : ∀ (μ : FinDist ℚ) (x : ℚ), ((μ.prod μ).map Prod.fst).w x = μ.w x := fun μ x => by
    simp only [FinDist.map, FinDist.prod, Finset.sum_filter, Finset.sum_product]
    by_cases hx : x ∈ μ.supp
    · rw [Finset.sum_eq_single x]
      · simp [← Finset.mul_sum, μ.sum_w]
      · intro a _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne]
      · intro hnot; exact (hnot hx).elim
    · rw [μ.w_zero_of_not_mem x hx]
      exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => by
        simp [show a ≠ x from fun h => hx (h ▸ ha)]
  have hsnd : ∀ (μ : FinDist ℚ) (x : ℚ), ((μ.prod μ).map Prod.snd).w x = μ.w x := fun μ x => by
    simp only [FinDist.map, FinDist.prod, Finset.sum_filter, Finset.sum_product_right]
    by_cases hx : x ∈ μ.supp
    · rw [Finset.sum_eq_single x]
      · simp [← Finset.sum_mul, μ.sum_w]
      · intro b _ hne; exact Finset.sum_eq_zero fun a _ => by simp [hne]
      · intro hnot; exact (hnot hx).elim
    · rw [μ.w_zero_of_not_mem x hx]
      exact Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a _ => by
        simp [show b ≠ x from fun h => hx (h ▸ hb)]
  have hlaw_pair : ∀ (π₁ π₂ : (ℚ × ℚ) → ℚ),
      (∀ (μ : FinDist ℚ) (x : ℚ), ((μ.prod μ).map π₁).w x = μ.w x) →
      (∀ (μ : FinDist ℚ) (x : ℚ), ((μ.prod μ).map π₂).w x = μ.w x) →
      ∀ p : ℚ × ℚ, (μ4.map (fun q => (π₁ q.1, π₂ q.2))).w p = (μD.prod μD).w p := by
    intro π₁ π₂ h1 h2 ⟨a, b⟩
    unfold FinDist.map
    dsimp only
    rw [Finset.sum_filter]
    have hsupp : μ4.supp = (μD.prod μD).supp ×ˢ (μD.prod μD).supp := rfl
    have hw4 : ∀ q : (ℚ × ℚ) × (ℚ × ℚ), μ4.w q = (μD.prod μD).w q.1 * (μD.prod μD).w q.2 := fun _ => rfl
    rw [hsupp, Finset.sum_product]
    simp_rw [hw4]
    have hsplit : ∑ q₁ ∈ (μD.prod μD).supp, ∑ q₂ ∈ (μD.prod μD).supp,
        (if (π₁ q₁, π₂ q₂) = (a, b) then (μD.prod μD).w q₁ * (μD.prod μD).w q₂ else 0) =
        (∑ q₁ ∈ (μD.prod μD).supp, if π₁ q₁ = a then (μD.prod μD).w q₁ else 0) *
        (∑ q₂ ∈ (μD.prod μD).supp, if π₂ q₂ = b then (μD.prod μD).w q₂ else 0) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
      by_cases ha : π₁ q₁ = a <;> by_cases hb : π₂ q₂ = b <;> simp [ha, hb]
    rw [hsplit]
    have e1 : (∑ q₁ ∈ (μD.prod μD).supp, if π₁ q₁ = a then (μD.prod μD).w q₁ else 0) = μD.w a := by
      have h0 := h1 μD a
      simp only [FinDist.map, Finset.sum_filter] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun q₁ _ => by by_cases h : π₁ q₁ = a <;> simp [h]
    have e2 : (∑ q₂ ∈ (μD.prod μD).supp, if π₂ q₂ = b then (μD.prod μD).w q₂ else 0) = μD.w b := by
      have h0 := h2 μD b
      simp only [FinDist.map, Finset.sum_filter] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun q₂ _ => by by_cases h : π₂ q₂ = b <;> simp [h]
    rw [e1, e2]; rfl
  have h1_le := hsingle_le (fun q => q.1.1) (fun q => q.2.1) (hlaw_pair Prod.fst Prod.fst hfst hfst)
    ⟨fun t => (t.1, t.2.2.1), fun _ => rfl⟩ ⟨fun t => t.1, fun _ _ => rfl⟩
  have h2_le := hsingle_le (fun q => q.1.2) (fun q => q.2.1) (hlaw_pair Prod.snd Prod.fst hsnd hfst)
    ⟨fun t => (t.2.1, t.2.2.1), fun _ => rfl⟩ ⟨fun t => t.2.1, fun _ _ => rfl⟩
  have h3_le := hsingle_le (fun q => q.1.1) (fun q => q.2.2) (hlaw_pair Prod.fst Prod.snd hfst hsnd)
    ⟨fun t => (t.1, t.2.2.2), fun _ => rfl⟩ ⟨fun t => t.2.2.1, fun _ _ => rfl⟩
  have h4_le := hsingle_le (fun q => q.1.2) (fun q => q.2.2) (hlaw_pair Prod.snd Prod.snd hsnd hsnd)
    ⟨fun t => (t.2.1, t.2.2.2), fun _ => rfl⟩ ⟨fun t => t.2.2.2, fun _ _ => rfl⟩
  -- Step 3: Per-prime Lemma 7.3 + data processing + independent-sum error lower bound
  have hper_prime : ∀ t : Fin primes.length,
      (2 * condOptErr (μD.map (fun x => (padicValRat primes[t] x, (χ x, valPrefix primes t.1 x))))) / 144 ≤
      3 * (condEntropy (μ4.map (fun q => (padicValRat primes[t] (q.1.1 * q.2.1), (χ_vec q, (primes.take t.1).map (B_vec q))))) +
           condEntropy (μ4.map (fun q => (padicValRat primes[t] (q.1.2 * q.2.1), (χ_vec q, (primes.take t.1).map (B_vec q))))) +
           condEntropy (μ4.map (fun q => (padicValRat primes[t] (q.1.1 * q.2.2), (χ_vec q, (primes.take t.1).map (B_vec q))))) +
           condEntropy (μ4.map (fun q => (padicValRat primes[t] (q.1.2 * q.2.2), (χ_vec q, (primes.take t.1).map (B_vec q)))))) -
      4 * condEntropy (μ4.map (fun q => (B_vec q primes[t], (χ_vec q, (primes.take t.1).map (B_vec q))))) := by
    intro t
    let F_hist : ((ℚ × ℚ) × (ℚ × ℚ)) → (L × L × L × L) × List (ℤ × ℤ × ℤ × ℤ) :=
      fun q => (χ_vec q, (primes.take t.1).map (B_vec q))
    let νt := μ4.map (fun q => (B_vec q primes[t], F_hist q))
    have hcomp_ce : ∀ π : ℤ × ℤ × ℤ × ℤ → ℤ,
        condEntropy (μ4.map (fun q => (π (B_vec q primes[t]), F_hist q))) =
          condEntropy (νt.map (fun p => (π p.1, p.2))) := fun π =>
      condEntropy_congr _ _ fun x =>
        (μ4.map_comp_w (fun q => (B_vec q primes[t], F_hist q)) (fun p => (π p.1, p.2)) x).symm
    have hcomp_co : ∀ π : ℤ × ℤ × ℤ × ℤ → ℤ,
        condOptErr (μ4.map (fun q => (π (B_vec q primes[t]), F_hist q))) =
          condOptErr (νt.map (fun p => (π p.1, p.2))) := fun π =>
      condOptErr_congr _ _ fun x =>
        (μ4.map_comp_w (fun q => (B_vec q primes[t], F_hist q)) (fun p => (π p.1, p.2)) x).symm
    -- Step A: Apply Lemma 7.3 on every positive-weight fiber `f` of `F_hist`
    have hfiber_sum :
        (condOptErr (μ4.map (fun q => ((B_vec q primes[t]).1, F_hist q))) +
         condOptErr (μ4.map (fun q => ((B_vec q primes[t]).2.2.2, F_hist q)))) / 144 ≤
        3 * (condEntropy (μ4.map (fun q => ((B_vec q primes[t]).1, F_hist q))) +
             condEntropy (μ4.map (fun q => ((B_vec q primes[t]).2.1, F_hist q))) +
             condEntropy (μ4.map (fun q => ((B_vec q primes[t]).2.2.1, F_hist q))) +
             condEntropy (μ4.map (fun q => ((B_vec q primes[t]).2.2.2, F_hist q)))) -
        4 * condEntropy νt := by
      rw [hcomp_co (fun b => b.1), hcomp_co (fun b => b.2.2.2),
          hcomp_ce (fun b => b.1), hcomp_ce (fun b => b.2.1),
          hcomp_ce (fun b => b.2.2.1), hcomp_ce (fun b => b.2.2.2),
          condOptErr_map_fst_eq_sum_fiber νt (fun b => b.1),
          condOptErr_map_fst_eq_sum_fiber νt (fun b => b.2.2.2),
          condEntropy_map_fst_eq_sum_fiber νt (fun b => b.1),
          condEntropy_map_fst_eq_sum_fiber νt (fun b => b.2.1),
          condEntropy_map_fst_eq_sum_fiber νt (fun b => b.2.2.1),
          condEntropy_map_fst_eq_sum_fiber νt (fun b => b.2.2.2),
          condEntropy_eq_sum_fiber νt]
      rw [← Finset.sum_add_distrib, Finset.sum_div,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun f _ => ?_
      split_ifs with hf
      · have hrel : ∀ b ∈ (νt.fiber f hf).supp, b.1 + b.2.2.2 = b.2.1 + b.2.2.1 := by
          intro b hb
          simp only [FinDist.fiber, νt, FinDist.map, Finset.mem_image, Finset.mem_filter] at hb
          rcases hb with ⟨⟨b', f'⟩, ⟨⟨⟨⟨x, y⟩, ⟨z, w⟩⟩, hq, hqeq⟩, _⟩, rfl⟩
          simp only [μ4, μD, FinDist.prod, FinDist.uniform, Finset.mem_product] at hq
          rcases hq with ⟨⟨hx, hy⟩, ⟨hz, hw⟩⟩
          simp only [Prod.mk.injEq] at hqeq
          rw [← hqeq.1]
          dsimp only [B_vec, P_vec]
          have hp : primes[t] ∈ primes := List.getElem_mem t.2
          rw [hv_mul _ hp x hx z hz, hv_mul _ hp y hy w hw, hv_mul _ hp y hy z hz, hv_mul _ hp x hx w hw]
          ring
        have h73 := four_term_entropy_surplus (νt.fiber f hf) hrel
        have hmul := mul_le_mul_of_nonneg_left h73 (le_of_lt hf)
        linarith
      · norm_num
    -- Step B: Refine `F_hist` to `G_hist = ((χ X, valPrefix X), ...)`
    let c_one : ℚ → L × List ℤ := fun x => (χ x, valPrefix primes t.1 x)
    let G_hist : ((ℚ × ℚ) × (ℚ × ℚ)) → (L × List ℤ) × (L × List ℤ) × (L × List ℤ) × (L × List ℤ) :=
      fun q => (c_one q.1.1, c_one q.1.2, c_one q.2.1, c_one q.2.2)
    let zipAdd : List ℤ → List ℤ → List ℤ := List.zipWith (· + ·)
    let φ_hist : ((L × List ℤ) × (L × List ℤ) × (L × List ℤ) × (L × List ℤ)) →
        (L × L × L × L) × List (ℤ × ℤ × ℤ × ℤ) := fun g =>
      ((g.1.1, g.2.1.1, g.2.2.1.1, g.2.2.2.1),
       (zipAdd g.1.2 g.2.2.1.2).zip ((zipAdd g.2.1.2 g.2.2.1.2).zip
         ((zipAdd g.1.2 g.2.2.2.2).zip (zipAdd g.2.1.2 g.2.2.2.2))))
    have hφ_eq : ∀ q ∈ μ4.supp, φ_hist (G_hist q) = F_hist q := by
      rintro ⟨⟨x, y⟩, ⟨z, w⟩⟩ hq
      simp only [μ4, μD, FinDist.prod, FinDist.uniform, Finset.mem_product] at hq
      rcases hq with ⟨⟨hx, hy⟩, ⟨hz, hw⟩⟩
      refine Prod.ext rfl ?_
      dsimp only [φ_hist, G_hist, F_hist, c_one, valPrefix, zipAdd, B_vec, P_vec]
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_zip, List.getElem_zipWith, List.getElem_map]
      have hp_mem : (primes.take t.1)[i]'(by simpa using hi2) ∈ primes :=
        List.mem_of_mem_take (List.getElem_mem _)
      exact Prod.ext (hv_mul _ hp_mem x hx z hz).symm
        (Prod.ext (hv_mul _ hp_mem y hy z hz).symm
          (Prod.ext (hv_mul _ hp_mem x hx w hw).symm
            (hv_mul _ hp_mem y hy w hw).symm))
    have hdp1 : condOptErr (μ4.map (fun q => (padicValRat primes[t] q.1.1 + padicValRat primes[t] q.2.1, G_hist q))) ≤
        condOptErr (μ4.map (fun q => ((B_vec q primes[t]).1, F_hist q))) := by
      refine le_trans (condOptErr_le_of_map_snd _ φ_hist) (le_of_eq (condOptErr_congr _ _ fun x => ?_))
      rw [FinDist.map_comp_w]
      simp only [FinDist.map, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hp : primes[t] ∈ primes := List.getElem_mem t.2
      have hq' := hq
      simp only [μ4, μD, FinDist.prod, FinDist.uniform, Finset.mem_product] at hq'
      have hEq : (padicValRat primes[t] q.1.1 + padicValRat primes[t] q.2.1, φ_hist (G_hist q)) =
          ((B_vec q primes[t]).1, F_hist q) :=
        Prod.ext (hv_mul _ hp q.1.1 hq'.1.1 q.2.1 hq'.2.1).symm (hφ_eq q hq)
      simp only [Function.comp_apply, hEq]
      by_cases h : ((B_vec q primes[t]).1, F_hist q) = x <;> simp
    have hdp4 : condOptErr (μ4.map (fun q => (padicValRat primes[t] q.1.2 + padicValRat primes[t] q.2.2, G_hist q))) ≤
        condOptErr (μ4.map (fun q => ((B_vec q primes[t]).2.2.2, F_hist q))) := by
      refine le_trans (condOptErr_le_of_map_snd _ φ_hist) (le_of_eq (condOptErr_congr _ _ fun x => ?_))
      rw [FinDist.map_comp_w]
      simp only [FinDist.map, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hp : primes[t] ∈ primes := List.getElem_mem t.2
      have hq' := hq
      simp only [μ4, μD, FinDist.prod, FinDist.uniform, Finset.mem_product] at hq'
      have hEq : (padicValRat primes[t] q.1.2 + padicValRat primes[t] q.2.2, φ_hist (G_hist q)) =
          ((B_vec q primes[t]).2.2.2, F_hist q) :=
        Prod.ext (hv_mul _ hp q.1.2 hq'.1.2 q.2.2 hq'.2.2).symm (hφ_eq q hq)
      simp only [Function.comp_apply, hEq]
      by_cases h : ((B_vec q primes[t]).2.2.2, F_hist q) = x <;> simp
    have hge1 := condOptErr_iid4_add_ge μD (fun x => padicValRat primes[t] x) c_one
    have hge4 := condOptErr_iid4_add_ge_yw μD (fun x => padicValRat primes[t] x) c_one
    dsimp only at hge1 hge4
    linarith [hfiber_sum, hdp1, hdp4, hge1, hge4]
  -- Sum `hper_prime` over all `t : Fin primes.length`
  have hsum_all := Finset.sum_le_sum (s := Finset.univ) (fun t (_ : t ∈ Finset.univ) => hper_prime t)
  rw [← Finset.sum_div, ← Finset.mul_sum] at hsum_all
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_all
  change (2 * primePredErr D hD χ primes) / 144 ≤ _ at hsum_all
  rw [← hH_Pvec] at hsum_all
  linarith [h1_le, h2_le, h3_le, h4_le, hsum_all]

end FourthProductGain

end Erdos52
end SourceFourthProduct

/- Erdos52/Conditioning.lean -/
section SourceConditioning
/-! Entropy of observables conditioned on a finite-valued map. Only the
support of a positive-probability conditional law is used. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Split
noncomputable section

variable {Ω A B C : Type}

def H (μ : FinDist Ω) (X : Ω → A) := entropy (μ.map X)

def pair (X : Ω → A) (Y : Ω → B) (i : Ω) := (X i,Y i)

variable (μ : FinDist Ω)

lemma congr_H (X Y : Ω → A) (h : ∀ i ∈ μ.supp, X i = Y i) : H μ X = H μ Y := by
  apply entropy_congr
  intro a
  simp only [FinDist.map,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [h i hi]

lemma map_H (X : Ω → A) (g : A → B) : H (μ.map X) g = H μ (g ∘ X) :=
  entropy_map_comp μ X g

lemma project (X : Ω → A) (Y : Ω → B) (g : B → A)
    (h : ∀ i ∈ μ.supp, X i = g (Y i)) : H μ X ≤ H μ Y := by
  rw [congr_H μ X (g ∘ Y) h,← map_H]
  exact entropy_map_le _ _

lemma pair_left (X : Ω → A) (Y : Ω → B) : H μ X ≤ H μ (pair X Y) :=
  project μ _ _ Prod.fst (fun _ _ => rfl)

lemma pair_recover (X : Ω → A) (Y : Ω → B) (g : A → B)
    (h : ∀ i ∈ μ.supp, Y i = g (X i)) : H μ (pair X Y) = H μ X :=
  le_antisymm (project μ _ _ (fun x => (x,g x)) (fun i hi => Prod.ext rfl (h i hi)))
    (pair_left μ X Y)

variable (K : Ω → B)

def given (b : B) : FinDist Ω :=
  if hb : 0 < (μ.map K).w b then μ.cond (fun i => K i = b) hb else μ

lemma given_mem {b : B} (hb : 0 < (μ.map K).w b) {i : Ω} :
    i ∈ (given μ K b).supp ↔ i ∈ μ.supp ∧ K i = b := by
  rw [given,dite_eq_left hb]
  exact mem_filter

lemma avg_le (f : B → ℝ) {r : ℝ} (h : ∀ b, 0 < (μ.map K).w b → f b ≤ r) :
    (μ.map K).expect f ≤ r := by
  calc
    _ ≤ (μ.map K).expect (fun _ => r) := by
      apply sum_le_sum
      intro b _
      rcases ((μ.map K).w_nonneg b).eq_or_lt with hh|hh
      · simp [← hh]
      · exact mul_le_mul_of_nonneg_left (h b hh) hh.le
    _ = r := FinDist.expect_const _ _

lemma fiber_H (X : Ω → A) (b : B)
    (hb : 0 < (μ.map K).w b) (h' : 0 < ((μ.map (pair X K)).map Prod.snd).w b) :
    entropy ((μ.map (pair X K)).fiber b h') = H (given μ K b) X := by
  apply entropy_congr
  intro a
  change (μ.map (pair X K)).w (a,b) / ((μ.map (pair X K)).map Prod.snd).w b =
    ((given μ K b).map X).w a
  rw [FinDist.map_comp_w,given,dite_eq_left hb]
  change (μ.map (pair X K)).w (a,b) / (μ.map K).w b =
    ((μ.cond (fun i => K i = b) hb).map X).w a
  simp only [FinDist.map,FinDist.cond,sum_filter,sum_div,FinDist.prob,pair,Prod.mk.injEq]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : K i = b <;> by_cases h1 : X i = a <;> simp [h,h1]

lemma mean (X : Ω → A) :
    (μ.map K).expect (fun b => H (given μ K b) X) = H μ (pair X K) - H μ K := by
  have he : H μ (pair X K) - H μ K = condEntropy (μ.map (pair X K)) := by
    unfold condEntropy
    rw [entropy_map_comp]
    rfl
  rw [he,condEntropy_eq_sum_fiber]
  have hs : ((μ.map (pair X K)).map Prod.snd).supp = (μ.map K).supp := by
    simp only [FinDist.map,image_image]
    rfl
  rw [hs]
  unfold FinDist.expect
  refine sum_congr rfl fun b _ => ?_
  have hw : ((μ.map (pair X K)).map Prod.snd).w b = (μ.map K).w b :=
    FinDist.map_comp_w μ _ _ _
  split
  · next h =>
    rw [fiber_H μ K X b (by rwa [← hw]) h,hw]
  · next h =>
    have hz := le_antisymm (not_lt.mp h) (((μ.map (pair X K)).map Prod.snd).w_nonneg b)
    rw [← hw,hz,zero_mul]

lemma mean_le (X : Ω → A) :
    (μ.map K).expect (fun b => H (given μ K b) X) ≤ H μ X := by
  have h := condEntropy_le_entropy (μ.map (pair X K))
  unfold condEntropy at h
  rw [entropy_map_comp,entropy_map_comp] at h
  rw [mean]
  exact h

lemma reduction (X : Ω → A) (g : B → C) (f : A → C)
    (h : ∀ i ∈ μ.supp, g (K i) = f (X i)) :
    H μ (g ∘ K) + (μ.map K).expect (fun b => H (given μ K b) X) ≤ H μ X := by
  have ht := condEntropy_le_of_map_snd (μ.map (pair X K)) g
  unfold condEntropy at ht
  simp only [entropy_map_comp] at ht
  change H μ (pair X K) - H μ K ≤ H μ (pair X (g ∘ K)) - H μ (g ∘ K) at ht
  rw [pair_recover μ X (g ∘ K) f h] at ht
  rw [mean]
  linarith

end
end Erdos52.Split
end SourceConditioning

/- Erdos52/RareBit.lean -/
section SourceRareBit
/-! A binary entropy estimate with coefficient two. When both bits are
rare the three small cells of the joint table account for all logarithmic
terms. The errors are linear in the two marginal masses. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Rare
noncomputable section

lemma one_cell {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog2 x ≤ -x * Real.logb 2 (x+y) + 2*y := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,negMulLog2_zero]
    linarith
  have hp : 0 < x+y := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hp h)
  rw [Real.log_div hp.ne' h.ne'] at ht
  have hm := mul_le_mul_of_nonneg_left ht hx
  rw [mul_sub x ((x+y)/x),mul_div_cancel₀ _ h.ne'] at hm
  rw [negMulLog2_of_pos h,logb_two_eq,logb_two_eq,← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ log2_pos,add_mul,div_mul_cancel₀ _ log2_pos.ne']
  nlinarith [log_two_gt_half]

lemma merge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    negMulLog2 x + negMulLog2 y ≤ binEntropy (x+y) + 2*(x+y) := by
  have hn := negMulLog2_nonneg (sub_nonneg.mpr hs) (show 1-(x+y) ≤ 1 by linarith)
  have h := one_cell hy hx
  rw [add_comm y x] at h
  have he : negMulLog2 (x+y) = -(x+y)*Real.logb 2 (x+y) := by
    rcases (add_nonneg hx hy).eq_or_lt with he|he
    · rw [← he,negMulLog2_zero]; ring
    · exact negMulLog2_of_pos he
  unfold binEntropy
  linarith [one_cell hx hy]

lemma large_cell {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1) :
    negMulLog2 (1-s) ≤ 2*s := by
  rcases h'.eq_or_lt with he|he
  · simp [he,negMulLog2_zero]
  rw [negMulLog2_of_pos (sub_pos.mpr he),logb_two_eq,← mul_div_assoc,div_le_iff₀ log2_pos]
  nlinarith [neg_one_sub_mul_log_le h h',log_two_gt_half]

def cutoff (ε : ℝ) := (2:ℝ)^(-(8/ε))
def threshold (ε : ℝ) := min (cutoff ε) ((ε * cutoff ε / 3)^2)

lemma cutoff_pos (ε : ℝ) : 0 < cutoff ε := by unfold cutoff; positivity
lemma threshold_pos {ε : ℝ} (he : 0 < ε) : 0 < threshold ε := by
  exact lt_min (cutoff_pos _) (by have := cutoff_pos ε; positivity)

lemma small_gain {u ε : ℝ} (he : 0 < ε) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hs : u ≤ cutoff ε) : 8*u ≤ ε*binEntropy u := by
  rcases hu.eq_or_lt with h|h
  · rw [← h,binEntropy_zero]; simp
  have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) h hs
  unfold cutoff at hh
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hh
  have hc := mul_le_mul_of_nonneg_left hh (mul_nonneg he.le hu)
  have hi : ε*u*(-(8/ε)) = -8*u := by field_simp
  have hp := negMulLog2_nonneg (sub_nonneg.mpr hu1) (sub_le_self 1 hu)
  rw [binEntropy,negMulLog2_of_pos h]
  linarith [mul_nonneg he.le hp]

theorem three_cells {x y z w ε : ℝ} (he : 0 < ε)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h : x+y+z+w = 1) (hu : x+z ≤ cutoff ε) (hv : y+z ≤ cutoff ε) :
    2 * (negMulLog2 x + negMulLog2 y + negMulLog2 z + negMulLog2 w) ≤
      (1+ε)*(binEntropy (x+z) + binEntropy (y+z)) + binEntropy (x+y) := by
  have hb : negMulLog2 w ≤ 2*(x+y+z) := by
    rw [show w = 1-(x+y+z) by linarith]
    exact large_cell (by positivity) (by linarith)
  linarith only [hb, hz, merge hx hy (by linarith),merge hx hz (by linarith),
    merge hy hz (by linarith), small_gain he (add_nonneg hx hz) (by linarith) hu,
    small_gain he (add_nonneg hy hz) (by linarith) hv]

lemma bit (μ : FinDist Bool) : entropy μ = binEntropy (μ.w true) := by
  have h := μ.sum_w_of_superset (subset_univ _)
  simp at h
  have he : μ.w false = 1-μ.w true := by linarith
  rw [entropy_eq_sum_of_superset μ (subset_univ _),Fintype.sum_bool,he,binEntropy]

def parity (p : Bool × Bool) := xor p.1 p.2

lemma bit_true (μ : FinDist (Bool × Bool)) (f : Bool × Bool → Bool) :
    (μ.map f).w true = ∑ p : Bool × Bool, if f p = true then μ.w p else 0 := by
  change μ.prob (fun p => f p = true) = _
  rw [μ.prob_eq_sum_of_superset _ (subset_univ _),sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f i = true <;> simp [h]

lemma large_other {u v ε : ℝ} (he : 0 < ε) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hs : u ≤ threshold ε) (hv : cutoff ε ≤ v) (hv' : cutoff ε ≤ 1-v) :
    binEntropy u ≤ ε * binEntropy v := by
  have ht := cutoff_pos ε
  have hb : cutoff ε ≤ binEntropy v := by
    rcases le_total v (1/2) with h|h
    · linarith [two_mul_le_binEntropy (ht.le.trans hv) h]
    · rw [← binEntropy_symm v]
      linarith [two_mul_le_binEntropy (ht.le.trans hv') (show 1-v ≤ 1/2 by linarith)]
  have hm : u*(1-u) ≤ (ε*cutoff ε/3)^2 :=
    le_trans (by nlinarith : u*(1-u) ≤ u) (hs.trans (min_le_right _ _))
  have hk := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_sq (by positivity)] at hk
  linarith [binEntropy_le_three_sqrt hu hu',mul_le_mul_of_nonneg_left hb he.le]

theorem binary {ε : ℝ} (he : 0 < ε) (μ : FinDist (Bool × Bool))
    (hs : (μ.map Prod.fst).w true ≤ threshold ε) :
    2*entropy μ ≤ (1+ε)*(entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd)) +
      entropy (μ.map parity) := by
  let u := (μ.map Prod.fst).w true
  let v := (μ.map Prod.snd).w true
  by_cases hh : cutoff ε ≤ v ∧ cutoff ε ≤ 1-v
  · have hsmall : entropy (μ.map Prod.fst) ≤ ε * entropy (μ.map Prod.snd) := by
      rw [bit,bit]
      exact large_other he ((μ.map Prod.fst).w_nonneg _) ((μ.map Prod.fst).w_le_one _)
        hs hh.1 hh.2
    let g := fun p : Bool × Bool => (p.1,parity p)
    have hi : Function.Injective g := by decide
    have hl := entropy_le_add_marginals (μ.map g)
    rw [entropy_map_of_injective μ hi,entropy_map_comp,entropy_map_comp] at hl
    change entropy μ ≤ entropy (μ.map Prod.fst) + entropy (μ.map parity) at hl
    linarith [entropy_le_add_marginals μ,mul_nonneg he.le (entropy_nonneg (μ.map Prod.fst))]
  let x := μ.w (true,false)
  let y := μ.w (false,true)
  let z := μ.w (true,true)
  let w := μ.w (false,false)
  have hx : 0 ≤ x := μ.w_nonneg _
  have hy : 0 ≤ y := μ.w_nonneg _
  have hz : 0 ≤ z := μ.w_nonneg _
  have hw : 0 ≤ w := μ.w_nonneg _
  have hu : u = x+z := by
    unfold u x z; rw [bit_true]; simp [Fintype.sum_prod_type,add_comm]
  have hv : v = y+z := by
    unfold v y z; rw [bit_true]; simp [Fintype.sum_prod_type,add_comm]
  have ht : (μ.map parity).w true = x+y := by
    unfold x y; rw [bit_true]; simp [Fintype.sum_prod_type,parity]
  have hsum : x+y+z+w = 1 := by
    have ht := μ.sum_w_of_superset (subset_univ _)
    rw [Fintype.sum_prod_type] at ht
    simp only [Fintype.sum_bool] at ht
    unfold x y z w
    linarith
  have hj : entropy μ = negMulLog2 x + negMulLog2 y + negMulLog2 z + negMulLog2 w := by
    rw [entropy_eq_sum_of_superset μ (subset_univ _),Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,x,y,z,w]
    ring
  have hu' : x+z ≤ cutoff ε := hu ▸ (show u ≤ cutoff ε from hs.trans (min_le_left _ _))
  rw [hj,bit,bit,bit,ht]
  change _ ≤ (1+ε)*(binEntropy u + binEntropy v) + _
  rw [hu,hv]
  rcases lt_or_ge v (cutoff ε) with h|h
  · exact three_cells he hx hy hz hw hsum hu' (hv ▸ h.le)
  · have h' : 1-v < cutoff ε := not_le.mp (fun h0 => hh ⟨h,h0⟩)
    have hf := three_cells he hz hw hx hy (by linarith)
      (by rwa [add_comm]) (by linarith)
    rw [add_comm z x,show w+x = 1-(y+z) by linarith,binEntropy_symm,
      show z+w = 1-(x+y) by linarith,binEntropy_symm] at hf
    linarith

end
end Erdos52.Rare
end SourceRareBit

/- Erdos52/EntropySplit.lean -/
section SourceEntropySplit
/-! The defect in the coefficient-two entropy inequality is subadditive
under a split visible in both inputs and in the product. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Split
noncomputable section

variable {Ω A B C D U V W : Type}

def cost (ε : ℝ) (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) (P : Ω → C) : ℝ :=
  2*H μ (pair X Y) - (1+ε)*(H μ X + H μ Y) - H μ P

lemma expect_sub (μ : FinDist Ω) (f g : Ω → ℝ) :
    μ.expect (fun i => f i - g i) = μ.expect f - μ.expect g := by
  simp [FinDist.expect,mul_sub,sum_sub_distrib]

variable {ε : ℝ} (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) (P : Ω → C)

lemma determined (Z : Ω → U)
    (h : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, Z i = Z j → X i = X j) : H μ X ≤ H μ Z := by
  obtain ⟨i,_⟩ := μ.supp_nonempty
  let g := fun u => if hx : ∃ i ∈ μ.supp, Z i = u then X (Classical.choose hx) else X i
  apply project μ X Z g
  intro j hj
  have he : ∃ i ∈ μ.supp, Z i = Z j := ⟨j,hj,rfl⟩
  rw [show g (Z j) = X (Classical.choose he) by simp [g,he]]
  exact h _ hj _ (Classical.choose_spec he).1 (Classical.choose_spec he).2.symm

lemma convert_cost (he : 0 ≤ ε) (X' : Ω → U) (Y' : Ω → V) (P' : Ω → W)
    (hx : H μ X' ≤ H μ X) (hy : H μ Y' ≤ H μ Y) (hp : H μ P' ≤ H μ P)
    (hj : H μ (pair X Y) ≤ H μ (pair X' Y')) :
    cost ε μ X Y P ≤ cost ε μ X' Y' P' := by
  unfold cost
  linarith [mul_le_mul_of_nonneg_left (add_le_add hx hy) he]

lemma reindex (he : 0 ≤ ε) (X' : Ω → U) (Y' : Ω → V) (P' : Ω → W)
    (hx : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, X i = X j ↔ X' i = X' j)
    (hy : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, Y i = Y j ↔ Y' i = Y' j)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, P i = P j → P' i = P' j) :
    cost ε μ X Y P ≤ cost ε μ X' Y' P' := by
  refine convert_cost μ X Y P he X' Y' P'
    (determined μ X' X (fun i hi j hj => (hx i hi j hj).mp))
    (determined μ Y' Y (fun i hi j hj => (hy i hi j hj).mp))
    (determined μ P' P hp) ?_
  apply determined
  intro i hi j hj h
  exact Prod.ext ((hx i hi j hj).mpr (Prod.mk.inj h).1) ((hy i hi j hj).mpr (Prod.mk.inj h).2)

lemma joint_le (K : Ω → D) :
    H μ (pair X Y) ≤ H μ K + (μ.map K).expect (fun b => H (given μ K b) (pair X Y)) := by
  rw [mean]
  linarith [pair_left μ (pair X Y) K]

lemma by_event (he : 0 ≤ ε) (K : Ω → D) :
    cost ε μ X Y P ≤ 2*H μ K +
      (μ.map K).expect (fun b => cost ε (given μ K b) X Y P) := by
  have hx := mean_le μ K X
  have hy := mean_le μ K Y
  unfold cost
  rw [expect_sub,expect_sub,FinDist.expect_const_mul,FinDist.expect_const_mul,FinDist.expect_add]
  linarith [joint_le μ X Y K,mean_le μ K P,mul_le_mul_of_nonneg_left (add_le_add hx hy) he]

theorem by_pair (he : 0 ≤ ε) (K : Ω → U × V) (g : U × V → W)
    (fX : A → U) (fY : B → V) (fP : C → W)
    (hx : ∀ i ∈ μ.supp, (K i).1 = fX (X i))
    (hy : ∀ i ∈ μ.supp, (K i).2 = fY (Y i))
    (hp : ∀ i ∈ μ.supp, g (K i) = fP (P i)) :
    cost ε μ X Y P ≤ cost ε μ (Prod.fst ∘ K) (Prod.snd ∘ K) (g ∘ K) +
      (μ.map K).expect (fun b => cost ε (given μ K b) X Y P) := by
  have hu := reduction μ K X Prod.fst fX hx
  have hv := reduction μ K Y Prod.snd fY hy
  have hw := reduction μ K P g fP hp
  unfold cost
  rw [expect_sub,expect_sub,FinDist.expect_const_mul,FinDist.expect_const_mul,FinDist.expect_add]
  rw [show pair (Prod.fst ∘ K) (Prod.snd ∘ K) = K from rfl]
  linarith [joint_le μ X Y K, mul_le_mul_of_nonneg_left (add_le_add hu hv) he]

lemma bit_cost (he : 0 < ε) (K : Ω → Bool × Bool)
    (h : (μ.map (Prod.fst ∘ K)).w true ≤ Rare.threshold ε) :
    cost ε μ (Prod.fst ∘ K) (Prod.snd ∘ K) (Rare.parity ∘ K) ≤ 0 := by
  have hb := Rare.binary he (μ.map K) (by rwa [FinDist.map_comp_w])
  rw [entropy_map_comp,entropy_map_comp,entropy_map_comp] at hb
  unfold cost H
  rw [show pair (Prod.fst ∘ K) (Prod.snd ∘ K) = K from rfl]
  linarith

end
end Erdos52.Split
end SourceEntropySplit

/- Erdos52/Events.lean -/
section SourceEvents
/-! Small finite-probability tools for the induction on the input support. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Split

variable {Ω A : Type} (μ : FinDist Ω) {P Q : Ω → Prop}

lemma prob_mono (h : ∀ i ∈ μ.supp, P i → Q i) : μ.prob P ≤ μ.prob Q := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,h i hi hp⟩
  · exact fun i _ _ => μ.w_nonneg i

lemma prob_full (h : ∀ i ∈ μ.supp, P i) : μ.prob P = 1 := by
  rw [FinDist.prob,filter_eq_self.mpr h,μ.sum_w]

lemma support_witness (h : 0 < μ.prob P) : ∃ i ∈ μ.supp, P i := by
  by_contra! hh
  have he : μ.supp.filter P = ∅ := filter_eq_empty_iff.mpr hh
  simp [FinDist.prob,he] at h

lemma prob_sum (P : Ω → Prop) :
    μ.prob P = ∑ i ∈ μ.supp, if P i then μ.w i else 0 := sum_filter _ _

lemma prob_or (P Q : Ω → Prop) :
    μ.prob (fun i => P i ∨ Q i) ≤ μ.prob P + μ.prob Q := by
  rw [prob_sum,prob_sum,prob_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [hp,hq,μ.w_nonneg]

theorem pigeon {s : Finset A} {p : ℝ} (hp : 0 < p) (h : p ≤ μ.prob P)
    (R : A → Ω → Prop) (hc : ∀ i ∈ μ.supp, P i → ∃ a ∈ s, R a i) :
    ∃ a ∈ s, p ≤ (s.card:ℝ) * μ.prob (R a) := by
  obtain ⟨i,hi,hh⟩ := support_witness μ (hp.trans_le h)
  obtain ⟨a,ha,_⟩ := hc i hi hh
  obtain ⟨b,hb,hmax⟩ := s.exists_max_image (fun b => μ.prob (R b)) ⟨a,ha⟩
  refine ⟨b,hb,?_⟩
  have hsum : μ.prob P ≤ ∑ a ∈ s, μ.prob (R a) := by
    simp only [prob_sum]
    rw [sum_comm (s := s)]
    apply sum_le_sum
    intro i hi
    have hn (a : A) (_ha : a ∈ s) : 0 ≤ if R a i then μ.w i else 0 := by
      split <;> [exact μ.w_nonneg _;exact le_rfl]
    split
    · next hpi =>
      obtain ⟨a,ha,hr⟩ := hc i hi hpi
      have hl := single_le_sum hn ha
      rwa [ite_eq_left hr] at hl
    · exact sum_nonneg hn
  exact (h.trans hsum).trans (by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := s) hmax)

lemma card_given_lt (K : Ω → A) {b : A} (hb : 0 < (μ.map K).w b)
    (h : ∃ i ∈ μ.supp, K i ≠ b) :
    (given μ K b).supp.card < μ.supp.card := by
  obtain ⟨i,hi,hn⟩ := h
  apply card_lt_card
  refine ⟨fun j hj => ((given_mem μ K hb).mp hj).1,fun he => ?_⟩
  exact hn ((given_mem μ K hb).mp (he hi)).2

lemma binary_mean (f : Bool → ℝ) (K : Ω → Bool) :
    (μ.map K).expect f = (μ.map K).w true * f true + (μ.map K).w false * f false := by
  have h : (μ.map K).expect f = ∑ b, (μ.map K).w b * f b := by
    exact sum_subset (subset_univ _) (by
      intro b _ hb
      rw [(μ.map K).w_zero_of_not_mem _ hb,zero_mul])
  rw [h,Fintype.sum_bool]

/-- The expensive event has mass at least p. The complement carries the
full induction constant, so a gap of 2/p absorbs the event indicator. -/
lemma pay_event {A B C : Type} {ε L M p : ℝ} (he : 0 ≤ ε)
    (X : Ω → A) (Y : Ω → B) (P : Ω → C) (K : Ω → Bool)
    (hp : 0 < p) (ht : p ≤ (μ.map K).w true) (hgap : 2/p + L ≤ M)
    (good : cost ε (given μ K true) X Y P ≤ L)
    (rest : 0 < (μ.map K).w false → cost ε (given μ K false) X Y P ≤ M) :
    cost ε μ X Y P ≤ M := by
  apply (by_event μ X Y P he K).trans
  rw [binary_mean]
  have h1 : H μ K ≤ 1 := by
    rw [H,Rare.bit]
    exact binEntropy_le_one ((μ.map K).w_nonneg _) ((μ.map K).w_le_one _)
  have h2 := (μ.map K).sum_w_of_superset (subset_univ _)
  rw [Fintype.sum_bool] at h2
  have h3 : (μ.map K).w false * cost ε (given μ K false) X Y P ≤ (μ.map K).w false * M := by
    rcases ((μ.map K).w_nonneg false).eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (rest h) h.le
  have h4 := mul_le_mul_of_nonneg_left good ((μ.map K).w_nonneg true)
  have h5 := (div_le_iff₀ hp).mp (show 2/p ≤ M-L by linarith)
  have h6 : 0 ≤ M-L := (by positivity : 0 ≤ 2/p).trans (by linarith)
  linarith [mul_le_mul_of_nonneg_left ht h6,congrArg (fun x => x*M) h2]

end Erdos52.Split
end SourceEvents

/- Erdos52/TwoColors.lean -/
section SourceTwoColors
/-! A two-color core by maximizing the number of vertices minus a cost
for each occupied class. Loops are counted. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Path

def Dense (S : Finset ℚ) (f : ℚ → ℚ) (d : ℝ) : Prop :=
  ∀ x ∈ S, d ≤ ((S.filter fun y => f y = f x).card : ℝ)

noncomputable def score (S : Finset ℚ) (f g : ℚ → ℚ) (d : ℝ) :=
  (S.card:ℝ) - d * ((S.image f).card + ((S.image g).card:ℝ))

variable {V S : Finset ℚ} {d : ℝ} {f g : ℚ → ℚ}

lemma dense_of_max (hd : 0 ≤ d)
    (hm : ∀ T ⊆ S, score T f g d ≤ score S f g d) : Dense S f d := by
  intro x hx
  let T := S.filter fun y => ¬ f y = f x
  have ht : T ⊆ S := filter_subset _ _
  have ht' : T.image f ⊆ (S.image f).erase (f x) := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact mem_erase.mpr ⟨(mem_filter.mp hy).2,mem_image_of_mem f (ht hy)⟩
  have h1 : ((T.image f).card:ℝ)+1 ≤ (S.image f).card := by
    exact_mod_cast (Nat.add_le_add_right (card_le_card ht') 1).trans_eq
      (card_erase_add_one (mem_image_of_mem f hx))
  have h2 : ((T.image g).card:ℝ) ≤ (S.image g).card :=
    Nat.cast_le.mpr (card_le_card (image_mono g ht))
  have hsum : ((S.filter fun y => f y = f x).card:ℝ) + T.card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun y => f y = f x)
  have he := hm T ht
  unfold score at he
  linarith [mul_le_mul_of_nonneg_left h1 hd, mul_le_mul_of_nonneg_left h2 hd]

theorem two_color_core (hd : 0 ≤ d) (h : 0 < score V f g d) :
    ∃ S ⊆ V, S.Nonempty ∧ Dense S f d ∧ Dense S g d := by
  obtain ⟨S,hS,hm⟩ := V.powerset.exists_max_image (fun T => score T f g d)
    ⟨V,mem_powerset.mpr Subset.rfl⟩
  have hs := mem_powerset.mp hS
  have hm' : ∀ T ⊆ S, score T f g d ≤ score S f g d :=
    fun T ht => hm T (mem_powerset.mpr (ht.trans hs))
  refine ⟨S,hs,?_,dense_of_max hd hm',dense_of_max (g := f) hd ?_⟩
  · have hp := h.trans_le (hm V (mem_powerset.mpr Subset.rfl))
    by_contra h0
    simp [not_nonempty_iff_eq_empty.mp h0, score] at hp
  · intro T ht
    simpa only [score,add_comm] using hm' T ht

end Erdos52.Path
end SourceTwoColors

/- Erdos52/Subsums.lean -/
section SourceSubsums
/-! Nondegeneracy for a telescoping path. The distinguished final term
is the residual, so it requires no exclusions of its own. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Path

variable {k : ℕ}

abbrev Vec (k : ℕ) := Fin k → ℚ
def push (x : ℚ) (u : Vec k) : Vec (k+1) := Fin.cons x u
@[simp] lemma push_zero (x : ℚ) (u : Vec k) : push x u 0 = x := by simp [push]
@[simp] lemma push_succ (x : ℚ) (u : Vec k) (i : Fin k) :
    push x u i.succ = u i := by simp [push]
@[simp] lemma tail_push (x : ℚ) (u : Vec k) : Fin.tail (push x u) = u := Fin.tail_cons _ _

def dot (a u : Vec k) := ∑ i, a i * u i

@[simp] lemma dot_push (c t : ℚ) (a u : Vec k) :
    dot (push c a) (push t u) = c*t + dot a u := by
  simp [dot,Fin.sum_univ_succ]

def Clean (b : ℚ) (a u : Vec k) : Prop :=
  ∀ I : Finset (Fin k), (∑ i ∈ I, a i*u i) ≠ b ∧
    ((∑ i ∈ I, a i*u i) = 0 → I = ∅)

def forbidden (b : ℚ) (a u : Vec k) : Finset ℚ :=
  let L := univ.powerset.image (fun I : Finset (Fin k) => ∑ i ∈ I, a i * u i)
  (L.image fun x => -x) ∪ (L.image fun x => b-x)

lemma forbidden_card (b : ℚ) (a u : Vec k) :
    (forbidden b a u).card ≤ 2 * 2^k := by
  let L := univ.powerset.image (fun I : Finset (Fin k) => ∑ i ∈ I, a i * u i)
  have hL : L.card ≤ 2^k := card_image_le.trans (by simp)
  exact (card_union_le _ _).trans
    ((Nat.add_le_add (card_image_le.trans hL) (card_image_le.trans hL)).trans_eq (two_mul _).symm)

lemma sum_tail (c t : ℚ) (a u : Vec k) (I : Finset (Fin (k+1))) :
    (∑ i ∈ I, push c a i * push t u i) =
      (if 0 ∈ I then c*t else 0) +
        ∑ i ∈ univ.filter (fun i : Fin k => i.succ ∈ I), a i*u i := by
  have hI : I = univ.filter (fun i => i ∈ I) := by ext; simp
  conv_lhs => rw [hI,sum_filter,Fin.sum_univ_succ]
  simp only [push_zero,push_succ,sum_filter]

variable {b c t : ℚ} {a u : Vec k}

lemma clean_push (h : Clean b a u) (hf : c*t ∉ forbidden b a u) :
    Clean b (push c a) (push t u) := by
  intro I
  let J := univ.filter (fun i : Fin k => i.succ ∈ I)
  have hj := h J
  rw [sum_tail]
  by_cases h0 : 0 ∈ I
  · rw [ite_eq_left h0]
    constructor
    · intro he
      apply hf
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_image.mpr
        ⟨J,mem_powerset.mpr (subset_univ _),rfl⟩, (eq_sub_of_add_eq he).symm⟩)
    · intro he
      exfalso
      apply hf
      exact mem_union_left _ (mem_image.mpr ⟨_,mem_image.mpr
        ⟨J,mem_powerset.mpr (subset_univ _),rfl⟩, (eq_neg_of_add_eq_zero_left he).symm⟩)
  · rw [ite_eq_right h0,zero_add]
    refine ⟨hj.1,fun he => ?_⟩
    have hJ := hj.2 he
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    cases i using Fin.cases with
    | zero => exact h0 hi
    | succ i =>
      have hm : i ∈ J := mem_filter.mpr ⟨mem_univ _,hi⟩
      simp [hJ] at hm

lemma residual (h : Clean b a u) (he : c*t + dot a u = b) :
    ∀ I : Finset (Fin (k+1)), I.Nonempty → (∑ i ∈ I, push c a i * push t u i) ≠ 0 := by
  intro I hI hz
  rw [sum_tail] at hz
  let J := univ.filter (fun i : Fin k => i.succ ∈ I)
  by_cases h0 : 0 ∈ I
  · rw [ite_eq_left h0] at hz
    have hj := sum_add_sum_compl J (fun i => a i * u i)
    apply (h Jᶜ).1
    unfold dot at he
    change c*t + ∑ i ∈ J, a i*u i = 0 at hz
    linarith
  · rw [ite_eq_right h0,zero_add] at hz
    have hJ := (h J).2 hz
    obtain ⟨i,hi⟩ := hI
    cases i using Fin.cases with
    | zero => exact h0 hi
    | succ i =>
      have hm : i ∈ J := mem_filter.mpr ⟨mem_univ _,hi⟩
      simp [hJ] at hm

lemma finish_equation (hb : b ≠ 0) (h : Clean b a u) (he : c*t + dot a u = b) :
    IsNonDegenerate (fun i => push c a i / b) (push t u) := by
  have h1 (i : Fin (k+1)) : push c a i * push t u i ≠ 0 := by
    simpa using residual h he {i} (singleton_nonempty _)
  have hsum (I : Finset (Fin (k+1))) :
      (∑ i ∈ I, push c a i / b * push t u i) = (∑ i ∈ I, push c a i * push t u i) / b := by
    simp only [div_mul_eq_mul_div,sum_div]
  refine ⟨fun i => div_ne_zero (left_ne_zero_of_mul (h1 i)) hb,
    fun i => right_ne_zero_of_mul (h1 i),?_,?_⟩
  · rw [hsum]
    change dot (push c a) (push t u) / b = 1
    rw [dot_push,he,div_self hb]
  · intro I hI _
    rw [hsum]
    exact div_ne_zero (residual h he I hI) hb

end Erdos52.Path
end SourceSubsums

/- Erdos52/Branches.lean -/
section SourceBranches
/-! Count admissible extensions as *different tuples*. Paths with different
tails are disjoint. The two-color core will be used one side at a time. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Path

def tip : (k : ℕ) → Vec k → ℚ
  | 0, _ => 1
  | _+1, u => u 0

def Trail (Γ : ℚ → Prop) : (k : ℕ) → Vec k → Prop
  | 0, _ => True
  | k+1, u => 0 < u 0 ∧ Γ (u 0 / tip k (Fin.tail u)) ∧ Trail Γ k (Fin.tail u)

variable {k : ℕ} {Γ : ℚ → Prop} {a u : Vec k}

lemma tip_pos (h : Trail Γ k u) : 0 < tip k u := by
  cases k with
  | zero => simp [tip]
  | succ k => exact h.1

@[simp] lemma trail_push {t : ℚ} :
    Trail Γ (k+1) (push t u) ↔ 0 < t ∧ Γ (t / tip k u) ∧ Trail Γ k u := by
  rw [Trail,push_zero,tail_push]

variable {S : Finset ℚ} {X Y : ℚ → ℚ} {d : ℝ} {b c : ℚ}

structure Side (S : Finset ℚ) (X : ℚ → ℚ) (Γ : ℚ → Prop) (d : ℝ) : Prop where
  pos : ∀ v ∈ S, 0 < X v
  inj : Function.Injective X
  large : ∀ v ∈ S, d ≤ ((S.filter fun z => Γ (X v / X z)).card:ℝ)

def Prefix (S : Finset ℚ) (X : ℚ → ℚ) (Γ : ℚ → Prop)
    (b : ℚ) (a u : Vec k) : Prop :=
  Trail Γ k u ∧ Clean b a u ∧ ∃ v ∈ S, tip k u * X v + dot a u = b

/-- All possible new leading entries in one extension, except for those
that would create a zero subsum or make a subsum equal to b. -/
lemma choices {m : ℕ} (hX : Side S X Γ (2*d)) (hc : c ≠ 0)
    (hm : k ≤ m) (hd : (2:ℝ)*2^m ≤ d) (hu : Prefix S X Γ b a u) :
    ∃ L : Finset ℚ, d ≤ L.card ∧ ∀ t ∈ L,
      Trail Γ (k+1) (push t u) ∧ Clean b (push c a) (push t u) ∧
      ∃ z ∈ S, t * X z + dot a u = b := by
  obtain ⟨ht,hs,v,hv,he⟩ := hu
  let R := S.filter fun z => Γ (X v / X z)
  let f := fun z => tip k u * X v / X z
  let B := (forbidden b a u).image fun w => w / c
  have htip := tip_pos ht
  have hpos := hX.pos v hv
  have hf : Function.Injective f := by
    intro i j h
    apply hX.inj
    unfold f at h
    rw [div_eq_mul_inv,div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ (mul_pos htip hpos).ne' h)
  refine ⟨R.image f \ B,?_,?_⟩
  · have hB : (B.card:ℝ) ≤ d := by
      have hnat : B.card ≤ 2 * 2^m := card_image_le.trans
        ((forbidden_card b a u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)))
      exact (show (B.card:ℝ) ≤ 2 * 2^m by exact_mod_cast hnat).trans hd
    have hh : ((R.image f).card:ℝ) ≤ (R.image f \ B).card + (B.card:ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := R.image f) (t := B))
    rw [card_image_of_injective _ hf] at hh
    have hl : 2*d ≤ R.card := hX.large v hv
    linarith
  · intro t ht'
    obtain ⟨ht',hn⟩ := mem_sdiff.mp ht'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht'
    obtain ⟨hz,hr⟩ := mem_filter.mp hz
    have hz' := hX.pos z hz
    refine ⟨trail_push.mpr ⟨div_pos (mul_pos htip hpos) hz',?_,ht⟩,
      clean_push hs ?_,z,hz,?_⟩
    · rw [show f z / tip k u = X v / X z by unfold f; field_simp]
      exact hr
    · intro h
      exact hn (mem_image.mpr ⟨_,h,mul_div_cancel_left₀ _ hc⟩)
    · unfold f
      rwa [div_mul_cancel₀ _ hz'.ne']

/-- Multiplication of real lower bounds for dependent choices. -/
lemma grow (F : Finset (Vec k)) (P : Vec (k+1) → Prop)
    (h : ∀ u ∈ F, ∃ L : Finset ℚ, d ≤ L.card ∧ ∀ t ∈ L, P (push t u)) :
    ∃ G : Finset (Vec (k+1)), (F.card:ℝ)*d ≤ G.card ∧ ∀ w ∈ G, P w := by
  choose! L hL hp using h
  let f : (Σ _ : Vec k, ℚ) → Vec (k+1) := fun p => push p.2 p.1
  have hi : Function.Injective f := by
    rintro ⟨u,t⟩ ⟨v,s⟩ he
    change push t u = push s v at he
    have h1 : u = v := by simpa using congrArg Fin.tail he
    have h2 : t = s := by simpa using congrFun he 0
    rw [h1,h2]
  refine ⟨(F.sigma L).image f,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_sigma,Nat.cast_sum]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := F) hL
  · intro w hw
    obtain ⟨⟨u,t⟩,h,rfl⟩ := mem_image.mp hw
    exact hp u (mem_sigma.mp h).1 t (mem_sigma.mp h).2

end Erdos52.Path
end SourceBranches

/- Erdos52/ValuationBox.lean -/
section SourceValuationBox
/-! Pass from overlaps of adjacent ratios to one overlap in valuation
space. The triangular change of coordinates preserves the volume exactly. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Path
noncomputable section

def hit {G : Type} [AddCommGroup G] [DecidableEq G] (B : Finset G) (v : G) : Finset G :=
  B.filter fun x => v + x ∈ B

variable {Z : Finset ℚ} {n k : ℕ} {θ : ℝ}

lemma val_image_card (hp : Positive Z) : (Z.image valVec).card = Z.card :=
  card_image_of_injOn fun x hx y hy h => eq_of_valVec_eq_pos (hp x hx) (hp y hy) h

lemma single_hit (hp : Positive Z) {q : ℚ} (hq : mulOverlap Z n θ q) :
    (n:ℝ)^(-θ)*Z.card ≤ (hit (Z.image valVec) (valVec q)).card := by
  apply hq.2.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun y => valVec (y/q))
  · intro y hy
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    change valVec (q * x / q) ∈ hit (Z.image valVec) (valVec q)
    rw [mul_div_cancel_left₀ _ hq.1.ne']
    exact mem_filter.mpr ⟨mem_image_of_mem _ hx,by
      rw [← valVec_mul hq.1.ne' (hp x hx).ne']
      exact mem_image_of_mem _ hy⟩
  · intro x hx y hy he
    apply (div_left_inj' hq.1.ne').mp
    exact eq_of_valVec_eq_pos (div_pos (hp x (mem_inter.mp hx).1) hq.1)
      (div_pos (hp y (mem_inter.mp hy).1) hq.1) he

abbrev Lattice (k : ℕ) := Fin k → ValGroup

def head : (k : ℕ) → Lattice k → ValGroup
  | 0, _ => 0
  | _+1, v => v 0

def glue (p : ValGroup × Lattice k) : Lattice (k+1) :=
  Fin.cons (p.1 + head k p.2) p.2

theorem glue_inj : Function.Injective (glue (k := k)) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  have huv : u = v := by simpa [glue] using congrArg Fin.tail h
  subst v
  have hxy : x = y := by simpa [glue] using congrFun h 0
  rw [hxy]

def box (Z : Finset ℚ) : (k : ℕ) → Finset (Lattice k)
  | 0 => {0}
  | k+1 => ((Z.image valVec) ×ˢ box Z k).image glue

lemma box_volume (hp : Positive Z) (k : ℕ) : (box Z k).card = Z.card ^ k := by
  induction k with
  | zero => simp [box]
  | succ k ih => rw [box,card_image_of_injective _ glue_inj,card_product,val_image_card hp,ih,pow_succ']

lemma head_add (u v : Lattice k) : head k (u+v) = head k u + head k v := by
  cases k <;> simp [head]

lemma head_val (u : Vec k) : head k (tupleValVec u) = valVec (tip k u) := by
  cases k with
  | zero =>
    have h := valVec_mul (x := 1) (y := 1) one_ne_zero one_ne_zero
    simpa [head,tip] using (show 0 = valVec 1 by
      rw [one_mul] at h
      exact add_left_cancel (by rw [add_zero]; exact h))
  | succ k => rfl

lemma add_glue {t : ℚ} {u : Vec k} (ht : 0 < t) (hu : 0 < tip k u)
    (x : ValGroup) (v : Lattice k) :
    tupleValVec (push t u) + glue (x,v) =
    glue (valVec (t / tip k u) + x, tupleValVec u + v) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [Pi.add_apply,glue,Fin.cons_zero,head_add,head_val,valVec_div ht.ne' hu.ne']
    change valVec t + (x + head k v) = _
    abel
  | succ i => simp [tupleValVec,glue]

theorem box_hit (hp : Positive Z) {u : Vec k} (hu : Trail (mulOverlap Z n θ) k u) :
    ((n:ℝ)^(-θ)*Z.card)^k ≤ (hit (box Z k) (tupleValVec u)).card := by
  induction k with
  | zero =>
    have hv : tupleValVec u = 0 := by funext i; exact Fin.elim0 i
    simp [hit,box,hv]
  | succ k ih =>
    let t := u 0
    let w : Vec k := Fin.tail u
    have he : u = push t w := (Fin.cons_self_tail u).symm
    rw [he] at hu ⊢
    obtain ⟨ht,hq,hw⟩ := trail_push.mp hu
    let A := hit (Z.image valVec) (valVec (t / tip k w))
    let B := hit (box Z k) (tupleValVec w)
    have hsub : (A ×ˢ B).image glue ⊆ hit (box Z (k+1)) (tupleValVec (push t w)) := by
      intro p h
      obtain ⟨⟨x,v⟩,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hv⟩ := mem_product.mp hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      apply mem_filter.mpr
      rw [add_glue ht (tip_pos hw),box]
      exact ⟨mem_image_of_mem glue (mem_product.mpr ⟨hx,hv⟩),
        mem_image_of_mem glue (mem_product.mpr ⟨hx',hv'⟩)⟩
    rw [pow_succ']
    have hsize := card_le_card hsub
    rw [card_image_of_injective _ glue_inj,card_product] at hsize
    apply (mul_le_mul (single_hit hp hq) (ih hw) (pow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)).trans
    exact_mod_cast hsize

end
end Erdos52.Path
end SourceValuationBox

/- Erdos52/IncidenceEntropy.lean -/
section SourceIncidenceEntropy
/-! From correlated multiplicative entropy to a bound on the number of
high-overlap solutions. The law used here is uniform on all incidences.
Its first marginal need not be uniform on the solutions. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Erdos52.Path

def EntropyAt (k : ℕ) (ε C : ℝ) : Prop :=
  ∀ (a : Vec k) (μ : FinDist (Vec k × Lattice k)),
    (∀ u ∈ (μ.map Prod.fst).supp, IsNonDegenerate a u) →
    (1-ε) * (entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd)) -
      2 * mutualInfo μ - C ≤ entropy (μ.map (fun p => tupleValVec p.1 + p.2))

/-- An explicit arithmetic hypothesis. The nondegeneracy requirement
applies to every point in the support, including in the normalized case. -/
def CorrelatedEntropy : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 ≤ C ∧ EntropyAt k ε C

namespace Path
noncomputable section
variable {k : ℕ} {E : Finset (Vec k)} {B : Finset (Lattice k)} {a : Vec k}

def incidences (E : Finset (Vec k)) (B : Finset (Lattice k)) :=
  (E ×ˢ B).filter fun p => tupleValVec p.1 + p.2 ∈ B

lemma incidence_mem {u : Vec k} {v : Lattice k} :
    (u,v) ∈ incidences E B ↔ u ∈ E ∧ v ∈ B ∧ tupleValVec u + v ∈ B := by
  simp [incidences,and_assoc]

lemma incidence_size {t : ℝ} (ht : ∀ u ∈ E, t ≤ (hit B (tupleValVec u)).card) :
    (E.card:ℝ)*t ≤ (incidences E B).card := by
  have he : (incidences E B).card = ∑ u ∈ E, ((incidences E B).filter fun p => p.1 = u).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (by
      rintro ⟨u,v⟩ h
      exact (incidence_mem.mp h).1)
  rw [he,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun u hu => (ht u hu).trans (Nat.cast_le.mpr ?_)
  apply card_le_card_of_injOn (fun v => (u,v))
  · intro v hv
    exact mem_filter.mpr ⟨incidence_mem.mpr ⟨hu,mem_filter.mp hv⟩,rfl⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2

lemma in_support {α β : Type} (μ : FinDist α) (f : α → β) (y : β)
    (hy : y ∈ (μ.map f).supp) : ∃ x ∈ μ.supp, f x = y := mem_image.mp hy

lemma uniform_map_bound {α β : Type} {F : Finset α} (hF : F.Nonempty)
    (f : α → β) {S : Finset β} (h : ∀ x ∈ F, f x ∈ S) :
    entropy ((FinDist.uniform F hF).map f) ≤ Real.logb 2 (S.card:ℝ) := by
  apply entropy_le_log2_card_of_subset
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact h x hx

/-- The information penalty is paid only on the loss of incidence volume. -/
theorem incidence_entropy {ε C q : ℝ} (hε : 0 ≤ ε)
    (hce : EntropyAt k ε C) (hnd : ∀ u ∈ E, IsNonDegenerate a u)
    (hne : (incidences E B).Nonempty)
    (hsize : Real.logb 2 (E.card:ℝ) + Real.logb 2 (B.card:ℝ) - q ≤
      Real.logb 2 ((incidences E B).card:ℝ)) :
    (1-ε)*Real.logb 2 (E.card:ℝ) ≤ 2*q + ε*Real.logb 2 (B.card:ℝ) + C := by
  let μ := FinDist.uniform (incidences E B) hne
  have h1 : entropy (μ.map Prod.fst) ≤ Real.logb 2 (E.card:ℝ) :=
    uniform_map_bound hne Prod.fst (by rintro ⟨u,v⟩ h; exact (incidence_mem.mp h).1)
  have h2 : entropy (μ.map Prod.snd) ≤ Real.logb 2 (B.card:ℝ) :=
    uniform_map_bound hne Prod.snd (by rintro ⟨u,v⟩ h; exact (incidence_mem.mp h).2.1)
  have h3 : entropy (μ.map (fun p => tupleValVec p.1 + p.2)) ≤ Real.logb 2 (B.card:ℝ) :=
    uniform_map_bound hne _ (by rintro ⟨u,v⟩ h; exact (incidence_mem.mp h).2.2)
  have he := hce a μ (by
    intro u hu
    obtain ⟨⟨x,y⟩,h,rfl⟩ := in_support μ Prod.fst u hu
    exact hnd _ (incidence_mem.mp h).1)
  have hr : entropy μ = Real.logb 2 ((incidences E B).card:ℝ) := entropy_uniform _ _
  unfold mutualInfo at he
  linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hε]

variable {n J : ℕ} {Z : Finset ℚ} {θ ε C : ℝ}

theorem log_record (hn : 1 < (n:ℝ)) (hz : Z.Nonempty) (hp : Positive Z)
    (he : E.Nonempty) (hε : 0 ≤ ε) (hce : EntropyAt k ε C)
    (hu : ∀ u ∈ E, Trail (mulOverlap Z n θ) k u ∧ IsNonDegenerate a u) :
    (1-ε)*Real.logb 2 (E.card:ℝ) ≤ 2*((k:ℝ)*θ*Real.logb 2 n) +
      ε*((k:ℝ)*Real.logb 2 Z.card) + C := by
  have hn0 : (0:ℝ) < n := by linarith
  have hz0 : (0:ℝ) < Z.card := Nat.cast_pos.mpr (card_pos.mpr hz)
  have he0 : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr he)
  have hs := incidence_size (B := box Z k)
    (fun u hu' => box_hit hp (hu u hu').1)
  have h0 : 0 < (E.card:ℝ)*((n:ℝ)^(-θ)*Z.card)^k := by positivity
  have hne := card_pos.mp (Nat.cast_pos.mp (h0.trans_le hs))
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) h0 hs
  rw [Real.logb_mul he0.ne' (by positivity), Real.logb_pow,
    Real.logb_mul (by positivity) hz0.ne',Real.logb_rpow_eq_mul_logb_of_pos hn0] at hl
  have hv : Real.logb 2 ((box Z k).card:ℝ) = (k:ℝ)*Real.logb 2 Z.card := by
    rw [box_volume hp,Nat.cast_pow,Real.logb_pow]
  rw [← hv]
  exact incidence_entropy hε hce (fun u hu' => (hu u hu').2) hne (by rw [hv]; linarith)

end
end Path
end Erdos52
end SourceIncidenceEntropy

/- Erdos52/LinearEntropy.lean -/
section SourceLinearEntropy
/-! Normalized equations, including the condition on *every* nonempty
subsum. Signed rational coordinates are allowed. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path Erdos52.Split
noncomputable section

variable {r : ℕ} {Ω : Type} {ε C : ℝ}

/-- Normalization keeps the nondegenerate locus. -/
def Valid (x : Vec r) : Prop :=
  (∑ i, x i) = 1 ∧ ∀ I : Finset (Fin r), I.Nonempty → (∑ i ∈ I, x i) ≠ 0

lemma Valid.ne {x : Vec r} (h : Valid x) (i : Fin r) : x i ≠ 0 := by
  simpa using h.2 {i} (singleton_nonempty i)

lemma Valid.torus {x : Vec r} (h : Valid x) : InHyperplaneTorus x := ⟨h.ne,h.1⟩

def output (X : Ω → Vec r) (Y : Ω → Lattice r) (i : Ω) :=
  tupleValVec (X i) + Y i

def loss (ε : ℝ) (μ : FinDist Ω) (X : Ω → Vec r) (Y : Ω → Lattice r) :=
  cost ε μ X Y (output X Y)

def Bound (r : ℕ) (ε C : ℝ) : Prop :=
  ∀ (Ω : Type) (μ : FinDist Ω) (X : Ω → Vec r) (Y : Ω → Lattice r),
    (∀ i ∈ μ.supp, Valid (X i)) → loss ε μ X Y ≤ C

lemma normalize {a x : Vec r} (h : IsNonDegenerate a x) :
    Valid (fun j => a j*x j) := by
  refine ⟨h.2.2.1,fun I hI => ?_⟩
  by_cases hu : I = univ
  · rw [hu,h.2.2.1]
    exact one_ne_zero
  · exact h.2.2.2 I hI hu

lemma scale_bound (he : 0 ≤ ε) (h : Bound r ε C) (μ : FinDist Ω)
    (X : Ω → Vec r) (Y : Ω → Lattice r) (a : Vec r)
    (hx : ∀ i ∈ μ.supp, IsNonDegenerate a (X i)) :
    loss ε μ X Y ≤ C := by
  let X' := fun i j => a j * X i j
  have hv (i : Ω) (hi : i ∈ μ.supp) : Valid (X' i) := normalize (hx i hi)
  apply le_trans _ (h Ω μ X' Y hv)
  refine reindex μ X Y (output X Y) he X' Y (output X' Y) ?_ (fun _ _ _ _ => Iff.rfl) ?_
  · intro i hi j _ 
    constructor
    · intro e; unfold X'; rw [e]
    · intro e; funext k
      exact mul_left_cancel₀ ((hx i hi).1 k) (congrFun e k)
  · intro i hi j hj e
    funext k
    have h' := congrFun e k
    simp only [output,Pi.add_apply,tupleValVec,X'] at h' ⊢
    rw [valVec_mul ((hx i hi).1 k) ((hx i hi).2.1 k),
      valVec_mul ((hx j hj).1 k) ((hx j hj).2.1 k),add_assoc,add_assoc,h']

lemma map_supp {α β : Type} (μ : FinDist α) (f : α → β) {x : α} (h : x ∈ μ.supp) :
    f x ∈ (μ.map f).supp := mem_image_of_mem f h

theorem entropy_of_bound (he : 0 ≤ ε) (h : Bound r ε C) : EntropyAt r ε C := by
  intro a μ hm
  have hnd (p : Vec r × Lattice r) (hp : p ∈ μ.supp) : IsNonDegenerate a p.1 :=
    hm _ (map_supp μ Prod.fst hp)
  have hc := scale_bound he h μ Prod.fst Prod.snd a hnd
  unfold loss cost H at hc
  rw [entropy_map_of_injective μ (show Function.Injective (pair Prod.fst Prod.snd) from
    fun _ _ h => h)] at hc
  unfold mutualInfo
  change 2*entropy μ - (1+ε)*(entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd)) -
    entropy (μ.map (fun p => tupleValVec p.1 + p.2)) ≤ C at hc
  linarith

lemma one_dimensional (he : 0 ≤ ε) : Bound 1 ε 0 := by
  intro Ω μ X Y hx
  have hc (i : Ω) (hi : i ∈ μ.supp) : X i = fun _ => 1 := by
    funext j
    fin_cases j
    simpa using (hx i hi).1
  have hj : H μ (pair X Y) ≤ H μ Y :=
    project μ _ _ (fun y => ((fun _ => 1),y)) (fun i hi => Prod.ext (hc i hi) rfl)
  have hp : H μ Y ≤ H μ (output X Y) := by
    apply project μ _ _ id
    intro i hi
    funext j
    simp [output,hc i hi,tupleValVec,valVec_one]
  have hu : 0 ≤ H μ X := entropy_nonneg _
  have hv : 0 ≤ H μ Y := entropy_nonneg _
  unfold loss cost
  linarith [mul_nonneg he (add_nonneg hu hv)]

end
end Erdos52.Equation
end SourceLinearEntropy

/- Erdos52/MinimalRelation.lean -/
section SourceMinimalRelation
/-! An extra homogeneous relation on the support gives a fixed minimal
vanishing block on a positive fraction of the law. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path Erdos52.Split
noncomputable section

variable {Ω : Type} {r : ℕ} {a x : Vec r} {I : Finset (Fin r)} {j : Fin r}

structure Minimal (a x : Vec r) (I : Finset (Fin r)) : Prop where
  nonempty : I.Nonempty
  nz : ∀ i ∈ I, a i ≠ 0
  vanishes : (∑ i ∈ I, a i*x i) = 0
  proper : ∀ J ⊆ I, J.Nonempty → J ≠ I → (∑ i ∈ J, a i*x i) ≠ 0

lemma minimal_exists (ha : a ≠ 0) (h : dot a x = 0) :
    ∃ I ∈ (univ : Finset (Fin r)).powerset, Minimal a x I := by
  let S := univ.filter fun i => a i ≠ 0
  have hs : S.Nonempty := by
    by_contra he
    apply ha
    ext i
    by_contra hn
    exact he ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  have hz : (∑ i ∈ S, a i*x i) = 0 := by
    refine (sum_subset (subset_univ S) ?_).trans h
    intro i _ hi
    have hh : a i = 0 := by
      by_contra hn
      exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
    simp [hh]
  let F := S.powerset.filter fun T => T.Nonempty ∧ ∑ i ∈ T, a i*x i = 0
  have hS : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs,hz⟩
  obtain ⟨I,hI,hm⟩ := F.exists_min_image card ⟨S,hS⟩
  obtain ⟨hi,hne,he⟩ := mem_filter.mp hI
  have hu := mem_powerset.mp hi
  refine ⟨I,mem_powerset.mpr (subset_univ _),hne,
    fun i h => (mem_filter.mp (hu h)).2,he,?_⟩
  intro T ht hn hne' hz'
  have hc := hm T (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hu),hn,hz'⟩)
  exact hne' (eq_of_subset_of_card_le ht hc)

lemma Minimal.erase_sum (h : Minimal a x I) (hj : j ∈ I) :
    (∑ i ∈ I.erase j, a i*x i) = -(a j*x j) := by
  have he := sum_erase_add _ (fun i => a i*x i) hj
  linarith [h.vanishes]

lemma Minimal.erase_ne (h : Minimal a x I) (hv : Valid x) (hj : j ∈ I) :
    (I.erase j).Nonempty := by
  by_contra hh
  have hs := h.erase_sum hj
  rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at hs
  exact (neg_ne_zero.mpr (mul_ne_zero (h.nz j hj) (hv.ne j))) hs.symm

theorem event_block {b : ℝ} (hb : 0 < b) (μ : FinDist Ω) (X : Ω → Vec r)
    (ha : a ≠ 0) (h : b ≤ μ.prob (fun i => dot a (X i) = 0)) :
    ∃ I : Finset (Fin r), b/(2:ℝ)^r ≤ μ.prob (fun i => Minimal a (X i) I) := by
  obtain ⟨I,_,hh⟩ := pigeon μ (s := (univ : Finset (Fin r)).powerset)
    hb h (fun I i => Minimal a (X i) I) (fun _ _ hv => minimal_exists ha hv)
  refine ⟨I,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  simpa using hh

/-- Enumerating a coordinate set without building an order into the argument. -/
def idx (A : Finset (Fin r)) (t : Fin A.card) : Fin r := (A.equivFin.symm t).val

lemma idx_inj (A : Finset (Fin r)) : Function.Injective (idx A) :=
  fun _ _ he => A.equivFin.symm.injective (Subtype.ext he)

lemma idx_mem (A : Finset (Fin r)) (t : Fin A.card) : idx A t ∈ A :=
  (A.equivFin.symm t).property

lemma idx_surj (A : Finset (Fin r)) {j : Fin r} (hj : j ∈ A) :
    ∃ t, idx A t = j := by
  refine ⟨A.equivFin ⟨j,hj⟩,?_⟩
  simp [idx]

lemma idx_sum (A : Finset (Fin r)) (f : Fin r → ℚ) :
    (∑ t, f (idx A t)) = ∑ i ∈ A, f i :=
  sum_bij (fun t _ => idx A t) (fun _ _ => idx_mem A _) (fun _ _ _ _ h => idx_inj A h)
    (fun _ hi => by obtain ⟨t,ht⟩ := idx_surj A hi; exact ⟨t,mem_univ _,ht⟩)
    (fun _ _ => rfl)

end
end Erdos52.Equation
end SourceMinimalRelation

/- Erdos52/EquationBlocks.lean -/
section SourceEquationBlocks
/-! Two strictly smaller equations. The first has the ratios inside
the chosen block. Its value fixes the coefficients of the second. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path
noncomputable section

variable {r : ℕ} {a x : Vec r} {I A : Finset (Fin r)} {j : Fin r}

def ratios (A : Finset (Fin r)) (j : Fin r) (x : Vec r) : Vec A.card :=
  fun t => x (idx A t) / x j

def differences (A : Finset (Fin r)) (j : Fin r) (y : Lattice r) : Lattice A.card :=
  fun t => y (idx A t) - y j

def restrictTo {α : Type} (B : Finset (Fin r)) (x : Fin r → α) (t : Fin B.card) :=
  x (idx B t)

lemma from_sums (he : (∑ i, a i * x i) = 1)
    (hs : ∀ J : Finset (Fin r), J.Nonempty → (∑ i ∈ J, a i * x i) ≠ 0) :
    IsNonDegenerate a x := by
  have hn (i : Fin r) : a i*x i ≠ 0 := by simpa using hs {i} (singleton_nonempty i)
  exact ⟨fun i => left_ne_zero_of_mul (hn i),fun i => right_ne_zero_of_mul (hn i),
    he,fun J hJ _ => hs J hJ⟩

lemma from_subset (A : Finset (Fin r)) (a x : Vec r)
    (h : (∑ i ∈ A, a i*x i) = 1)
    (hs : ∀ J ⊆ A, J.Nonempty → (∑ i ∈ J, a i*x i) ≠ 0) :
    IsNonDegenerate (restrictTo A a) (restrictTo A x) := by
  apply from_sums
  · exact (idx_sum A (fun i => a i*x i)).trans h
  · intro J hJ
    have hsub : J.image (idx A) ⊆ A := by
      intro i hi
      obtain ⟨t,_,rfl⟩ := mem_image.mp hi
      exact idx_mem _ _
    have hn := hs _ hsub (hJ.image _)
    rw [sum_image (idx_inj A).injOn] at hn
    exact hn

def firstCoeff (A : Finset (Fin r)) (j : Fin r) (a : Vec r) : Vec A.card :=
  restrictTo A (fun i => a i / (-a j))

lemma first_eq (hm : Minimal a x I) (hx : Valid x) (hj : j ∈ I) :
    IsNonDegenerate (firstCoeff (I.erase j) j a) (ratios (I.erase j) j x) := by
  let d := -(a j * x j)
  have hd : d ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (hm.nz j hj) (hx.ne j))
  have he (S : Finset (Fin r)) : (∑ i ∈ S, a i / (-a j) * (x i / x j)) =
      (∑ i ∈ S, a i*x i) / d := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [div_mul_div_comm,neg_mul]
  apply from_subset (I.erase j) (fun i => a i / (-a j)) (fun i => x i / x j)
  · rw [he,hm.erase_sum hj]
    exact div_self hd
  · intro J hJ hne
    rw [he]
    apply div_ne_zero _ hd
    apply hm.proper J (hJ.trans (erase_subset _ _)) hne
    intro heq
    exact notMem_erase j I (hJ (heq ▸ hj))

def coeff (j : Fin r) {k : ℕ} (s : Vec k) (i : Fin r) : ℚ :=
  if i = j then 1 + ∑ t, s t else 1

lemma block_sum (hx : Valid x)
    (B : Finset (Fin r)) (hs : B ⊆ Aᶜ) :
    (∑ i ∈ B, coeff j (ratios A j x) i * x i) =
      ∑ i ∈ (if j ∈ B then B ∪ A else B), x i := by
  have hx' : (∑ t, ratios A j x t)*x j = ∑ i ∈ A, x i := by
    unfold ratios
    rw [← sum_div,div_mul_cancel₀ _ (hx.ne j),idx_sum A x]
  have hp (i : Fin r) :
      coeff j (ratios A j x) i * x i = x i + if j = i then (∑ t, ratios A j x t)*x j else 0 := by
    by_cases h : i = j
    · subst i; simp [coeff,add_mul]
    · simp [coeff,h,Ne.symm h]
  simp_rw [hp]
  rw [sum_add_distrib,sum_ite_eq,hx']
  by_cases h : j ∈ B
  · have hd : Disjoint B A := disjoint_left.mpr (fun _ hi => mem_compl.mp (hs hi))
    rw [ite_eq_left h,ite_eq_left h,sum_union hd]
  · simp [h]

def secondCoeff (A : Finset (Fin r)) (j : Fin r) (s : Vec A.card) : Vec (Aᶜ.card) :=
  restrictTo Aᶜ (coeff j s)

lemma second_eq (hj : j ∉ A) (hx : Valid x) :
    IsNonDegenerate (secondCoeff A j (ratios A j x)) (restrictTo Aᶜ x) := by
  apply from_subset Aᶜ (coeff j (ratios A j x)) x
  · rw [block_sum hx _ Subset.rfl,ite_eq_left (mem_compl.mpr hj),show Aᶜ ∪ A = univ by ext i; simp only [mem_union,mem_compl,mem_univ,iff_true]; exact or_iff_not_imp_left.mpr not_not.mp]
    exact hx.1
  · intro B hs hb
    rw [block_sum hx B hs]
    apply hx.2
    split
    · exact hb.mono subset_union_left
    · exact hb

lemma prod_ratios (A : Finset (Fin r)) (j : Fin r) (hx : Valid x) (y : Lattice r) :
    tupleValVec (ratios A j x) + differences A j y =
    differences A j (tupleValVec x + y) := by
  funext t
  simp only [Pi.add_apply,tupleValVec,ratios,differences,valVec_div (hx.ne _) (hx.ne j)]
  abel

lemma undo_ratios {α : Type} (F : α → α → α) {u v : Fin r → α} (hj : j ∉ A)
    (h : ∀ i ∈ A, F (u i) (u j) = F (v i) (v j))
    (hi : Function.Injective (fun z => F z (u j)))
    (hrest : restrictTo Aᶜ u = restrictTo Aᶜ v) : u = v := by
  have he (i : Fin r) (hI : i ∉ A) : u i = v i := by
    obtain ⟨t,rfl⟩ := idx_surj Aᶜ (mem_compl.mpr hI)
    exact congrFun hrest t
  funext i
  by_cases hI : i ∈ A
  · apply hi
    simpa only [he j hj] using h i hI
  · exact he i hI

end
end Erdos52.Equation
end SourceEquationBlocks

/- Erdos52/ValuationBit.lean -/
section SourceValuationBit
/-! A bit of an integer translate readable from the sum, without a
positivity assumption on either summand. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Rare

def digit (k : ℕ) (z : ℤ) : Bool := decide ((z / 2^k) % 2 = 1)

lemma digit_add {k : ℕ} {x : ℤ} (hx : (2:ℤ)^k ∣ x) (y : ℤ) :
    xor (digit k x) (digit k y) = digit k (x + y) := by
  obtain ⟨q,rfl⟩ := hx
  have hn : (2:ℤ)^k ≠ 0 := by positivity
  unfold digit
  rw [Int.mul_ediv_cancel_left q hn,add_comm,Int.add_mul_ediv_left _ _ hn,
    Int.add_emod]
  rcases Int.emod_two_eq_zero_or_one q with h|h <;>
    rcases Int.emod_two_eq_zero_or_one (y / (2:ℤ)^k) with h'|h' <;> simp [h,h']

lemma lowest {Ω : Type} (S : Finset Ω) (x : Ω → ℤ) (h : ∃ i ∈ S, x i ≠ 0) :
    ∃ k : ℕ, (∀ i ∈ S, (2:ℤ)^k ∣ x i) ∧ ∃ i ∈ S, digit k (x i) = true := by
  have he : ∃ k : ℕ, ∃ i ∈ S, ¬ (2:ℤ)^(k+1) ∣ x i := by
    obtain ⟨i,hi,hx⟩ := h
    refine ⟨(x i).natAbs,i,hi,fun hd => ?_⟩
    have hdiv : (2:ℕ)^((x i).natAbs+1) ∣ (x i).natAbs := by
      rw [← Int.natCast_dvd]
      exact_mod_cast hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hdiv
    exact (not_le.mpr (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)))) hle
  let k := Nat.find he
  have hall (i : Ω) (hi : i ∈ S) : (2:ℤ)^k ∣ x i := by
    by_cases hk : k = 0
    · simp [hk]
    by_contra hn
    exact Nat.find_min he (show k-1 < k by omega)
      ⟨i,hi,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
  obtain ⟨i,hi,hn⟩ := Nat.find_spec he
  refine ⟨k,hall,i,hi,?_⟩
  obtain ⟨q,hq⟩ := hall i hi
  have hodd : q % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one q with hq'|hq'
    · obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero hq'
      apply False.elim
      apply hn
      change (2:ℤ)^(k+1) ∣ x i
      exact ⟨z,by rw [hq,hz,pow_succ,mul_assoc]⟩
    · exact hq'
  unfold digit
  rw [hq,Int.mul_ediv_cancel_left q (by positivity),hodd]
  decide

end Erdos52.Rare
end SourceValuationBit

/- Erdos52/RarePrime.lean -/
section SourceRarePrime
/-! Rare prime step. At a split only the number of support points needs
to decrease. Even zero weights included in the declared support are safe. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path Erdos52.Split
noncomputable section

variable {Ω : Type} {r : ℕ} {ε C : ℝ} (μ : FinDist Ω)
    (X : Ω → Vec r) (Y : Ω → Lattice r)

def lower (ε C : ℝ) : Prop :=
  ∀ ν : FinDist Ω, ν.supp ⊆ μ.supp → ν.supp.card < μ.supp.card →
    loss ε ν X Y ≤ C

def primes := μ.supp.biUnion fun i => primeSupp (X i)

lemma prime_iff {x : Vec r} {p : ℕ} :
    p ∈ primeSupp x ↔ ∃ j, tupleValVec x j p ≠ 0 := by
  simp [primeSupp,tupleValVec,Finsupp.mem_support_iff]

lemma rare_prime (he : 0 < ε) (ih : lower μ X Y ε C)
    {p : ℕ} (hp : p ∈ primes μ X)
    (hr : μ.prob (fun i => p ∈ primeSupp (X i)) ≤ Rare.threshold ε)
    (hr' : μ.prob (fun i => p ∈ primeSupp (X i)) < 1) :
    loss ε μ X Y ≤ C := by
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hp
  obtain ⟨j,hj⟩ := prime_iff.mp hh
  let x := fun i => tupleValVec (X i) j p
  obtain ⟨k,hk,i₁,hi₁,h1⟩ := Rare.lowest μ.supp x ⟨i,hi,hj⟩
  let f := fun v : Vec r => Rare.digit k (tupleValVec v j p)
  let g := fun v : Lattice r => Rare.digit k (v j p)
  let K := fun i => (f (X i),g (Y i))
  have hbit (i : Ω) : (K i).1 = true → p ∈ primeSupp (X i) := by
    intro hs
    apply prime_iff.mpr
    refine ⟨j,fun hz => ?_⟩
    simp [K,f,hz,Rare.digit] at hs
  have hsmall : (μ.map (Prod.fst ∘ K)).w true ≤ Rare.threshold ε := by
    change μ.prob (fun i => (K i).1 = true) ≤ _
    exact (prob_mono μ (fun i _ => hbit i)).trans hr
  have hstep := by_pair μ X Y (output X Y) he.le K Rare.parity f g g
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i hi => Rare.digit_add (hk i hi) (Y i j p))
  apply hstep.trans
  apply add_le_of_nonpos_of_le (bit_cost μ he K hsmall)
  apply avg_le
  intro b hb
  apply ih
  · exact fun _ h => ((given_mem μ K hb).mp h).1
  · apply card_given_lt μ K hb
    by_contra! h
    apply (ne_of_lt hr')
    apply prob_full
    intro v hv
    apply hbit
    rw [h v hv,← h i₁ hi₁]
    exact h1

end
end Erdos52.Equation
end SourceRarePrime

/- Erdos52/CommonWeight.lean -/
section SourceCommonWeight
/-! In the absence of a rare prime the expected support weight is large.
A direct average gives the high subset needed by the arithmetic covering
hypothesis. No choice of a height quantile is needed. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path Erdos52.Split
noncomputable section

variable {Ω : Type} {r : ℕ} {δ : ℝ} (μ : FinDist Ω) (X : Ω → Vec r)

lemma prime_sub {i : Ω} (hi : i ∈ μ.supp) : primeSupp (X i) ⊆ primes μ X :=
  fun _ hp => mem_biUnion.mpr ⟨i,hi,hp⟩

lemma log_nonneg {p : ℕ} (hp : p ∈ primes μ X) : 0 ≤ Real.logb 2 (p:ℝ) := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (mem_primeSupp.mp hi).1.one_lt.le)

lemma weight_mono {S : Finset ℕ} (h : S ⊆ primes μ X) :
    primeWeight S ≤ primeWeight (primes μ X) :=
  sum_le_sum_of_subset_of_nonneg h (fun _ hp _ => log_nonneg μ X hp)

lemma average_weight (hd : ∀ p ∈ primes μ X,
    δ ≤ μ.prob (fun i => p ∈ primeSupp (X i))) :
    δ * primeWeight (primes μ X) ≤ μ.expect (fun i => primeWeight (primeSupp (X i))) := by
  let S := primes μ X
  have he (i : Ω) (hi : i ∈ μ.supp) :
      S.filter (fun p => p ∈ primeSupp (X i)) = primeSupp (X i) := by
    ext p
    exact mem_filter.trans ⟨And.right,fun hp => ⟨prime_sub μ X hi hp,hp⟩⟩
  unfold primeWeight FinDist.expect
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, μ.prob (fun i => p ∈ primeSupp (X i)) * Real.logb 2 p :=
      sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hd p hp) (log_nonneg μ X hp)
    _ = _ := by
      simp only [prob_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      conv_rhs => rw [← he i hi,sum_filter,mul_sum]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : p ∈ primeSupp (X i) <;> simp [h]

def tall (δ : ℝ) (i : Ω) : Prop :=
  primeWeight (primes μ X) ≤ 4*r/δ * ratTupleHeight (X i)

theorem high_mass (hr : 1 ≤ r) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hv : ∀ i ∈ μ.supp, Valid (X i))
    (hd : ∀ p ∈ primes μ X, δ ≤ μ.prob (fun i => p ∈ primeSupp (X i))) :
    δ/2 ≤ μ.prob (tall μ X δ) := by
  let W := primeWeight (primes μ X)
  by_cases hw : 0 < W
  · have hbound (i : Ω) (hi : i ∈ μ.supp) :
        primeWeight (primeSupp (X i)) ≤ δ/2*W + (if tall μ X δ i then W else 0) := by
      split
      · exact (weight_mono μ X (prime_sub μ X hi)).trans
          (le_add_of_nonneg_left (by positivity))
      · next h =>
        have hlt : 4*r/δ * ratTupleHeight (X i) < W := not_le.mp h
        rw [div_mul_eq_mul_div,div_lt_iff₀ hδ] at hlt
        linarith [primeWeight_le_mul_ratTupleHeight hr (X i) (hv i hi).ne]
    have hu := μ.expect_mono hbound
    rw [FinDist.expect_add,FinDist.expect_const] at hu
    have hterm : μ.expect (fun i => if tall μ X δ i then W else 0) =
        μ.prob (tall μ X δ) * W := by
      rw [FinDist.expect,prob_sum,sum_mul]
      apply sum_congr rfl
      intro i _
      split <;> simp
    rw [hterm] at hu
    apply le_of_mul_le_mul_right _ hw
    have hl : δ*W ≤ _ := average_weight μ X hd
    linarith
  · have hf : μ.prob (tall μ X δ) = 1 := by
      apply prob_full
      intro i _
      have h : 0 ≤ ratTupleHeight (X i) := zero_le_one.trans (one_le_ratTupleHeight _)
      exact (not_lt.mp hw).trans (by positivity)
    linarith

/-- A bounded family of homogeneous relations captures a fixed mass. -/
theorem relation_mass (gp : CommonPrimeSupportGeneralPosition) (r : ℕ) (hr : 2 ≤ r)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ (Ω : Type) (μ : FinDist Ω) (X : Ω → Vec r),
      (∀ i ∈ μ.supp, Valid (X i)) →
      (∀ p ∈ primes μ X, δ ≤ μ.prob (fun i => p ∈ primeSupp (X i))) →
      ∃ a : Vec r, a ≠ 0 ∧ b ≤ μ.prob (fun i => dot a (X i) = 0) := by
  have hc : 0 < 4*(r:ℝ)/δ := by
    have : 0 < r := by omega
    positivity
  obtain ⟨B,hB⟩ := gp r hr _ hc
  refine ⟨δ/2/((B:ℝ)+1),by positivity,?_⟩
  intro Ω μ X hv hd
  have hm := high_mass μ X (by omega) hδ hδ' hv hd
  let E := (μ.supp.filter (tall μ X δ)).image X
  have he : E.Nonempty := by
    obtain ⟨i,hi,ht⟩ := support_witness μ ((by positivity : 0 < δ/2).trans_le hm)
    exact ⟨X i,mem_image_of_mem _ (mem_filter.mpr ⟨hi,ht⟩)⟩
  have hs : E.biUnion primeSupp ⊆ primes μ X := by
    intro p hp
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact prime_sub μ X (mem_filter.mp hi).1 hp
  have hvalid : ∀ x ∈ E, InHyperplaneTorus x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hv i (mem_filter.mp hi).1).torus
  have hw : commonPrimeWeight E ≤ 4*r/δ * E.inf' he ratTupleHeight := by
    obtain ⟨x,hx,hx'⟩ := exists_mem_eq_inf' he ratTupleHeight
    rw [hx']
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (weight_mono μ X hs).trans (mem_filter.mp hi).2
  obtain ⟨L,hl,hn,hcover⟩ := hB E he hvalid hw
  obtain ⟨a,ha,hlarge⟩ := pigeon μ (s := L) (by positivity : 0 < δ/2) hm
    (fun a i => dot a (X i) = 0)
    (fun i hi ht => hcover _ (mem_image_of_mem X (mem_filter.mpr ⟨hi,ht⟩)))
  refine ⟨a,hn a ha,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact hlarge.trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hl).trans
    (le_add_of_nonneg_right zero_le_one)) (μ.prob_nonneg _))

end
end Erdos52.Equation
end SourceCommonWeight

/- Erdos52/BlockInduction.lean -/
section SourceBlockInduction
/-! Elimination of a minimal vanishing block and the two nested inductions. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path Erdos52.Split
noncomputable section

variable {r : ℕ} {Ω : Type} {ε C M b : ℝ} {I A : Finset (Fin r)} {j : Fin r}
    (μ : FinDist Ω) (X : Ω → Vec r) (Y : Ω → Lattice r)

lemma within_key (he : 0 ≤ ε) (hj : j ∉ A)
    (hv : ∀ i ∈ μ.supp, Valid (X i)) (h : Bound Aᶜ.card ε M)
    (s : Vec A.card) (t : Lattice A.card)
    (hkey : ∀ i ∈ μ.supp, ratios A j (X i) = s ∧ differences A j (Y i) = t) :
    loss ε μ X Y ≤ M := by
  let U := fun i => restrictTo Aᶜ (X i)
  let V := fun i => restrictTo Aᶜ (Y i)
  have hnd (i : Ω) (hi : i ∈ μ.supp) : IsNonDegenerate (secondCoeff A j s) (U i) := by
    rw [← (hkey i hi).1]
    exact second_eq hj (hv i hi)
  apply le_trans _ (scale_bound he h μ U V _ hnd)
  apply reindex μ X Y (output X Y) he U V (output U V)
  · intro i hi l hl
    refine ⟨fun e => congrArg (restrictTo Aᶜ) e,fun hrest => ?_⟩
    apply undo_ratios (· / ·) hj _ (fun _ _ he => (div_left_inj' ((hv i hi).ne j)).mp he) hrest
    intro z hz
    obtain ⟨v,rfl⟩ := idx_surj A hz
    exact congrFun ((hkey i hi).1.trans (hkey l hl).1.symm) v
  · intro i hi l hl
    refine ⟨fun e => congrArg (restrictTo Aᶜ) e,fun hrest => ?_⟩
    apply undo_ratios (· - ·) hj _ (fun _ _ he => sub_left_inj.mp he) hrest
    intro z hz
    obtain ⟨v,rfl⟩ := idx_surj A hz
    exact congrFun ((hkey i hi).2.trans (hkey l hl).2.symm) v
  · intro i _ l _ h
    exact congrArg (restrictTo Aᶜ) h

def Smaller (r : ℕ) (ε M : ℝ) := ∀ d : ℕ, 1 ≤ d → d < r → Bound d ε M

theorem on_block (he : 0 ≤ ε) (sm : Smaller r ε M) {a : Vec r}
    (hv : ∀ i ∈ μ.supp, Valid (X i)) (hm : ∀ i ∈ μ.supp, Minimal a (X i) I) :
    loss ε μ X Y ≤ M + M := by
  obtain ⟨i,hi⟩ := μ.supp_nonempty
  obtain ⟨j,hj⟩ := (hm i hi).nonempty
  let A := I.erase j
  have ha : j ∉ A := notMem_erase _ _
  have h1 : 1 ≤ A.card := card_pos.mpr ((hm i hi).erase_ne (hv i hi) hj)
  have h2 : 1 ≤ Aᶜ.card := card_pos.mpr ⟨j,mem_compl.mpr ha⟩
  have hcard : Aᶜ.card = r - A.card := by rw [Finset.card_compl,Fintype.card_fin]
  have hA := sm _ h1 (by omega)
  have hB := sm _ h2 (by omega)
  let K := fun i => (ratios A j (X i),differences A j (Y i))
  let g := fun p : Vec A.card × Lattice A.card => tupleValVec p.1 + p.2
  have hstep := by_pair μ X Y (output X Y) he K g
    (ratios A j) (differences A j) (differences A j)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun u hu => prod_ratios A j (hv u hu) (Y u))
  apply hstep.trans
  apply add_le_add
  · exact scale_bound he hA μ (Prod.fst ∘ K) (Prod.snd ∘ K) (firstCoeff A j a)
      (fun u hu => first_eq (hm u hu) (hv u hu) hj)
  · apply avg_le
    intro v hv'
    apply within_key _ X Y he ha _ hB v.1 v.2
    · intro l hl
      exact Prod.mk.inj ((given_mem μ K hv').mp hl).2
    · exact fun l hl => hv l ((given_mem μ K hv').mp hl).1

theorem common_primes (he : 0 ≤ ε) (sm : Smaller r ε M)
    (hv : ∀ i ∈ μ.supp, Valid (X i)) (ih : lower μ X Y ε C)
    (hb : 0 < b) (hC : 2/(b/(2:ℝ)^r) + (M+M) ≤ C)
    {a : Vec r} (ha : a ≠ 0) (h : b ≤ μ.prob (fun i => dot a (X i) = 0)) :
    loss ε μ X Y ≤ C := by
  obtain ⟨I,hI⟩ := event_block hb μ X ha h
  let K := fun i => decide (Minimal a (X i) I)
  have hp : 0 < b/(2:ℝ)^r := by positivity
  have ht : b/(2:ℝ)^r ≤ (μ.map K).w true := by
    change _ ≤ μ.prob (fun i => K i = true)
    exact hI.trans (prob_mono μ (fun _ _ hi => decide_eq_true hi))
  have ht' := hp.trans_le ht
  apply pay_event μ he X Y (output X Y) K hp ht hC
  · apply on_block _ X Y he sm (a := a) (I := I)
    · exact fun i hi => hv i ((given_mem μ K ht').mp hi).1
    · exact fun _ hi => of_decide_eq_true ((given_mem μ K ht').mp hi).2
  · intro hf
    apply ih
    · exact fun _ hh => ((given_mem μ K hf).mp hh).1
    · apply card_given_lt μ K hf
      obtain ⟨i,hi,hi'⟩ := support_witness μ (hp.trans_le hI)
      exact ⟨i,hi,by simp [K,hi']⟩

end
end Erdos52.Equation
end SourceBlockInduction

/- Erdos52/Alternation.lean -/
section SourceAlternation
/-! Alternating the two projections of a fixed-difference fiber.
An entire endpoint fiber has a single nondegenerate linear equation. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Path

variable {S : Finset ℚ} {X Y : ℚ → ℚ} {Γ : ℚ → Prop} {c : ℚ} {d B : ℝ} {m : ℕ}

theorem prefixes (hs : S.Nonempty) (hX : Side S X Γ (2*d)) (hY : Side S Y Γ (2*d))
    (he : ∀ v ∈ S, X v - Y v = c) (hc : c ≠ 0) (hd : (2:ℝ)*2^m ≤ d)
    (k : ℕ) (hk : k ≤ m) :
    ∃ (b : ℚ) (a : Vec k) (F : Finset (Vec k)), b ≠ 0 ∧ d^k ≤ F.card ∧
      ∀ u ∈ F, Prefix S X Γ b a u := by
  induction k generalizing X Y c with
  | zero =>
    obtain ⟨v,hv⟩ := hs
    have hp := hX.pos v hv
    refine ⟨X v,0,{0},hp.ne',by simp,?_⟩
    intro u _
    refine ⟨by simp [Trail],?_,v,hv,by simp [tip,dot]⟩
    intro I
    have hj : I = ∅ := by ext i; exact Fin.elim0 i
    simp [hj,hp.ne]
  | succ k ih =>
    obtain ⟨b,a,F,hb,hF,hp⟩ := ih hY hX
      (fun v hv => show Y v - X v = -c by rw [← he v hv, neg_sub]) (neg_ne_zero.mpr hc)
      (by omega)
    obtain ⟨G,hG,hq⟩ := grow (d := d) F (Prefix S X Γ b (push (-c) a)) (by
      intro u hu
      obtain ⟨L,hL,hL'⟩ := choices hY (neg_ne_zero.mpr hc) (by omega : k ≤ m) hd (hp u hu)
      refine ⟨L,hL,fun t ht => ?_⟩
      obtain ⟨h1,h2,z,hz,h3⟩ := hL' t ht
      refine ⟨h1,h2,z,hz,?_⟩
      rw [tip,push_zero,dot_push,← he z hz]
      linarith)
    refine ⟨b,push (-c) a,G,hb,?_,hq⟩
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hF
      ((by positivity : (0:ℝ) ≤ 2*2^m).trans hd)).trans hG

def RecordAt (Γ : ℚ → Prop) (k : ℕ) (B : ℝ) : Prop :=
  ∀ (a : Vec k) (E : Finset (Vec k)),
    (∀ u ∈ E, Trail Γ k u ∧ IsNonDegenerate a u) → (E.card:ℝ) ≤ B

/-- There are at most |S| terminal equations, no matter how many
admissible partial paths arrive at a given vertex. -/
theorem compare (hs : S.Nonempty) (hX : Side S X Γ (2*d)) (hY : Side S Y Γ (2*d))
    (he : ∀ v ∈ S, X v - Y v = c) (hc : c ≠ 0) (hd : (2:ℝ)*2^m ≤ d)
    (hr : RecordAt Γ (m+1) B) :
    d^(m+1) ≤ (S.card:ℝ)*B := by
  obtain ⟨b,a,F,hb,hF,hp⟩ := prefixes hs hX hY he hc hd m le_rfl
  let coeff := fun z i => push (X z) a i / b
  obtain ⟨G,hG,hq⟩ := grow (d := d) F
    (fun w => Trail Γ (m+1) w ∧ ∃ z ∈ S, IsNonDegenerate (coeff z) w) (by
      intro u hu
      obtain ⟨L,hL,hL'⟩ := choices hX hc le_rfl hd (hp u hu)
      refine ⟨L,hL,fun t ht => ?_⟩
      obtain ⟨h1,_,z,hz,h3⟩ := hL' t ht
      exact ⟨h1,z,hz,finish_equation hb (hp u hu).2.1 (by rwa [mul_comm] at h3)⟩)
  let group := fun z => G.filter fun w => IsNonDegenerate (coeff z) w
  have hsub : G ⊆ S.biUnion group := by
    intro u hu
    obtain ⟨z,hz,h⟩ := (hq u hu).2
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hu,h⟩⟩
  have hcap (z : ℚ) (_hz : z ∈ S) : ((group z).card:ℝ) ≤ B :=
    hr (coeff z) (group z) fun u hu =>
      ⟨(hq u (mem_filter.mp hu).1).1,(mem_filter.mp hu).2⟩
  calc
    d^(m+1) ≤ (F.card:ℝ)*d := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hF ((by positivity : (0:ℝ) ≤ 2*2^m).trans hd)
    _ ≤ G.card := hG
    _ ≤ ∑ z ∈ S, ((group z).card:ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := S) hcap

theorem side_of_dense {color : ℚ → ℚ} {D : Finset ℚ}
    (hD : Positive D) (hmem : ∀ v ∈ S, X v ∈ D) (hi : Function.Injective X)
    (hr : ∀ x ∈ D, ∀ y ∈ D, color x = color y → Γ (y/x))
    (h : Dense S (fun v => color (X v)) d) : Side S X Γ d := by
  refine ⟨fun v hv => hD _ (hmem v hv),hi,fun v hv => (h v hv).trans ?_⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨hu,hc⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,hr _ (hmem _ hu) _ (hmem _ hv) hc⟩

theorem fixed_of_record {n : ℕ} {Z : Finset ℚ} {θ L : ℝ}
    (hd : (2:ℝ)*2^m ≤ d) (hl : 4*d ≤ L) (hB : 0 ≤ B)
    (hgap : (n:ℝ)*B < d^(m+1))
    (hr : RecordAt (mulOverlap Z n θ) (m+1) B) :
    FixedAt n Z θ L := by
  intro D hD hp color hratio c hc
  let V := D.filter fun u => ∃ v ∈ D, u-v = c
  let X : ℚ → ℚ := id
  let Y := fun v : ℚ => v-c
  have hx (v : ℚ) (hv : v ∈ V) : X v ∈ D := (mem_filter.mp hv).1
  have hy (v : ℚ) (hv : v ∈ V) : Y v ∈ D := by
    obtain ⟨w,hw,he⟩ := (mem_filter.mp hv).2
    rwa [show Y v = w by unfold Y; linarith]
  have hcnt (U : ℚ → ℚ) (hu : ∀ v ∈ V, U v ∈ D) :
      ((V.image fun v => color (U v)).card:ℝ) ≤ (D.image color).card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (hu v hv)
  have hd0 : 0 ≤ 2*d := mul_nonneg (by norm_num) ((by positivity : (0:ℝ) ≤ 2*2^m).trans hd)
  by_contra! hlarge
  have hscore : 0 < score V (fun v => color (X v)) (fun v => color (Y v)) (2*d) := by
    change ((D.image color).card:ℝ)*L < V.card at hlarge
    unfold score
    linarith [mul_le_mul_of_nonneg_left (add_le_add (hcnt X hx) (hcnt Y hy)) hd0,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (D.image color).card : (0:ℝ) ≤ _)]
  obtain ⟨S,hs,hne,h1,h2⟩ := two_color_core hd0 hscore
  have hX := side_of_dense (X := X) hp (fun v hv => hx v (hs hv)) Function.injective_id hratio h1
  have hY := side_of_dense (X := Y) hp (fun v hv => hy v (hs hv))
    (fun _ _ h => sub_left_inj.mp h) hratio h2
  have hsmall : S.card ≤ n := (card_le_card (hs.trans (filter_subset _ _))).trans hD
  exact (not_le.mpr hgap) ((compare hne hX hY (fun v _ => by simp [X,Y]) hc hd hr).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsmall) hB))

end Erdos52.Path
end SourceAlternation

/- Erdos52/UniformEntropy.lean -/
section SourceUniformEntropy
/-! Entropy of functions of equiprobable finite inputs, in bits. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth

noncomputable def uniformOn (Ω : Type) [Fintype Ω] [Nonempty Ω] : FinDist Ω :=
  FinDist.uniform univ univ_nonempty

variable {Ω Δ : Type} [Fintype Ω] [Nonempty Ω] [Fintype Δ] [Nonempty Δ]
  {α β γ : Type}

noncomputable def H (f : Ω → α) : ℝ := entropy ((uniformOn Ω).map f)
noncomputable def pre (f : Ω → α) (x : α) := univ.filter fun i => f i = x
noncomputable def mult (f : Ω → α) (x : α) : ℝ := (pre f x).card

omit [Nonempty Ω] in
lemma mem_pre (f : Ω → α) (x : α) (i : Ω) : i ∈ pre f x ↔ f i = x := by
  simp [pre]

omit [Nonempty Ω] in
lemma mult_pos (f : Ω → α) (i : Ω) : 0 < mult f (f i) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨i,(mem_pre _ _ _).mpr rfl⟩)

lemma point (f : Ω → α) (a : α) :
    ((uniformOn Ω).map f).w a = mult f a / Fintype.card Ω := by
  change (∑ i ∈ pre f a, (uniformOn Ω).w i) = _
  simp [uniformOn,FinDist.uniform,mult,div_eq_mul_inv]

lemma entropy_equiv (e : Ω ≃ Δ) (f : Ω → α) (g : Δ → α)
    (he : ∀ i, f i = g (e i)) : H f = H g := by
  apply entropy_congr
  intro a
  rw [point,point,Fintype.card_congr e]
  congr 1
  unfold mult
  congr 1
  refine card_bij (fun i _ => e i) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro i hi
    exact (mem_pre _ _ _).mpr ((he i).symm.trans ((mem_pre _ _ _).mp hi))
  · intro j hj
    refine ⟨e.symm j, ?_,e.apply_symm_apply j⟩
    rw [mem_pre,he,e.apply_symm_apply]
    exact (mem_pre _ _ _).mp hj

lemma post (f : Ω → α) (g : α → β) :
    H (fun i => g (f i)) ≤ H f := by
  have hh := entropy_map_le ((uniformOn Ω).map f) g
  rw [entropy_map_comp] at hh
  exact hh

lemma H_bound (f : Ω → α) : H f ≤ Real.logb 2 (Fintype.card Ω) := by
  apply (entropy_map_le _ _).trans
  simp [uniformOn,entropy_uniform]

lemma H_pos (f : Ω → α) : 0 ≤ H f := entropy_nonneg _

lemma H_unit (f : Unit → α) : H f = 0 := by
  apply le_antisymm _ (H_pos f)
  simpa using H_bound f

lemma pair_indep (f : Ω → α) (g : Δ → β) :
    H (fun p : Ω × Δ => (f p.1, g p.2)) = H f + H g := by
  unfold H
  rw [← entropy_prod]
  apply entropy_congr
  rintro ⟨x,y⟩
  change _ = ((uniformOn Ω).map f).w x * ((uniformOn Δ).map g).w y
  rw [point,point,point,Fintype.card_prod]
  have hh : pre (fun p : Ω × Δ => (f p.1,g p.2)) (x,y) = pre f x ×ˢ pre g y := by
    ext p
    simp only [mem_pre,mem_product,Prod.mk.injEq]
  simp only [mult,hh,card_product,Nat.cast_mul]
  ring

lemma condition_map (f : Ω → α) (g : Ω → β) (h : β → γ) :
    H (fun i => (f i,g i)) - H g ≤
      H (fun i => (f i,h (g i))) - H (fun i => h (g i)) := by
  have hc := condEntropy_le_of_map_snd
    ((uniformOn Ω).map fun i => (f i,g i)) h
  simp only [condEntropy, entropy_map_comp,Function.comp_def] at hc
  exact hc

lemma uncurry_swap (f : Ω → α) (g : Δ → β) :
    H (fun p : Ω × Δ => (g p.2,f p.1)) = H g + H f := by
  rw [← pair_indep]
  exact entropy_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

/-- Self-information summed over witnesses. This avoids conditioning on
zero-weight outcomes anywhere in the subsequent counting argument. -/
lemma entropy_count (f : Ω → α) :
    (Fintype.card Ω:ℝ) * H f =
      ∑ i, (Real.logb 2 (Fintype.card Ω) - Real.logb 2 (mult f (f i))) := by
  let μ := (uniformOn Ω).map f
  let info := fun a => -Real.logb 2 (μ.w a)
  have hi : H f = μ.expect info := by
    unfold H entropy FinDist.expect
    apply sum_congr rfl
    intro a ha
    change a ∈ (univ : Finset Ω).image f at ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    have hp : 0 < μ.w (f i) := by
      unfold μ
      rw [point]
      exact div_pos (mult_pos _ _) (Nat.cast_pos.mpr Fintype.card_pos)
    change negMulLog2 (μ.w (f i)) = _
    rw [negMulLog2_of_pos hp]
    unfold info
    ring
  rw [hi]
  unfold μ
  rw [FinDist.expect_map]
  unfold FinDist.expect
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have hN : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (uniformOn Ω).w i = (Fintype.card Ω:ℝ)⁻¹ := by
    simp [uniformOn, FinDist.uniform]
  dsimp only [info,μ]
  rw [hw,point,Real.logb_div (mult_pos _ _).ne' hN.ne',← mul_assoc,
    mul_inv_cancel₀ hN.ne',one_mul]
  ring

end Erdos52.Smooth
end SourceUniformEntropy

/- Erdos52/Surprise.lean -/
section SourceSurprise
/-! A finite likelihood-ratio estimate. Everything is expressed in
preimage counts on the original equiprobable sample spaces. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth

variable {Ω P B S Y : Type} [Fintype Ω] [Fintype P]

structure Channel (Ω P B S Y : Type) where
  seed : Ω → B
  symbol : P → S
  out : Ω × P → Y
  decode : Y → S
  visible : ∀ z, decode (out z) = symbol z.2
  fixed : ∀ p i j, out (i,p) = out (j,p) ↔ seed i = seed j

namespace Channel
variable (C : Channel Ω P B S Y)

def joint (z : Ω × P) := (C.seed z.1, C.symbol z.2)

noncomputable def ratio (z : Ω × P) :=
  mult C.joint (C.joint z) / mult C.out (C.out z)

theorem ratio_pos (z : Ω × P) : 0 < C.ratio z := div_pos (mult_pos _ _) (mult_pos _ _)

theorem joint_mult (i : Ω) (p : P) :
    mult C.joint (C.joint (i,p)) = mult C.seed (C.seed i) * mult C.symbol (C.symbol p) := by
  have eq : pre C.joint (C.joint (i,p)) = pre C.seed (C.seed i) ×ˢ pre C.symbol (C.symbol p) := by
    ext
    simp only [mem_pre,mem_product,joint,Prod.mk.injEq]
  simp only [mult,eq,card_product,Nat.cast_mul]

theorem out_mass (V : Finset Y) (s : S) (h : ∀ y ∈ V, C.decode y = s) :
    ∑ y ∈ V, mult C.out y ≤ Fintype.card Ω * mult C.symbol s := by
  let D := univ.filter fun z : Ω × P => C.out z ∈ V
  have hh : (D.card : ℝ) = ∑ y ∈ V, mult C.out y := by
    have he := card_eq_sum_card_fiberwise (show Set.MapsTo C.out (↑D) (↑V)
      from fun _ hz => (mem_filter.mp hz).2)
    rw [he,Nat.cast_sum]
    apply sum_congr rfl
    intro y hy
    have hd : D.filter (fun z => C.out z = y) = pre C.out y := by
      ext z
      simp only [D,mem_filter,mem_univ,true_and,mem_pre]
      exact ⟨And.right,fun he => ⟨he.symm ▸ hy,he⟩⟩
    rw [hd]; rfl
  rw [← hh]
  have sub : D ⊆ (univ : Finset Ω) ×ˢ pre C.symbol s := by
    intro z hz
    exact mem_product.mpr ⟨mem_univ _, (mem_pre _ _ _).mpr
      ((C.visible z).symm.trans (h _ (mem_filter.mp hz).2))⟩
  unfold mult
  exact_mod_cast (card_le_card sub).trans (le_of_eq (by rw [card_product,card_univ]))

lemma cancel_fibers (f : Ω → Y) (g : Y → ℝ) :
    ∑ i, g (f i) / mult f (f i) = ∑ y ∈ univ.image f, g y := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := univ.image f)
    (fun i hi => mem_image_of_mem f hi)]
  apply sum_congr rfl
  intro y hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have hp := mult_pos f j
  calc
    _ = ∑ _i ∈ pre f (f j), g (f j) / mult f (f j) := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      change mult f (f j) * (g (f j) / mult f (f j)) = _
      exact mul_div_cancel₀ _ hp.ne'

theorem reciprocal_sum (p : P) :
    ∑ i : Ω, (C.ratio (i,p))⁻¹ ≤ (Fintype.card Ω:ℝ) := by
  let f := fun i => C.out (i,p)
  have he (i : Ω) : mult f (f i) = mult C.seed (C.seed i) := by
    have hp : pre f (f i) = pre C.seed (C.seed i) := by
      ext j
      simp only [mem_pre,f,C.fixed]
    simp only [mult,hp]
  calc
    _ = (∑ i, mult C.out (f i) / mult f (f i)) / mult C.symbol (C.symbol p) := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      rw [ratio, inv_div,C.joint_mult,he]
      unfold f
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = (∑ y ∈ univ.image f, mult C.out y) / mult C.symbol (C.symbol p) := by
      rw [cancel_fibers f (mult C.out)]
    _ ≤ _ := by
      apply (div_le_iff₀ (mult_pos C.symbol p)).mpr
      apply C.out_mass
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact C.visible _

variable [Nonempty Ω] [Nonempty P]

theorem log_sum :
    ∑ z, Real.logb 2 (C.ratio z) = (Fintype.card (Ω × P):ℝ) *
      (H C.out - (H C.seed + H C.symbol)) := by
  have hj : H C.joint = H C.seed + H C.symbol := pair_indep C.seed C.symbol
  rw [← hj, mul_sub, entropy_count, entropy_count, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rw [ratio,Real.logb_div (mult_pos _ _).ne' (mult_pos _ _).ne']
  ring

lemma log_lower {t : ℝ} (ht : 0 < t) : -(2*t⁻¹) ≤ Real.logb 2 t := by
  rw [Real.logb,le_div_iff₀ log2_pos]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  nlinarith [log_two_gt_half, inv_pos.mpr ht]

/-- The average information gain controls the exceptional fraction,
with two bits of slack for the entire negative tail. -/
theorem tail {Q d : ℝ} (hQ : 0 < Q)
    (hg : H C.out < H C.seed + H C.symbol + d) :
    ((univ.filter (fun z => Q < C.ratio z)).card:ℝ) * Real.logb 2 Q ≤
      (Fintype.card (Ω × P):ℝ) * (d+2) := by
  have hrec : ∑ z, (C.ratio z)⁻¹ ≤ (Fintype.card (Ω × P):ℝ) := by
    rw [Fintype.sum_prod_type, sum_comm]
    have ht := sum_le_sum (s := univ) (fun p _ => C.reciprocal_sum p)
    simpa [Fintype.card_prod,mul_comm] using ht
  have htail : ∑ z, (if Q < C.ratio z then Real.logb 2 Q else 0) ≤
      ∑ z, (Real.logb 2 (C.ratio z) + 2*(C.ratio z)⁻¹) := by
    apply sum_le_sum
    intro z _
    split
    · next h =>
        apply (Real.logb_le_logb_of_le (b := 2) (by norm_num) hQ h.le).trans
        exact le_add_of_nonneg_right (by have := C.ratio_pos z; positivity)
    · linarith [log_lower (C.ratio_pos z)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,C.log_sum] at htail
  have hle := mul_le_mul_of_nonneg_left
    (show H C.out - (H C.seed + H C.symbol) ≤ d by linarith)
    (Nat.cast_nonneg (Fintype.card (Ω × P)) : (0 : ℝ) ≤ _)
  linarith

end Channel
end Erdos52.Smooth
end SourceSurprise

/- Erdos52/Tags.lean -/
section SourceTags
/-!
# Encoding all multiplicity levels of the noise at once
A witness receives its index within the fiber of the old observation.
For a fixed pair this tagged output is injective. At a fixed sum/product
the union bound uses the likelihood threshold with no rounding loss.
-/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth.Channel

variable {Ω P B S Y : Type} [Fintype Ω] [Fintype P] (C : Channel Ω P B S Y)

noncomputable def number (f : Ω → B) (b : B) (i : Ω) : ℕ :=
  if h : i ∈ pre f b then ((pre f b).equivFin ⟨i,h⟩).val else 0

lemma num_lt (f : Ω → B) (i : Ω) : number f (f i) i < (pre f (f i)).card := by
  have h := (mem_pre f (f i) i).mpr rfl
  rw [number,dite_eq_left h]
  exact Fin.isLt _

lemma num_unique (f : Ω → B) (i j : Ω) (e : f i = f j)
    (h : number f (f i) i = number f (f j) j) : i = j := by
  have hi := (mem_pre f (f i) i).mpr rfl
  have hj := (mem_pre f (f i) j).mpr e.symm
  rw [← e,number,dite_eq_left hi,number,dite_eq_left hj] at h
  exact congrArg Subtype.val ((pre f (f i)).equivFin.injective (Fin.ext h))

noncomputable def tag (p : P) (i : Ω) := (C.out (i,p), number C.seed (C.seed i) i)

omit [Fintype P] in
lemma tag_inj (p : P) : Function.Injective (C.tag p) := by
  intro i j he
  have hh := Prod.mk.inj he
  exact num_unique C.seed i j ((C.fixed p i j).mp hh.1) hh.2

noncomputable def selected (Q : ℝ) (p : P) :=
  univ.filter fun i => C.ratio (i,p) ≤ Q

noncomputable def sheet (Q : ℝ) (p : P) := (C.selected Q p).image (C.tag p)

lemma sheet_card (Q : ℝ) (p : P) : (C.sheet Q p).card = (C.selected Q p).card :=
  card_image_of_injective _ (C.tag_inj p)

lemma tag_bound {Q : ℝ} {p : P} {z : Y × ℕ} (hz : z ∈ C.sheet Q p) :
    C.decode z.1 = C.symbol p ∧
      (z.2+1:ℝ)*mult C.symbol (C.symbol p) ≤ Q*mult C.out z.1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have h := (mem_filter.mp hi).2
  rw [ratio,div_le_iff₀ (mult_pos C.out _), C.joint_mult] at h
  refine ⟨C.visible _, le_trans ?_ h⟩
  apply mul_le_mul_of_nonneg_right _ (mult_pos _ _).le
  dsimp only [tag,mult]
  exact_mod_cast num_lt C.seed i

lemma row_count (V : Finset (Y × ℕ)) (y : Y) {s : S} (Q : ℝ) (hQ : 0 ≤ Q)
    (hr : ∀ z ∈ V, (z.2+1:ℝ) * mult C.symbol s ≤ Q * mult C.out z.1) :
    ((V.filter (fun z => z.1=y)).card:ℝ)*mult C.symbol s ≤ Q * mult C.out y := by
  let D := V.filter fun z => z.1=y
  by_cases he : D.Nonempty
  · obtain ⟨u,hu,hmax⟩ := D.exists_max_image Prod.snd he
    have hc : D.card ≤ u.2+1 := by
      rw [← card_range (u.2+1)]
      apply card_le_card_of_injOn Prod.snd
      · intro z hz
        exact mem_range.mpr (Nat.lt_succ_of_le (hmax z hz))
      · intro z hz w hw eq
        exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) eq
    have hu' := hr u (mem_filter.mp hu).1
    rw [(mem_filter.mp hu).2] at hu'
    exact (mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ u.2+1 by exact_mod_cast hc)
      (by unfold mult; positivity : 0 ≤ mult C.symbol s)).trans hu'
  · change (D.card:ℝ)*_ ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg hQ (Nat.cast_nonneg _)

lemma sheet_union (T : Finset P) (p : P) (Q : ℝ) (hQ : 0 ≤ Q)
    (ht : ∀ t ∈ T, C.symbol t = C.symbol p) :
    ((T.biUnion (C.sheet Q)).card:ℝ) ≤ (Fintype.card Ω:ℝ) * Q := by
  let V := T.biUnion (C.sheet Q)
  let U := V.image Prod.fst
  have hpoint (z : Y × ℕ) (hz : z ∈ V) :
      C.decode z.1 = C.symbol p ∧ (z.2+1:ℝ) * mult C.symbol (C.symbol p) ≤ Q * mult C.out z.1 := by
    obtain ⟨t,ht',hz'⟩ := mem_biUnion.mp hz
    have he := C.tag_bound hz'
    rw [ht t ht'] at he
    exact he
  have hmass : ∑ y ∈ U, mult C.out y ≤ Fintype.card Ω * mult C.symbol (C.symbol p) := by
    apply C.out_mass
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (hpoint z hz).1
  have hcard : V.card = ∑ y ∈ U, (V.filter (fun z => z.1=y)).card :=
    card_eq_sum_card_fiberwise (show Set.MapsTo (fun z : Y × ℕ => z.1) (↑V : Set (Y × ℕ)) (↑U : Set Y)
      from fun _ hz => mem_image_of_mem _ hz)
  apply le_of_mul_le_mul_right _ (mult_pos C.symbol p)
  change (V.card:ℝ)*_ ≤ _
  rw [hcard,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ y ∈ U, Q*mult C.out y :=
      sum_le_sum fun y _ => C.row_count V y Q hQ (fun z hz => (hpoint z hz).2)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hmass hQ).trans (le_of_eq (by ring))

/-- Pull an intersection of sheets back to actual, distinct noise witnesses. -/
lemma matching [Nonempty Ω] (Q : ℝ) (p q : P) :
    ∃ (D : Finset Ω) (g : Ω → Ω),
      (C.sheet Q p ∩ C.sheet Q q).card ≤ D.card ∧ Set.InjOn g (↑D) ∧
      ∀ i ∈ D, C.out (i,p) = C.out (g i,q) := by
  let V := C.sheet Q p ∩ C.sheet Q q
  let D := univ.filter fun i => C.tag p i ∈ V
  have hs : V ⊆ D.image (C.tag p) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hu).1
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩
  have hg : ∀ i ∈ D, ∃ j, C.tag q j = C.tag p i := by
    intro i hi
    obtain ⟨j,_,he⟩ := mem_image.mp (mem_inter.mp (mem_filter.mp hi).2).2
    exact ⟨j,he⟩
  choose! g h using hg
  refine ⟨D,g,(card_le_card hs).trans card_image_le,?_,?_⟩
  · intro i hi j hj eq
    exact C.tag_inj p ((h i hi).symm.trans ((congrArg _ eq).trans (h j hj)))
  · intro i hi
    exact (Prod.mk.inj (h i hi)).1.symm

end Erdos52.Smooth.Channel
end SourceTags

/- Erdos52/Cluster.lean -/
section SourceCluster
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth

/-- Maximize covered area less a cost for each center. An unrepresented
sheet would increase this objective. This avoids a random covering step. -/
lemma cover_sheets {P Y : Type} [DecidableEq Y] (S : Finset P) (v : P → Finset Y) {N Q : ℝ}
    (hN : 0 < N) (_hQ : 0 < Q)
    (hbig : ∀ p ∈ S, N ≤ 2 * ((v p).card:ℝ))
    (hsize : ((S.biUnion v).card:ℝ) ≤ N*Q) :
    ∃ C : Finset P, C ⊆ S ∧ (C.card:ℝ) ≤ 4*Q ∧
      ∀ p ∈ S, ∃ q ∈ C, N ≤ 16*Q*((v p ∩ v q).card:ℝ) := by
  let gain := fun T : Finset P => 4*((T.biUnion v).card:ℝ) - N*T.card
  obtain ⟨C,hC,hmax⟩ := S.powerset.exists_max_image gain ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have hsub := mem_powerset.mp hC
  let U := C.biUnion v
  have hc : (C.card:ℝ) ≤ 4*Q := by
    have h0 := hmax ∅ (mem_powerset.mpr (empty_subset _))
    have hs : (U.card:ℝ) ≤ N*Q :=
      (Nat.cast_le.mpr (card_le_card (biUnion_subset_biUnion_of_subset_left v hsub))).trans hsize
    have hn : 0 ≤ 4*(U.card:ℝ)-N*C.card := by simpa [gain,U] using h0
    apply le_of_mul_le_mul_left _ hN
    linarith
  refine ⟨C,hsub,hc,?_⟩
  intro p hp
  have hbound : N ≤ 4*((v p ∩ U).card:ℝ) := by
    have ht := hmax (insert p C) (mem_powerset.mpr (insert_subset hp hsub))
    unfold gain at ht
    rw [biUnion_insert] at ht
    have hcard : ((v p ∪ U).card:ℝ) + (v p ∩ U).card = (v p).card + (U.card:ℝ) := by
      exact_mod_cast card_union_add_card_inter (v p) U
    have hle : ((insert p C).card:ℝ) ≤ (C.card:ℝ) + 1 := by
      exact_mod_cast card_insert_le p C
    change 4*((v p ∪ U).card:ℝ) - N*(insert p C).card ≤ 4*U.card - N*C.card at ht
    linarith [hbig p hp,mul_le_mul_of_nonneg_left hle hN.le]
  have hsum : ((v p ∩ U).card:ℝ) ≤ ∑ q ∈ C, ((v p ∩ v q).card:ℝ) := by
    have he : v p ∩ U ⊆ C.biUnion (fun q => v p ∩ v q) := by
      intro u hu
      obtain ⟨h1,h2⟩ := mem_inter.mp hu
      obtain ⟨q,hq,hv⟩ := mem_biUnion.mp h2
      exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨h1,hv⟩⟩
    exact_mod_cast (card_le_card he).trans card_biUnion_le
  have hne : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hsum
    linarith
  obtain ⟨q,hq,hqmax⟩ := C.exists_max_image (fun r => ((v p ∩ v r).card:ℝ)) hne
  refine ⟨q,hq,?_⟩
  have hmax' : ((v p ∩ U).card:ℝ) ≤ (C.card:ℝ) * (v p ∩ v q).card := by
    simpa only [sum_const,nsmul_eq_mul] using
      hsum.trans (sum_le_sum (s := C) (fun r hr => hqmax r hr))
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (v p ∩ v q).card : (0:ℝ) ≤ _)]

namespace Channel
variable {Ω P B S Y : Type} [Fintype Ω] [Fintype P] [Nonempty Ω] [Nonempty P]
  (C : Channel Ω P B S Y)

noncomputable def nice (Q : ℝ) : Finset P :=
  univ.filter fun p => (Fintype.card Ω:ℝ) ≤ 2*((C.sheet Q p).card:ℝ)

lemma few_rejected {Q d κ : ℝ} (hQ : 1 < Q)
    (hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q)
    (hg : H C.out < H C.seed + H C.symbol + d) :
    ((univ \ C.nice Q).card:ℝ) ≤ κ * Fintype.card P := by
  let E := univ.filter fun z : Ω × P => Q < C.ratio z
  let E' := fun p : P => univ.filter fun i => Q < C.ratio (i,p)
  have hc : ∑ p, ((E' p).card:ℝ) = (E.card:ℝ) := by
    calc
      _ = ∑ p, ∑ i, if Q < C.ratio (i,p) then (1:ℝ) else 0 := by
        exact sum_congr rfl fun p _ => by simp [E']
      _ = ∑ z : Ω × P, if Q < C.ratio z then (1:ℝ) else 0 := by
        rw [Fintype.sum_prod_type,sum_comm]
      _ = _ := by simp [E]
  have he : ((univ \ C.nice Q).card:ℝ)*Fintype.card Ω ≤ 2*E.card := by
    rw [← hc, mul_sum,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ C.nice Q)) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro p hp
    have hlt := (mem_sdiff.mp hp).2
    simp only [nice,mem_filter,mem_univ,true_and,not_le,sheet_card] at hlt
    have hall : ((C.selected Q p).card:ℝ) + (E' p).card = (Fintype.card Ω:ℝ) := by
      have hcc := card_filter_add_card_filter_not (s := (univ : Finset Ω))
        (fun i => C.ratio (i,p) ≤ Q)
      simp only [not_le,card_univ] at hcc
      exact_mod_cast hcc
    linarith
  have ht := C.tail (zero_lt_one.trans hQ) hg
  change (E.card:ℝ) * Real.logb 2 Q ≤ _ at ht
  rw [Fintype.card_prod,Nat.cast_mul] at ht
  have hlog := Real.logb_pos (show (1:ℝ)<2 by norm_num) hQ
  have hΩ : 0 < (Fintype.card Ω:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_right _ (mul_pos hΩ hlog)
  have hn := mul_le_mul_of_nonneg_right he hlog.le
  have hc' := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ (Fintype.card Ω:ℝ)*Fintype.card P by positivity)
  linarith

omit [Nonempty P] in
lemma centers (Q : ℝ) (hQ : 0 < Q) (s : S) :
    ∃ D : Finset P, (D.card:ℝ) ≤ 4*Q ∧
      ∀ p ∈ C.nice Q, C.symbol p = s →
        ∃ q ∈ D, (Fintype.card Ω:ℝ) ≤ 16*Q*((C.sheet Q p ∩ C.sheet Q q).card:ℝ) := by
  let T := (C.nice Q).filter fun p => C.symbol p = s
  have hu : ((T.biUnion (C.sheet Q)).card:ℝ) ≤ (Fintype.card Ω:ℝ)*Q := by
    by_cases h : T.Nonempty
    · obtain ⟨p,hp⟩ := h
      exact C.sheet_union T p Q hQ.le fun q hq =>
        (mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm
    simp [not_nonempty_iff_eq_empty.mp h]
    positivity
  have hb : ∀ p ∈ T, (Fintype.card Ω:ℝ) ≤ 2*((C.sheet Q p).card:ℝ) :=
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨D,_,hc,hd⟩ := cover_sheets T (C.sheet Q)
    (Nat.cast_pos.mpr Fintype.card_pos) hQ hb hu
  exact ⟨D,hc,fun p hp he => hd p (mem_filter.mpr ⟨hp,he⟩)⟩

end Channel
end Erdos52.Smooth
end SourceCluster

/- Erdos52/Codebook.lean -/
section SourceCodebook
/-! Pass from overlap with a center to a single finite code alphabet.
The same small alphabet is reused independently for every symbol. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth.Channel
open Walk

variable {Ω P B S Y : Type} [Fintype Ω] [Fintype P] [Nonempty Ω] [Nonempty P]
  (C : Channel Ω P B S Y)

def close (Q : ℝ) (p q : P) :=
  (Fintype.card Ω:ℝ) ≤ 16*Q*((C.sheet Q p ∩ C.sheet Q q).card:ℝ)

omit [Nonempty P] in
lemma codes {Q : ℝ} (hQ : 0 < Q) :
    ∃ code : P → ℕ,
      (∀ p ∈ C.nice Q, ((code p:ℝ)+1) ≤ 4*Q) ∧
      ∀ p ∈ C.nice Q, ∀ p' ∈ C.nice Q,
        C.symbol p = C.symbol p' → code p = code p' →
          ∃ q, C.close Q p q ∧ C.close Q p' q := by
  choose D hd hc using C.centers Q hQ
  have choose_center : ∀ p ∈ C.nice Q, ∃ q : D (C.symbol p), C.close Q p q.val := by
    intro p hp
    obtain ⟨q,hq,he⟩ := hc (C.symbol p) p hp rfl
    exact ⟨⟨q,hq⟩,he⟩
  choose center hcent using choose_center
  let number := fun p (h : p ∈ C.nice Q) =>
    ((D (C.symbol p)).equivFin (center p h)).val
  let code (p : P) : ℕ := if h : p ∈ C.nice Q then number p h else 0
  refine ⟨code,?_,?_⟩
  · intro p hp
    have he : number p hp + 1 ≤ (D (C.symbol p)).card :=
      Nat.succ_le_of_lt (Fin.isLt _)
    rw [show code p = number p hp by simp [code,hp]]
    exact (show ((number p hp:ℝ)+1) ≤ ((D (C.symbol p)).card:ℝ) by exact_mod_cast he).trans
      (hd (C.symbol p))
  · intro p hp p' hp' hs hn
    simp only [code,dite_eq_left hp,dite_eq_left hp',number] at hn
    have same : ∀ (s t : S) (u : D s) (v : D t), s = t →
        ((D s).equivFin u).val = ((D t).equivFin v).val → u.val = v.val := by
      rintro s t u v rfl he
      exact congrArg Subtype.val ((D s).equivFin.injective (Fin.ext he))
    have eq := same _ _ (center p hp) (center p' hp') hs hn
    exact ⟨_,hcent p hp,eq.symm ▸ hcent p' hp'⟩

lemma make_cover {A : Finset ℚ} {op : Op} {rel : RelQ}
    (emb : P → ℚ × ℚ) (hinj : Function.Injective emb)
    (hdom : ∀ z ∈ A ×ˢ A, ∃ p, emb p = z)
    (hsym : ∀ p p', op (emb p).1 (emb p).2 = op (emb p').1 (emb p').2 →
      C.symbol p = C.symbol p')
    {Q d κ : ℝ} (hQ : 1 < Q)
    (hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q)
    (hg : H C.out < H C.seed + H C.symbol + d)
    (hrel : ∀ p p' q, C.close Q p q → C.close Q p' q → rel (emb p).1 (emb p').1) :
    ∃ a : Cover op rel, a.Budget A (κ * Fintype.card P) (4*Q) := by
  obtain ⟨code,hlen,hcoh⟩ := C.codes (zero_lt_one.trans hQ)
  let color := fun z => code (Function.invFun emb z)
  let kept := (C.nice Q).image emb
  have cv (p : P) : color (emb p) = code p :=
    congrArg code (Function.leftInverse_invFun hinj p)
  have hgood : ∀ a ∈ kept, ∀ b ∈ kept, op a.1 a.2 = op b.1 b.2 →
      color a = color b → rel a.1 b.1 := by
    intro a ha b hb hs he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨p',hp',rfl⟩ := mem_image.mp hb
    rw [cv,cv] at he
    obtain ⟨q,hq,hq'⟩ := hcoh p hp p' hp' (hsym _ _ hs) he
    exact hrel _ _ q hq hq'
  refine ⟨⟨kept,color,hgood⟩,?_,?_⟩
  · apply le_trans _ (C.few_rejected hQ hsmall hg)
    apply Nat.cast_le.mpr
    apply le_trans _ (card_image_le (s := univ \ C.nice Q) (f := emb))
    apply card_le_card
    intro z hz
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    obtain ⟨p,rfl⟩ := hdom _ h1
    exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨mem_univ _,fun h => h2 (mem_image_of_mem _ h)⟩,rfl⟩
  · change ((kept.image color).card:ℝ) ≤ 4*Q
    apply (Nat.cast_le.mpr (show (kept.image color).card ≤ (range ⌊4*Q⌋₊).card from ?_)).trans
    · rw [card_range]
      exact Nat.floor_le (by linarith)
    apply card_le_card
    intro j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    rw [cv,mem_range,← Nat.succ_le_iff]
    apply Nat.le_floor
    exact_mod_cast hlen p hp

end Erdos52.Smooth.Channel
end SourceCodebook

/- Erdos52/EntropyDrop.lean -/
section SourceEntropyDrop
/-!
# Entropy drop without choosing a conditional probability space

The noise carries an arbitrary finite observation. A bad lower bound for
the increment with every noise doubles when two independent tests are
combined. The doubling argument ends by nonnegativity of entropy.
-/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth

structure Law where
  op : ℚ → ℚ → ℚ
  ok : ℚ → Prop
  e : ℚ
  ok_e : ok e
  unit : ∀ u, op e u = u
  closed : ∀ u v, ok u → ok v → ok (op u v)
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  medial : ∀ a b c d, op (op a b) (op c d) = op (op a c) (op b d)
  cancel : ∀ u, ok u → ∀ x y, op x u = op y u → x = y

structure Noise (L : Law) where
  Ω : Type
  Y : Type
  [fin : Fintype Ω]
  [ne : Nonempty Ω]
  val : Ω → ℚ
  obs : Ω → Y
  ok : ∀ i, L.ok (val i)
attribute [instance] Noise.fin Noise.ne

structure Trial (L : Law) where
  X : Type
  Y : Type
  [fin : Fintype X]
  [ne : Nonempty X]
  v : X → ℚ
  ok : ∀ x, L.ok (v x)
  report : X × X → Y
  decode : Y → ℚ
  valid : ∀ p, decode (report p) = L.op (v p.1) (v p.2)
attribute [instance] Trial.fin Trial.ne

variable {L : Law}

def trivialNoise (L : Law) : Noise L where
  Ω := Unit
  Y := Unit
  val _ := L.e
  obs _ := ()
  ok _ := L.ok_e

namespace Trial

variable (A : Trial L)

def double : Trial L where
  X := A.X × A.X
  Y := A.Y × A.Y
  v p := L.op (A.v p.1) (A.v p.2)
  ok p := L.closed _ _ (A.ok _) (A.ok _)
  report p := (A.report (p.1.1,p.2.1),A.report (p.1.2,p.2.2))
  decode s := L.op (A.decode s.1) (A.decode s.2)
  valid p := by rw [A.valid,A.valid,L.medial]

def next (W : Noise L) : Noise L where
  Ω := W.Ω × (A.X × A.X)
  Y := W.Y × A.Y
  val p := L.op (W.val p.1) (A.v p.2.1)
  obs p := (W.obs p.1,A.report p.2)
  ok _ := L.closed _ _ (W.ok _) (A.ok _)

def expands (B : ℕ) (d : ℝ) : Prop :=
  ∀ W : Noise L, Fintype.card W.Ω * (Fintype.card A.X)^2 ≤ B →
    H (fun i => (W.val i,W.obs i)) + H A.report + d ≤
      H (fun p => ((A.next W).val p,(A.next W).obs p))

theorem report_double : H A.double.report = H A.report + H A.report := by
  rw [← pair_indep]
  exact entropy_equiv (Equiv.prodProdProdComm A.X A.X A.X A.X) _ _ (fun _ => rfl)

def shuffle (W : Noise L) :
    (A.double.next W).Ω ≃ (A.next (A.next W)).Ω where
  toFun p := ((p.1, (p.2.1.1,p.2.2.1)), (p.2.1.2,p.2.2.2))
  invFun p := (p.1.1, ((p.1.2.1,p.2.1), (p.1.2.2,p.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

lemma double_noise (W : Noise L) :
    H (fun p => ((A.next (A.next W)).val p,(A.next (A.next W)).obs p)) ≤
    H (fun p => ((A.double.next W).val p,(A.double.next W).obs p)) := by
  let g : ℚ × (W.Y × A.Y × A.Y) → ℚ × ((W.Y × A.Y) × A.Y) :=
    fun p => (p.1,((p.2.1,p.2.2.1),p.2.2.2))
  let f := fun p => ((A.double.next W).val p,(A.double.next W).obs p)
  apply le_trans _ (post f g)
  apply le_of_eq
  symm
  refine entropy_equiv (A.shuffle W) _ _ ?_
  intro i
  dsimp only [f,g,shuffle,next,double]
  rw [L.assoc]
  rfl

theorem expands_double {B : ℕ} {d : ℝ} (h : A.expands B d) :
    A.double.expands B (2*d) := by
  intro W hsize
  change Fintype.card W.Ω * Fintype.card (A.X × A.X)^2 ≤ B at hsize
  rw [Fintype.card_prod, mul_pow,← mul_assoc] at hsize
  have h₂ : Fintype.card (A.next W).Ω * (Fintype.card A.X)^2 ≤ B := by
    change Fintype.card (W.Ω × (A.X × A.X)) * (Fintype.card A.X)^2 ≤ B
    rw [Fintype.card_prod,Fintype.card_prod,← pow_two]
    exact hsize
  have h₁ : Fintype.card W.Ω * (Fintype.card A.X)^2 ≤ B :=
    (Nat.le_mul_of_pos_right _ (pow_pos Fintype.card_pos 2)).trans hsize
  have hfirst := h W h₁
  have hsecond := h (A.next W) h₂
  rw [A.report_double]
  apply le_trans _ (A.double_noise W)
  linarith

theorem increment_bound {B : ℕ} {d : ℝ} (h : A.expands B d)
    (hB : (Fintype.card A.X)^2 ≤ B) :
    H A.double.v + d ≤ 2*H A.v := by
  let first := fun p : A.X × A.X => A.v p.1
  have hlow : H A.report + d ≤ H (fun p => (first p,A.report p)) := by
    have hh := h (trivialNoise L) (by
      change Fintype.card Unit * Fintype.card A.X ^ 2 ≤ B
      rw [Fintype.card_unique,one_mul]
      exact hB)
    have hz : H (fun i => ((trivialNoise L).val i,(trivialNoise L).obs i)) = 0 :=
      H_unit (fun _ => (L.e, ()))
    rw [hz,zero_add] at hh
    apply hh.trans
    let g : ℚ × A.Y → ℚ × (Unit × A.Y) := fun p => (p.1,(),p.2)
    have hp := post (fun p => (first p,A.report p)) g
    refine le_trans (le_of_eq ?_) hp
    let e : (A.next (trivialNoise L)).Ω ≃ (A.X × A.X) :=
      { toFun := Prod.snd, invFun := fun u => ((),u),
        left_inv := by rintro ⟨⟨⟩,x⟩; rfl, right_inv := fun _ => rfl }
    refine entropy_equiv e _ _ ?_
    intro p
    dsimp only [trivialNoise,next,first,g]
    rw [L.unit]
    rfl
  have hc := condition_map first A.report A.decode
  simp_rw [A.valid] at hc
  have hh := post (fun p : A.X × A.X => (A.v p.1,A.v p.2))
    (fun p => (p.1,L.op p.1 p.2))
  rw [pair_indep] at hh
  change H (fun i => (first i, A.double.v i)) ≤ H A.v + H A.v at hh
  change H (fun i => (first i,A.report i)) - H A.report ≤
    H (fun i => (first i,A.double.v i)) - H A.double.v at hc
  linarith

/-- An expansion by d at every admissible noise costs d/2 in normalized
entropy at each doubling depth. -/
theorem iterate (s : ℕ) {B : ℕ} {d : ℝ} (h : A.expands B d)
    (hB : (Fintype.card A.X)^(2^s) ≤ B) :
    (s:ℝ) * d ≤ 2 * H A.v := by
  induction s generalizing A d with
  | zero => simpa using (H_pos A.v)
  | succ s ih =>
    have hB' : Fintype.card A.double.X ^ (2^s) ≤ B := by
      change Fintype.card (A.X × A.X) ^ (2^s) ≤ B
      rw [Fintype.card_prod,← pow_two,← pow_mul,← pow_succ']
      exact hB
    have hsize : (Fintype.card A.X)^2 ≤ B :=
      (Nat.pow_le_pow_right Fintype.card_pos (show 2 ≤ 2^(s+1) by rw [pow_succ]; have := Nat.two_pow_pos s; omega)).trans hB
    have hi := ih A.double (A.expands_double h) hB'
    have ha := A.increment_bound h hsize
    push_cast
    linarith

theorem noise_exists (s : ℕ) {d : ℝ} (h : 2 * H A.v < (s:ℝ)*d) :
    ∃ W : Noise L, Fintype.card W.Ω ≤ Fintype.card A.X ^ (2^s) ∧
    H (fun p => ((A.next W).val p,(A.next W).obs p)) <
          H (fun i => (W.val i,W.obs i)) + H A.report + d := by
  have hf : ¬ A.expands (Fintype.card A.X^(2^s)) d :=
    fun hg => (not_le.mpr h) (A.iterate s hg le_rfl)
  unfold expands at hf
  push Not at hf
  obtain ⟨W,hW,hgain⟩ := hf
  exact ⟨W,(Nat.le_mul_of_pos_right _ (pow_pos Fintype.card_pos 2)).trans hW,hgain⟩

end Trial
end Erdos52.Smooth
end SourceEntropyDrop

/- Erdos52/NoiseToMoves.lean -/
section SourceNoiseToMoves
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth
open Walk

def addLaw : Law where
  op := (· + ·)
  ok _ := True
  e := 0
  ok_e := trivial
  unit := zero_add
  closed _ _ _ _ := trivial
  assoc := add_assoc
  medial := by intros; ring
  cancel _ _ _ _ := add_right_cancel

def mulLaw : Law where
  op := (· * ·)
  ok x := 0 < x
  e := 1
  ok_e := one_pos
  unit := one_mul
  closed _ _ := mul_pos
  assoc := mul_assoc
  medial := by intros; ring
  cancel _ hu _ _ := mul_right_cancel₀ hu.ne'

variable {L : Law} {A : Finset ℚ} [Nonempty A]

def experiment (ha : ∀ x ∈ A, L.ok x) : Trial L where
  X := A
  Y := ℚ
  v := Subtype.val
  ok x := ha x.val x.property
  report p := L.op p.1.val p.2.val
  decode := id
  valid _ := rfl

def channel (ha : ∀ x ∈ A, L.ok x) (W : Noise L) :
    Channel W.Ω (A × A) (ℚ × W.Y) ℚ (ℚ × W.Y × ℚ) where
  seed i := (W.val i, W.obs i)
  symbol p := L.op p.1.val p.2.val
  out z := (L.op (W.val z.1) z.2.1.val, W.obs z.1, L.op z.2.1.val z.2.2.val)
  decode y := y.2.2
  visible _ := rfl
  fixed p i j := by
    simp only [Prod.mk.injEq, and_true]
    exact ⟨fun h => ⟨L.cancel _ (ha _ p.1.property) _ _ h.1,h.2⟩,
      fun h => ⟨congrArg (fun r => L.op r p.1.val) h.1,h.2⟩⟩

abbrev Pair (A : Finset ℚ) := (↥A × ↥A)

def SmallGain (ha : ∀ x ∈ A, L.ok x) (W : Noise L) (d : ℝ) :=
  H (channel ha W).out < H (channel ha W).seed + H (channel ha W).symbol + d

theorem gain_exists (ha : ∀ x ∈ A, L.ok x) (s : ℕ) (d : ℝ)
    (h : 2 * Real.logb 2 (A.card:ℝ) < (s:ℝ)*d) :
    ∃ W : Noise L, Fintype.card W.Ω ≤ A.card^(2^s) ∧ SmallGain ha W d := by
  have hu : H (experiment ha).v ≤ Real.logb 2 (A.card:ℝ) := by
    apply (H_bound _).trans
    change Real.logb 2 (Fintype.card A) ≤ _
    rw [Fintype.card_coe]
  obtain ⟨W,hs,hg⟩ := (experiment ha).noise_exists s
    ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_lt h)
  change Fintype.card W.Ω ≤ Fintype.card A ^ (2^s) at hs
  rw [Fintype.card_coe] at hs
  exact ⟨W,hs,hg⟩

variable {n : ℕ} {Q γ η θ ζ κ d : ℝ}

omit [Nonempty A] in
lemma extract_match {ha : ∀ x ∈ A, L.ok x} {W : Noise L}
    (p q : Pair A) (hc : (channel ha W).close Q p q)
    (hn : 0 < n) (_hQ : 0 < Q) (hgap : 16*Q ≤ (n:ℝ)^γ) :
    ∃ (D : Finset W.Ω) (g : W.Ω → W.Ω),
      (n:ℝ)^(-γ) * Fintype.card W.Ω ≤ D.card ∧ Set.InjOn g (↑D) ∧
        ∀ i ∈ D, L.op (W.val i) p.1.val = L.op (W.val (g i)) q.1.val := by
  obtain ⟨D,g,hd,hi,he⟩ := (channel ha W).matching Q p q
  refine ⟨D,g,?_,hi,fun i h => (Prod.mk.inj (he i h)).1⟩
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hn0.le,inv_mul_le_iff₀ (by positivity)]
  apply le_trans hc
  exact mul_le_mul hgap (Nat.cast_le.mpr hd) (Nat.cast_nonneg _) (by positivity)

lemma coloring {ha : ∀ x ∈ A, L.ok x} {W : Noise L} {rel : RelQ}
    (hQ : 1 < Q) (hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q)
    (hcolors : 4*Q ≤ (n:ℝ)^ζ)
    (hsize : A.card = n) (hg : SmallGain ha W d)
    (hrel : ∀ p p' q : Pair A, (channel ha W).close Q p q →
      (channel ha W).close Q p' q → rel p.1.val p'.1.val) :
    ∃ a : Cover L.op rel, a.Budget A (κ*(n:ℝ)^2) ((n:ℝ)^ζ) := by
  let f : Pair A → ℚ × ℚ := fun p => (p.1.val,p.2.val)
  have hi : Function.Injective f := fun _ _ e =>
    Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Subtype.ext (Prod.mk.inj e).2)
  have hd : ∀ z ∈ A ×ˢ A, ∃ p, f p = z := by
    rintro ⟨u,v⟩ hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩),rfl⟩
  obtain ⟨a,hb,hc⟩ := (channel ha W).make_cover (op := L.op) (rel := rel)
    f hi hd (by intros; assumption) hQ hsmall hg hrel
  rw [Fintype.card_prod,Fintype.card_coe,hsize,Nat.cast_mul,← pow_two] at hb
  exact ⟨a,hb,hc.trans hcolors⟩

theorem additive_cover {ha : ∀ x ∈ A, addLaw.ok x} {W : Noise addLaw}
    (hn : 0 < n) (hsize : A.card = n) (hQ : 1 < Q)
    (hgap : 16*Q ≤ (n:ℝ)^γ) (hη : γ+γ ≤ η)
    (hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q) (hcolors : 4*Q ≤ (n:ℝ)^ζ)
    (hg : SmallGain ha W d) :
    ∃ T : Finset ℚ, T.Nonempty ∧ T.card = Fintype.card W.Ω * Fintype.card W.Ω ∧
    ∃ a : Cover (· + ·) (shiftRel n T η), a.Budget A (κ*(n:ℝ)^2) ((n:ℝ)^ζ) := by
  obtain ⟨U,hu,hflat⟩ := Push.flatten univ W.val
  rw [card_univ] at hu
  have hpop (p q : Pair A) (hc : (channel ha W).close Q p q) :
      addOverlap U n γ (q.1.val-p.1.val) := by
    obtain ⟨D,g,hd,hi,he⟩ := extract_match p q hc hn (by linarith) hgap
    have hbound := hflat D (subset_univ _) g (q.1.val-p.1.val)
      (fun _ _ => mem_univ _) hi (by
        intro i h
        have e : W.val i + p.1.val = W.val (g i) + q.1.val := he i h
        linarith)
    unfold addOverlap
    rw [hu]
    exact hd.trans (Nat.cast_le.mpr hbound)
  obtain ⟨T,ht,ht'⟩ := Separation.pair_set U hn γ
  rw [hu] at ht
  refine ⟨T,card_pos.mp (ht.symm ▸ Nat.mul_pos Fintype.card_pos Fintype.card_pos),ht,?_⟩
  apply coloring (rel := shiftRel n T η) hQ hsmall hcolors hsize hg
  intro p p' q h h'
  have he := ht' _ _ (hpop p q h) (hpop p' q h')
  rw [show q.1.val - p.1.val - (q.1.val - p'.1.val) = p'.1.val-p.1.val by ring] at he
  exact Separation.relax hn hη he

theorem multiplicative_cover {ha : ∀ x ∈ A, mulLaw.ok x} {W : Noise mulLaw}
    (hn : 0 < n) (hsize : A.card = n) (hQ : 1 < Q)
    (hgap : 16*Q ≤ (n:ℝ)^γ) (hθ : γ+γ ≤ θ)
    (hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q) (hcolors : 4*Q ≤ (n:ℝ)^ζ)
    (hg : SmallGain ha W d) :
    ∃ Z : Finset ℚ, Z.Nonempty ∧ Positive Z ∧ Z.card = Fintype.card W.Ω * Fintype.card W.Ω ∧
    ∃ m : Cover (· * ·) (ratioRel n Z θ), m.Budget A (κ*(n:ℝ)^2) ((n:ℝ)^ζ) := by
  obtain ⟨U,hu,hpos,hflat⟩ := Push.flatten_mul univ W.val (fun i _ => W.ok i)
  rw [card_univ] at hu
  have hp (x : A) : 0 < x.val := ha _ x.property
  have hpop (p q : Pair A) (hc : (channel ha W).close Q p q) :
      mulOverlap U n γ (q.1.val/p.1.val) := by
    obtain ⟨D,g,hd,hi,he⟩ := extract_match p q hc hn (by linarith) hgap
    have hr := div_pos (hp q.1) (hp p.1)
    have hbound := hflat D (subset_univ _) g (q.1.val/p.1.val) hr
      (fun _ _ => mem_univ _) hi (by
        intro i h
        have e : W.val i * p.1.val = W.val (g i) * q.1.val := he i h
        rw [div_mul_eq_mul_div,div_eq_iff (hp p.1).ne',mul_comm]
        exact e.symm)
    refine ⟨hr,?_⟩
    rw [hu]
    exact hd.trans (Nat.cast_le.mpr hbound)
  obtain ⟨Z,hz,hzp,hz'⟩ := Push.square U hpos
  rw [hu] at hz
  refine ⟨Z,card_pos.mp (hz.symm ▸ Nat.mul_pos Fintype.card_pos Fintype.card_pos),hzp,hz,?_⟩
  apply coloring (rel := ratioRel n Z θ) hQ hsmall hcolors hsize hg
  intro p p' q h h'
  have he := hz' n hn γ _ _ (hpop p q h) (mulOverlap_inv (hpop p' q h'))
  have hi := hp q.1
  have hj := hp p.1
  have hk := hp p'.1
  rw [show q.1.val / p.1.val * (q.1.val / p'.1.val)⁻¹ = p'.1.val / p.1.val by field_simp] at he
  exact ⟨he.1, (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n from hn))
      (neg_le_neg hθ)) (Nat.cast_nonneg _)).trans he.2⟩

end Erdos52.Smooth
end SourceNoiseToMoves

/- Erdos52/Reduction.lean -/
section SourceReduction
/-!
# Integer sum-product deduced from the two arithmetic estimates and smoothing

The constants and size exponents are chosen in the required order.
No dependency on the heights of individual elements is allowed.
-/

open Finset
open scoped BigOperators Classical
namespace Erdos52
open Parameters

theorem positive_rat_reduction (hI : IntersectionEstimate)
    (hII : FixedDifferenceEstimate) (hs : SmoothCovers)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ A : Finset ℚ, n₀ ≤ A.card → Positive A →
      (A.card:ℝ)^(2-ε) < max ((sumset A).card:ℝ) ((prodset A).card:ℝ) := by
  let δ := ε / 8
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := by unfold δ; linarith
  have hde : 6 * δ ≤ ε := by unfold δ; linarith
  obtain ⟨k,hk'⟩ := exists_nat_ge (2/ε)
  have hk := (div_le_iff₀ hε).mp hk'
  obtain ⟨l,hl'⟩ := exists_nat_ge (1/δ)
  have hl := (div_le_iff₀ hd).mp hl'
  obtain ⟨κ,ρ,hκ,hκρ,hloss⟩ := choose_losses k l
  obtain ⟨η,θ,hη,hθ,hη',hθ',hθ''⟩ := choose_overlaps k hd
  obtain ⟨J,Ns,hS⟩ := hs η θ (δ/2) κ hη hθ (by positivity) hκ
  obtain ⟨N₁,h₁⟩ := hI δ hd hd1 (((k:ℝ)+1)*(η+η)) θ (by positivity) hη' hθ hθ'
    (J*2*(k+1)+J+1) (by omega)
  obtain ⟨N₂,h₂⟩ := hII δ hd hd1 (θ+θ) (by positivity) hθ'' (J*2+1) (by omega)
  obtain ⟨N₃,h₃⟩ := eventually_large (b := (l:ℝ)+1) (by positivity) hd
  obtain ⟨N₄,h₄⟩ := eventually_large (b := κ⁻¹) (by positivity)
    (show 0 < δ/2 by positivity)
  refine ⟨4 + Ns + N₁ + N₂ + N₃ + N₄, by omega, ?_⟩
  intro A hA hp
  let n := A.card
  have hn : 4 ≤ n := by unfold n; omega
  obtain ⟨T,Z,hT,hZ,hZp,ht,hz,a,m,ha,hm⟩ :=
    hS n (by unfold n; omega) A rfl hp
  obtain ⟨hinter,hfixed⟩ := auxiliary (k := k) (J := J) (n := n) (η := η)
    (θ := θ) (B := (n:ℝ)^δ) (by omega) hZ hZp ht hz
    (h₁ n (by unfold n; omega)) (h₂ n (by unfold n; omega)) (by positivity)
  have hscale : (n:ℝ)^(-(δ/2)) ≤ κ := by
    have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Real.rpow_neg hn0.le,inv_le_comm₀ (by positivity) hκ]
    exact h₄ n (by unfold n; omega)
  exact Walk.finite_bound hn rfl hp hd.le hde hl hk (h₃ n (by unfold n; omega))
    hκ.le hκρ hscale hloss hT hη.le hθ.le hinter hfixed a m ha hm

/-- Main implication. In particular the constant is uniform over *all*
nonempty finite sets of integers, including negative numbers and zero. -/
theorem integer_sum_product_of_three_inputs (hI : IntersectionEstimate)
    (hII : FixedDifferenceEstimate) (hs : SmoothCovers) : IntegerSumProduct := by
  intro ε hε hε'
  obtain ⟨N,hN,hbound⟩ := positive_rat_reduction hI hII hs hε hε'
  apply reduce_int_to_large_pos (α := 2-ε) (by linarith) (by linarith)
  refine ⟨N,hN,?_⟩
  intro A hA hpos
  let D := A.image (fun x : ℤ => (x:ℚ))
  have hsize : D.card = A.card := card_image_of_injective _ Int.cast_injective
  have hp : Positive D := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact_mod_cast hpos x hx
  have h := (hbound D (hA.trans hsize.ge) hp).le
  rw [hsize,show (sumset D).card = (sumset A).card from sumset_cast_rat_card A,
    show (prodset D).card = (prodset A).card from prodset_cast_rat_card A] at h
  exact h

end Erdos52
end SourceReduction

/- Erdos52/Smoothing.lean -/
section SourceSmoothing
/-! Uniform smoothing on the additive and positive multiplicative groups.
The witness-size exponent is chosen before the finite input and depends
only on the four prescribed tolerances. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Smooth

theorem smooth_covers : SmoothCovers := by
  intro η θ ζ κ hη hθ hζ hκ
  let a : ℝ := min (min (η/4) (θ/4)) (ζ/2)
  have ha : 0 < a := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have haη : a ≤ η/4 := (min_le_left _ _).trans (min_le_left _ _)
  have haθ : a ≤ θ/4 := (min_le_left _ _).trans (min_le_right _ _)
  have haζ : a ≤ ζ/2 := min_le_right _ _
  have hka := mul_pos hκ ha
  obtain ⟨s,hs⟩ := exists_nat_gt (8/(κ*a))
  have hs' := (div_lt_iff₀ hka).mp hs
  obtain ⟨N,hN⟩ := Parameters.eventually_large (b := 16) (by norm_num) ha
  obtain ⟨M,hM⟩ := exists_nat_ge ((2:ℝ)^(8/(κ*a)))
  refine ⟨2^s * 2, N + M + 2, ?_⟩
  intro n hn A hsize hpos
  have hn0 : 0 < n := by omega
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn' : (0:ℝ) < n := by linarith
  have hL : 0 < Real.logb 2 (n:ℝ) := Real.logb_pos (by norm_num) hn1
  have hlog : 8 ≤ κ*a * Real.logb 2 (n:ℝ) := by
    rw [mul_comm (κ*a),← div_le_iff₀ hka]
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by positivity : (0:ℝ) < (2:ℝ)^(8/(κ*a)))
      (hM.trans (show (M:ℝ) ≤ n by exact_mod_cast (show M ≤ n by omega)))
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hl
    exact hl
  let d := κ*a * Real.logb 2 (n:ℝ) / 4
  let Q := (n:ℝ)^a
  have hQ0 : 16 ≤ Q := hN n (by omega)
  have hQ : 1 < Q := by linarith
  have hgap : 16*Q ≤ (n:ℝ)^(a+a) := by
    rw [Real.rpow_add hn']
    exact mul_le_mul_of_nonneg_right hQ0 (by positivity : 0 ≤ (n:ℝ)^a)
  have hcolors : 4*Q ≤ (n:ℝ)^ζ := by
    have hle := Real.rpow_le_rpow_of_exponent_le hn1.le (show a+a ≤ ζ by linarith)
    exact (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 16)
      (by linarith : 0 ≤ Q)) hgap).trans hle
  have hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q := by
    unfold Q d
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn']
    linarith
  have hdrop : 2*Real.logb 2 (A.card:ℝ) < (s:ℝ)*d := by
    rw [hsize]
    unfold d
    linarith [mul_lt_mul_of_pos_right hs' hL]
  let _ : Nonempty A := nonempty_coe_sort.mpr (card_pos.mp (hsize.symm ▸ hn0))
  have ha0 : ∀ x ∈ A, addLaw.ok x := fun _ _ => trivial
  have hm0 : ∀ x ∈ A, mulLaw.ok x := hpos
  obtain ⟨V,hV,hgV⟩ := gain_exists ha0 s d hdrop
  obtain ⟨W,hW,hgW⟩ := gain_exists hm0 s d hdrop
  obtain ⟨T,hT,hTc,c,hc⟩ := additive_cover hn0 hsize hQ hgap
    (show a+a+(a+a) ≤ η by linarith) hsmall hcolors hgV
  obtain ⟨Z,hZ,hZp,hZc,m,hm⟩ := multiplicative_cover hn0 hsize hQ hgap
    (show a+a+(a+a) ≤ θ by linarith) hsmall hcolors hgW
  rw [hsize] at hV hW
  exact ⟨T,Z,hT,hZ,hZp,hTc.le.trans (Parameters.square_bound hV),
    hZc.le.trans (Parameters.square_bound hW),c,m,hc,hm⟩

/-- The full arithmetic-to-combinatorial reduction, with smoothing proved. -/
theorem integer_sum_product_of_two_estimates
    (hI : IntersectionEstimate) (hII : FixedDifferenceEstimate) : IntegerSumProduct :=
  integer_sum_product_of_three_inputs hI hII smooth_covers

end Erdos52
end SourceSmoothing

/- Erdos52/FixedDifference.lean -/
section SourceFixedDifference
/-! Estimate II from the nondegenerate correlated entropy inequality,
including the quantifiers over the auxiliary size exponent. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
namespace Path

lemma logarithm_grows {b : ℝ} (C : ℝ) (hb : 0 < b) :
    ∃ M : ℕ, ∀ n ≥ M, C ≤ b * Real.logb 2 (n:ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_ge ((2:ℝ)^(C/b))
  refine ⟨M,fun n hn => ?_⟩
  rw [mul_comm,← div_le_iff₀ hb]
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : (0:ℝ) < (2:ℝ)^(C/b)) (hM.trans (Nat.cast_le.mpr hn))
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hl

theorem records (hce : CorrelatedEntropy) (k : ℕ) (hk : 1 ≤ k)
    {θ : ℝ} (ht : 0 < θ) (J : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
      RecordAt (mulOverlap Z n θ) k ((n:ℝ)^(3*k*θ)) := by
  let ε := θ / (2*(3*θ+J))
  have ht' : 0 < 2*(3*θ+(J:ℝ)) := by positivity
  have hε : 0 < ε := div_pos ht ht'
  have hε1 : ε < 1 := (div_lt_iff₀ ht').mpr (by linarith [Nat.cast_nonneg (α := ℝ) J])
  have hkey : ε * (2*(3*θ+(J:ℝ))) = θ := div_mul_cancel₀ _ ht'.ne'
  obtain ⟨C,_,hC⟩ := hce k hk ε hε hε1
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨M,hM⟩ := logarithm_grows (b := (k:ℝ)*θ/2) C (by positivity)
  refine ⟨M+2,?_⟩
  intro n hn Z hZ hp hsize a E hu
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  by_cases he : E.Nonempty
  · have he0 : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr he)
    have hv := log_record hn' hZ hp he hε.le hC hu
    have hz : Real.logb 2 (Z.card:ℝ) ≤ (J:ℝ)*Real.logb 2 n := by
      have hm : (Z.card:ℝ) ≤ (n:ℝ)^J := by exact_mod_cast hsize
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (Nat.cast_pos.mpr (card_pos.mpr hZ)) hm
      rwa [Real.logb_pow] at hl
    apply (Real.logb_le_logb (b := 2) (by norm_num) he0 (by positivity)).mp
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn0]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hε1)
    have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hk'.le) hε.le
    have hbudget := congrArg (fun t : ℝ => t*(k:ℝ)*Real.logb 2 n) hkey
    linarith [hM n (by omega)]
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    positivity

end Path

theorem fixed_difference_of_correlated (hce : CorrelatedEntropy) : FixedDifferenceEstimate := by
  intro δ hδ _ θ ht hθ J _
  obtain ⟨m,hm⟩ := exists_nat_gt (4/δ)
  have hlen := (div_lt_iff₀ hδ).mp hm
  have hmargin : 1 + 3*((m+1:ℕ):ℝ)*θ < δ/2*((m+1:ℕ):ℝ) := by
    have h := mul_lt_mul_of_pos_left hθ (by positivity : (0:ℝ) < ((m+1:ℕ):ℝ))
    push_cast at *
    linarith
  obtain ⟨N,hN⟩ := Path.records hce (m+1) (by omega) ht J
  obtain ⟨M,hM⟩ := Parameters.eventually_large (b := 4 + 2*2^m)
    (by positivity) (show 0 < δ/2 by positivity)
  refine ⟨M+N+2,?_⟩
  intro n hn Z hZ hp hsize
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hd := hM n (by omega)
  apply Path.fixed_of_record (d := (n:ℝ)^(δ/2)) (m := m) (by linarith) ?_ ?_ ?_
    (hN n (by omega) Z hZ hp hsize)
  · have h4 : 4 ≤ (n:ℝ)^(δ/2) := by linarith [show (0:ℝ) ≤ 2*2^m by positivity]
    apply (mul_le_mul_of_nonneg_right h4 (by positivity)).trans
    rw [← Real.rpow_add hn0,add_halves]
  · positivity
  · have hh := Real.rpow_lt_rpow_of_exponent_lt hn1 hmargin
    rwa [Real.rpow_add hn0, Real.rpow_one, Real.rpow_mul_natCast hn0.le] at hh

theorem integer_sum_product_of_intersection_and_entropy
    (hI : IntersectionEstimate) (hce : CorrelatedEntropy) : IntegerSumProduct :=
  integer_sum_product_of_two_estimates hI (fixed_difference_of_correlated hce)

end Erdos52
end SourceFixedDifference

/- Erdos52/CorrelatedEntropy.lean -/
section SourceCorrelatedEntropy
/-! Correlated entropy on a nondegenerate rational equation from a
common-prime covering estimate. Both inductions preserve a constant
independent of the coefficients and the probability space. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
namespace Equation
open Erdos52.Path Erdos52.Split

lemma bound_mono {r : ℕ} {ε C D : ℝ} (h : Bound r ε C) (hc : C ≤ D) :
    Bound r ε D :=
  fun Ω μ X Y hx => (h Ω μ X Y hx).trans hc

lemma uniform_smaller {r : ℕ} {ε : ℝ}
    (ih : ∀ d < r, 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧ Bound d ε C) :
    ∃ M : ℝ, 0 ≤ M ∧ Smaller r ε M := by
  choose! f _hf hh using ih
  refine ⟨∑ d ∈ range r, |f d|,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro d hd hl
  exact bound_mono (hh d hl hd) ((le_abs_self _).trans
    (single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hl)))

theorem uniform_bound (gp : CommonPrimeSupportGeneralPosition)
    {ε : ℝ} (he : 0 < ε) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ Bound r ε C := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr' : r = 1
    · subst r
      exact ⟨0,le_rfl,one_dimensional he.le⟩
    obtain ⟨M,hM,sm⟩ := uniform_smaller ih
    let δ := min (Rare.threshold ε) (1/2)
    have hδ : 0 < δ := lt_min (Rare.threshold_pos he) (by norm_num)
    have hδ' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨b,hb,hb'⟩ := relation_mass gp r (by omega) hδ hδ'.le
    let C := 2/(b/(2:ℝ)^r) + (M+M)
    refine ⟨C,by unfold C; positivity,?_⟩
    intro Ω μ X Y hv
    suffices claim : ∀ q : ℕ, ∀ ν : FinDist Ω, ν.supp.card ≤ q →
        (∀ i ∈ ν.supp, Valid (X i)) → loss ε ν X Y ≤ C from
      claim μ.supp.card μ le_rfl hv
    intro q
    induction q using Nat.strong_induction_on with
    | h q hq =>
      intro ν hsize hx
      have low : lower ν X Y ε C := by
        intro ν' hs hl
        exact hq ν'.supp.card (hl.trans_le hsize) ν' le_rfl (fun i hi => hx i (hs hi))
      by_cases hd : ∀ p ∈ primes ν X, δ ≤ ν.prob (fun i => p ∈ primeSupp (X i))
      · obtain ⟨a,ha,hm⟩ := hb' Ω ν X hx hd
        exact common_primes ν X Y he.le sm hx low hb le_rfl ha hm
      · push Not at hd
        obtain ⟨p,hp,hl⟩ := hd
        exact rare_prime ν X Y he low hp (hl.le.trans (min_le_left _ _)) (hl.trans hδ')

end Equation

open Erdos52.Path Erdos52.Equation

/-- The coefficient-two estimate in the manuscript, in valuation coordinates. -/
theorem correlated_entropy_sharp (gp : CommonPrimeSupportGeneralPosition)
    (r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Vec r) (μ : FinDist (Vec r × Lattice r)),
      (∀ x ∈ (μ.map Prod.fst).supp, IsNonDegenerate a x) →
      (1-ε) * (entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd)) -
        2 * mutualInfo μ - C ≤ entropy (μ.map (fun p => tupleValVec p.1 + p.2)) := by
  obtain ⟨C,hC,hb⟩ := uniform_bound gp he r hr
  exact ⟨C,hC,entropy_of_bound he.le hb⟩

theorem correlated_of_common_support (gp : CommonPrimeSupportGeneralPosition) :
    CorrelatedEntropy := by
  intro r hr ε he _
  obtain ⟨C,hC,h⟩ := correlated_entropy_sharp gp r hr he
  exact ⟨C,hC,h⟩

theorem fixed_difference_of_common_support (gp : CommonPrimeSupportGeneralPosition) :
    FixedDifferenceEstimate :=
  fixed_difference_of_correlated (correlated_of_common_support gp)

theorem integer_sum_product_of_intersection_and_cover
    (hI : IntersectionEstimate) (gp : CommonPrimeSupportGeneralPosition) : IntegerSumProduct :=
  integer_sum_product_of_two_estimates hI (fixed_difference_of_common_support gp)

end Erdos52
end SourceCorrelatedEntropy

/- Erdos52/RecordEntropy.lean -/
section SourceRecordEntropy
/-! Several successive nondegenerate equations with coefficients chosen
after seeing earlier blocks. The loss in entropy is uniform in the maps,
the coefficients and the finite probability space. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Record
open Erdos52.Path Erdos52.Split Erdos52.Equation
noncomputable section

def Data : List ℕ → Type
 | [] => Unit
 | k::l => Vec k × Data l

def Values : List ℕ → Type
 | [] => Unit
 | k::l => Lattice k × Values l

def shift : (l : List ℕ) → Data l → Values l → Values l
 | [], _, _ => ()
 | _::l, x, y => (tupleValVec x.1 + y.1, shift l x.2 y.2)

/-- Coefficients in a later equation can depend on the exact values of
all earlier blocks. Every accepted tuple must be nondegenerate. -/
def Equations : (l : List ℕ) → (Data l → Prop) → Prop
 | [], _ => True
 | k::l, P => 1 ≤ k ∧ (∃ a : Vec k, ∀ u : Vec k, ∀ v : Data l,
     P (u,v) → IsNonDegenerate a u) ∧
     ∀ u : Vec k, Equations l (fun v => P (u,v))

lemma shift_left (l : List ℕ) (x : Data l) : Function.Injective (shift l x) := by
  induction l with
  | nil =>
    change Unit at x
    intro u v _
    change Unit at u v
    exact (Subsingleton.elim (α := Unit) u v)
  | cons k l ih =>
    change Vec k × Data l at x
    change Function.Injective (fun v : Lattice k × Values l =>
      (tupleValVec x.1 + v.1,shift l x.2 v.2))
    intro u v e
    exact Prod.ext (add_left_cancel (Prod.mk.inj e).1) (ih x.2 (Prod.mk.inj e).2)

variable {ε C : ℝ}

def Controls (l : List ℕ) (ε C : ℝ) : Prop :=
  ∀ (P : Data l → Prop), Equations l P → ∀ (Ω : Type) (μ : FinDist Ω)
    (X : Ω → Data l) (Y : Ω → Values l),
    (∀ i ∈ μ.supp, P (X i)) → cost ε μ X Y (fun i => shift l (X i) (Y i)) ≤ C

lemma empty_control (he : 0 < ε) : Controls [] ε 0 := by
  intro _ _ Ω μ X Y _
  change Ω → Unit at X Y
  have hj : H μ (pair X Y) ≤ H μ Y :=
    project μ _ _ (fun y => ((),y)) (fun _ _ => rfl)
  have hp : H μ Y ≤ H μ (fun _ : Ω => ()) :=
    project μ _ _ (fun _ => ()) (fun _ _ => rfl)
  have hu : 0 ≤ H μ X := entropy_nonneg _
  have hv : 0 ≤ H μ Y := entropy_nonneg _
  change cost ε μ X Y (fun _ : Ω => ()) ≤ 0
  unfold cost
  have hn (x y z w : ℝ) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : 0 ≤ w) (h4 : 0 ≤ y) :
      2*x - (1+ε)*(w+y) - z ≤ 0 := by linarith [mul_nonneg he.le (add_nonneg h3 h4)]
  exact hn _ _ _ _ hj hp hu hv

lemma cons_control {k : ℕ} {l : List ℕ} {M : ℝ} (he : 0 < ε)
    (ha : 1 ≤ k → Bound k ε M) (hb : Controls l ε C) : Controls (k::l) ε (M+C) := by
  intro P h Ω μ X Y hx
  change (Vec k × Data l) → Prop at P
  change Ω → Vec k × Data l at X
  change Ω → Lattice k × Values l at Y
  obtain ⟨hk,⟨a,hnd⟩,ht⟩ := h
  let K := fun i => ((X i).1,(Y i).1)
  let g := fun v : Vec k × Lattice k => tupleValVec v.1 + v.2
  let Z := fun i => (g (K i),shift l (X i).2 (Y i).2)
  change cost ε μ X Y Z ≤ _
  apply (by_pair μ X Y Z he.le K g Prod.fst Prod.fst Prod.fst
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).trans
  apply add_le_add
  · exact scale_bound he.le (ha hk) μ (Prod.fst ∘ K) (Prod.snd ∘ K) a
      (fun i hi => hnd _ _ (hx i hi))
  · apply avg_le
    intro b hb'
    let ν := given μ K b
    have hfix (i : Ω) (hi : i ∈ ν.supp) : K i = b := ((given_mem μ K hb').mp hi).2
    have hsmall (i : Ω) (hi : i ∈ ν.supp) : P (b.1,(X i).2) := by
      rw [← hfix i hi]
      exact hx i ((given_mem μ K hb').mp hi).1
    apply le_trans _ (hb _ (ht b.1) Ω ν (Prod.snd ∘ X) (Prod.snd ∘ Y) hsmall)
    refine reindex ν X Y Z he.le _ _ _ ?_ ?_ ?_
    · intro i hi j hj
      exact ⟨fun e => congrArg Prod.snd e,
        fun e => Prod.ext (Prod.mk.inj ((hfix i hi).trans (hfix j hj).symm)).1 e⟩
    · intro i hi j hj
      exact ⟨fun e => congrArg Prod.snd e,
        fun e => Prod.ext (Prod.mk.inj ((hfix i hi).trans (hfix j hj).symm)).2 e⟩
    · exact fun _ _ _ _ e => congrArg Prod.snd e

theorem uniform (gp : CommonPrimeSupportGeneralPosition) (he : 0 < ε) (l : List ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Controls l ε C := by
  induction l with
  | nil => exact ⟨0,le_rfl,empty_control he⟩
  | cons k l ih =>
    obtain ⟨C,hC,hb⟩ := ih
    by_cases h : 1 ≤ k
    · obtain ⟨M,hM,ha⟩ := uniform_bound gp he k h
      exact ⟨M+C,add_nonneg hM hC,cons_control he (fun _ => ha) hb⟩
    · exact ⟨0,le_rfl,fun _ hP => (h hP.1).elim⟩

end
end Erdos52.Record
end SourceRecordEntropy

/- Erdos52/RecordTransfer.lean -/
section SourceRecordTransfer
/-! Only the volume loss of the original witnesses enters the exponent.
The two terminal encodings need not be injective separately. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Record
open Erdos52.Path Erdos52.Split
noncomputable section

variable {Ω A B C' : Type} {l : List ℕ} {ε C q : ℝ}

lemma processing (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C')
    (g : B → C') (h : ∀ i ∈ μ.supp, Z i = g (Y i)) :
    H μ (pair X Y) - H μ Y ≤ H μ (pair X Z) - H μ Z := by
  have he := condEntropy_le_of_map_snd (μ.map (pair X Y)) g
  unfold condEntropy at he
  simp only [entropy_map_comp] at he
  rw [congr_H μ Z (g ∘ Y) h,congr_H μ (pair X Z) (pair X (g ∘ Y))
    (fun i hi => Prod.ext rfl (h i hi))]
  exact he

lemma lower_joint {F : Finset Ω} (hf : F.Nonempty) (X : Ω → A) (Y : Ω → B)
    (hi : Set.InjOn (pair X Y) (↑F : Set Ω)) :
    Real.logb 2 (F.card:ℝ) ≤ H (FinDist.uniform F hf) (pair X Y) := by
  have he := determined (FinDist.uniform F hf) id (pair X Y)
    (fun _ h _ h' e => hi h h' e)
  have hid : H (FinDist.uniform F hf) id = Real.logb 2 (F.card:ℝ) := by
    unfold H
    rw [entropy_map_of_injective _ Function.injective_id,entropy_uniform]
  rwa [hid] at he

lemma lower_conditional {F : Finset Ω} (hf : F.Nonempty) {S : Finset B}
    (X : Ω → A) (Y : Ω → B) (Z : Ω → C') (g : B → C')
    (hi : Set.InjOn (pair X Y) (↑F : Set Ω)) (hs : ∀ i ∈ F, Y i ∈ S)
    (h : ∀ i ∈ F, Z i = g (Y i)) :
    Real.logb 2 (F.card:ℝ) - Real.logb 2 (S.card:ℝ) ≤
      H (FinDist.uniform F hf) (pair X Z) - H (FinDist.uniform F hf) Z :=
  (sub_le_sub (lower_joint hf X Y hi) (uniform_map_bound hf Y hs)).trans
    (processing _ X Y Z g h)

theorem transfer (he : 0 ≤ ε) (hc : Controls l ε C)
    {P : Data l → Prop} (heq : Equations l P) {F : Finset Ω} (hf : F.Nonempty)
    (X : Ω → Data l) (Y Z : Ω → Values l)
    (hx : ∀ i ∈ F, P (X i)) (hz : ∀ i ∈ F, Z i = shift l (X i) (Y i))
    {L V : ℝ} (hX : H (FinDist.uniform F hf) X ≤ L)
    (hY : H (FinDist.uniform F hf) Y ≤ V)
    (hy : L-q ≤ H (FinDist.uniform F hf) (pair X Y) - H (FinDist.uniform F hf) Y)
    (hp : L-q ≤ H (FinDist.uniform F hf) (pair X Z) - H (FinDist.uniform F hf) Z) :
    (1-ε)*L ≤ 2*q + ε*V + C := by
  let μ := FinDist.uniform F hf
  have hh := hc P heq Ω μ X Y hx
  unfold Split.cost at hh
  rw [← congr_H μ Z _ hz] at hh
  have hj : H μ (pair X Z) ≤ H μ (pair X Y) := by
    apply determined
    intro i hi j hj e
    apply Prod.ext (Prod.mk.inj e).1
    change Z i = Z j
    rw [hz i hi,hz j hj,(Prod.mk.inj e).1,(Prod.mk.inj e).2]
  dsimp [μ] at hh hj
  linarith [mul_le_mul_of_nonneg_left (add_le_add hX hY) he]

/-- Counting form of the record bound. A label i carries the record
x i. For every admissible pair (i,v), the new witness w(i,v) determines
the translated record of the old witness. -/
theorem incidence_record (he : 0 ≤ ε) (hc : Controls l ε C)
    {P : Data l → Prop} (heq : Equations l P)
    {E : Finset A} {S : Finset B} {F : Finset (A × B)} (hf : F.Nonempty)
    (x : A → Data l) (y z : B → Values l) (w : A × B → B)
    (hi : Set.InjOn x (↑E : Set A)) (hx : ∀ i ∈ E, P (x i))
    (ha : ∀ i ∈ F, i.1 ∈ E) (hb : ∀ i ∈ F, i.2 ∈ S) (hw : ∀ i ∈ F, w i ∈ S)
    (hinj : ∀ i ∈ F, ∀ j ∈ F, i.1 = j.1 → w i = w j → i = j)
    (hshift : ∀ i ∈ F, z (w i) = shift l (x i.1) (y i.2))
    (hvol : Real.logb 2 (E.card:ℝ) + Real.logb 2 (S.card:ℝ) - q ≤ Real.logb 2 (F.card:ℝ)) :
    (1-ε)*Real.logb 2 (E.card:ℝ) ≤ 2*q + ε*Real.logb 2 (S.card:ℝ) + C := by
  let X := fun i : A × B => x i.1
  have hu : Real.logb 2 (E.card:ℝ)-q ≤ Real.logb 2 (F.card:ℝ)-Real.logb 2 (S.card:ℝ) := by
    linarith
  apply transfer he hc heq hf X (y ∘ Prod.snd) (z ∘ w) (fun i h => hx _ (ha i h)) hshift
  · exact (project _ X Prod.fst x (fun _ _ => rfl)).trans (uniform_map_bound hf Prod.fst ha)
  · exact (project _ _ Prod.snd y (fun _ _ => rfl)).trans (uniform_map_bound hf Prod.snd hb)
  · apply hu.trans (lower_conditional hf X Prod.snd _ y _ hb (fun _ _ => rfl))
    intro i h j h' e
    exact Prod.ext (hi (ha i h) (ha j h') (Prod.mk.inj e).1) (Prod.mk.inj e).2
  · apply hu.trans (lower_conditional hf X w _ z _ hw (fun _ _ => rfl))
    intro i h j h' e
    exact hinj i h j h' (hi (ha i h) (ha j h') (Prod.mk.inj e).1) (Prod.mk.inj e).2

end
end Erdos52.Record
end SourceRecordTransfer

/- Erdos52/JointRecords.lean -/
section SourceJointRecords
/-! Bounds on successive records. Use the same t old and new witnesses
throughout the record, even if it has many blocks. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Record
open Erdos52.Path Erdos52.Split
noncomputable section

variable {A : Type} {t n J : ℕ} {l : List ℕ} {ε C θ ζ : ℝ}
    {Z : Finset ℚ} {E : Finset A}

def cube (Z : Finset ℚ) (t : ℕ) : Finset (Lattice t) :=
  Fintype.piFinset fun _ => Z.image valVec

def available (Z : Finset ℚ) (g : Vec t) : Finset (Lattice t) :=
  Fintype.piFinset fun j => hit (Z.image valVec) (valVec (g j))

lemma cube_card (hp : Positive Z) (t : ℕ) : (cube Z t).card = Z.card^t := by
  rw [cube,Fintype.card_piFinset]
  simp [val_image_card hp]

lemma available_card (hp : Positive Z) (g : Vec t) (h : ∀ j, mulOverlap Z n θ (g j)) :
    ((n:ℝ)^(-θ)*Z.card)^t ≤ (available Z g).card := by
  rw [available,Fintype.card_piFinset,Nat.cast_prod]
  have h1 := prod_le_prod₀ (s := univ) (fun _ _ => by positivity : ∀ j : Fin t, j ∈ univ →
      0 ≤ (n:ℝ)^(-θ)*Z.card) (fun j _ => single_hit hp (h j))
  simpa only [prod_const,card_univ,Fintype.card_fin] using h1

lemma endpoints {g : Vec t} {v : Lattice t} (h : v ∈ available Z g) :
    v ∈ cube Z t ∧ tupleValVec g + v ∈ cube Z t := by
  have hs := Fintype.mem_piFinset.mp h
  exact ⟨Fintype.mem_piFinset.mpr (fun i => (mem_filter.mp (hs i)).1),
    Fintype.mem_piFinset.mpr (fun i => (mem_filter.mp (hs i)).2)⟩

def samples (E : Finset A) (Z : Finset ℚ) (g : A → Vec t) :=
  (E ×ˢ cube Z t).filter fun p => p.2 ∈ available Z (g p.1)

lemma samples_lower [DecidableEq A] (hp : Positive Z) (g : A → Vec t)
    (h : ∀ i ∈ E, ∀ j, mulOverlap Z n θ (g i j)) :
    (E.card:ℝ)*((n:ℝ)^(-θ)*Z.card)^t ≤ (samples E Z g).card := by
  have he := card_eq_sum_card_fiberwise (f := Prod.fst) (s := samples E Z g) (t := E)
    (fun _ hu => (mem_product.mp (mem_filter.mp hu).1).1)
  rw [he,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => (available_card hp _ (h i hi)).trans (Nat.cast_le.mpr ?_)
  apply card_le_card_of_injOn (fun v => (i,v))
  · intro v hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,(endpoints hv).1⟩,hv⟩,rfl⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2

theorem log_bound (he : 0 ≤ ε) (hc : Controls l ε C) {P : Data l → Prop}
    (heq : Equations l P) (hn : 0 < (n:ℝ)) (hz : Z.Nonempty) (hp : Positive Z)
    (hne : E.Nonempty) (g : A → Vec t) (h : ∀ i ∈ E, ∀ j, mulOverlap Z n θ (g i j))
    (x : A → Data l) (y z : Lattice t → Values l)
    (hi : Set.InjOn x (↑E : Set A)) (hx : ∀ i ∈ E, P (x i))
    (hm : ∀ i ∈ E, ∀ v, z (tupleValVec (g i) + v) = shift l (x i) (y v)) :
    (1-ε)*Real.logb 2 (E.card:ℝ) ≤
      2*((t:ℝ)*θ*Real.logb 2 n) + ε*((t:ℝ)*Real.logb 2 Z.card) + C := by
  have h1 : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have h2 : (0:ℝ) < Z.card := Nat.cast_pos.mpr (card_pos.mpr hz)
  have hs := samples_lower hp g h
  have h3 : 0 < (E.card:ℝ)*((n:ℝ)^(-θ)*Z.card)^t := by positivity
  have hf := card_pos.mp (Nat.cast_pos.mp (h3.trans_le hs))
  have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) h3 hs
  rw [Real.logb_mul h1.ne' (by positivity),Real.logb_pow,Real.logb_mul (by positivity) h2.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hn] at hh
  have hcube : Real.logb 2 ((cube Z t).card:ℝ) = (t:ℝ)*Real.logb 2 Z.card := by
    rw [cube_card hp,Nat.cast_pow,Real.logb_pow]
  let w := fun p : A × Lattice t => tupleValVec (g p.1)+p.2
  have ha : ∀ p ∈ samples E Z g, p.1 ∈ E := fun _ hh => (mem_product.mp (mem_filter.mp hh).1).1
  rw [← hcube]
  refine incidence_record he hc heq hf x y z w hi hx ha
    (fun _ h => (mem_product.mp (mem_filter.mp h).1).2)
    (fun _ h => (endpoints (mem_filter.mp h).2).2) ?_ (fun p h => hm p.1 (ha p h) p.2) ?_
  · intro i _ j _ he hw
    unfold w at hw
    rw [he] at hw
    exact Prod.ext he (add_left_cancel hw)
  · rw [hcube]
    linarith

/-- The exponent loss counts t input variables. It is independent of the
number and sizes of the equation blocks and of the exponent J. -/
theorem count (gp : CommonPrimeSupportGeneralPosition) (l : List ℕ) (t J : ℕ)
    (ht : 0 ≤ θ) (hzeta : 0 < ζ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
      ∀ (A : Type) (E : Finset A) (g : A → Vec t), (∀ i ∈ E, ∀ j, mulOverlap Z n θ (g i j)) →
      ∀ P : Data l → Prop, Equations l P →
      ∀ (x : A → Data l) (y z : Lattice t → Values l),
      Set.InjOn x (↑E : Set A) → (∀ i ∈ E, P (x i)) →
      (∀ i ∈ E, ∀ v, z (tupleValVec (g i) + v) = shift l (x i) (y v)) →
      (E.card:ℝ) ≤ (n:ℝ)^(2*t*θ+ζ) := by
  let b := 2*t*θ+ζ
  have hb : 0 < b := by unfold b; positivity
  let ε := ζ/(2*(b+t*J))
  have hden : 0 < 2*(b+t*J) := by positivity
  have he : 0 < ε := div_pos hzeta hden
  have he1 : ε < 1 := by
    apply (div_lt_iff₀ hden).mpr
    unfold b
    linarith [show (0:ℝ) ≤ t*θ by positivity,show (0:ℝ) ≤ (t:ℝ)*J by positivity]
  have hkey : ε*(2*(b+t*J)) = ζ := div_mul_cancel₀ _ hden.ne'
  obtain ⟨C,_,hc⟩ := uniform gp he l
  obtain ⟨M,hM⟩ := logarithm_grows (b := ζ/2) C (by positivity)
  refine ⟨M+2,?_⟩
  intro n hn Z hz hp hsize A E g h P heq x y z hi hx hm
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hne : E.Nonempty
  · have hl := log_bound he.le hc heq hn0 hz hp hne g h x y z hi hx hm
    have hz' := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr hz))
      (show (Z.card:ℝ) ≤ (n:ℝ)^J by exact_mod_cast hsize)
    rw [Real.logb_pow] at hz'
    have hd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg t)) he.le
    apply (Real.logb_le_logb (b := 2) (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr hne))
      (by positivity)).mp
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn0]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr he1)
    have hh := congrArg (fun q => q*Real.logb 2 n) hkey
    unfold b at hh
    linarith [hM n (by omega)]
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
    positivity

end
end Erdos52.Record
end SourceJointRecords

/- Erdos52/ValuationCells.lean -/
section SourceValuationCells
/-! A weighted count of valuation patterns. Within a valuation cell, two
different children cannot both contain more than half the candidates.
For a fixed endpoint the radii where its child is small have a geometric
weight bound. No choice of a common denominator is required. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
noncomputable section

abbrev Pool := ℚ → Finset ℚ

def agree (p : ℕ) (t : ℤ) (x y : ℚ) := x = y ∨ t ≤ padicValRat p (y-x)

variable {p : ℕ} {t u : ℤ} {x y z : ℚ} {s α : ℝ} {C : Pool}

lemma agree_refl (p : ℕ) (t : ℤ) (x : ℚ) : agree p t x x := Or.inl rfl

lemma agree_comm (h : agree p t x y) : agree p t y x := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rwa [← neg_sub y x,padicValRat.neg])

lemma agree_trans (hp : p.Prime) (h : agree p t x y) (h' : agree p t y z) :
    agree p t x z := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases he : x = z
  · exact Or.inl he
  rcases h with he'|h
  · exact he' ▸ h'
  rcases h' with he'|h'
  · exact he' ▸ Or.inr h
  right
  have hz : z-y+(y-x) ≠ 0 := by rw [sub_add_sub_cancel]; exact sub_ne_zero.mpr (Ne.symm he)
  have hd := padicValRat.min_le_padicValRat_add (p := p) hz
  rw [sub_add_sub_cancel] at hd
  exact (le_min h' h).trans hd

def pool (C : Pool) (p : ℕ) (t : ℤ) (x : ℚ) := (C x).filter (agree p t x)

lemma pool_mono (C : Pool) (p : ℕ) (x : ℚ) (h : t ≤ u) :
    pool C p u x ⊆ pool C p t x := by
  intro y hy
  obtain ⟨hy,hz⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,hz.imp_right (fun ht => h.trans ht)⟩

lemma pool_equal (hp : p.Prime) (h : agree p t x y) (hc : C x = C y) :
    pool C p t x = pool C p t y := by
  ext z
  simp only [pool,mem_filter,hc]
  exact and_congr_right' ⟨agree_trans hp (agree_comm h),agree_trans hp h⟩

def light (C : Pool) (p : ℕ) (t : ℤ) (x : ℚ) :=
  2*(pool C p (t+1) x).card ≤ (pool C p t x).card

lemma light_side (hp : p.Prime) (hc : C x = C y) (hne : x ≠ y)
    (he : padicValRat p (y-x) = t) :
    light C p t x ∨ light C p t y := by
  have h := pool_equal hp (Or.inr he.ge : agree p t x y) hc
  have hdis : Disjoint (pool C p (t+1) x) (pool C p (t+1) y) := by
    apply disjoint_left.mpr
    intro z hx hy
    have he' := agree_trans hp (mem_filter.mp hx).2 (agree_comm (mem_filter.mp hy).2)
    have := he'.resolve_left hne
    omega
  have hs : pool C p (t+1) x ∪ pool C p (t+1) y ⊆ pool C p t x := by
    apply union_subset (pool_mono _ _ _ (by omega))
    rw [h]
    exact pool_mono _ _ _ (by omega)
  have hh := card_le_card hs
  rw [card_union_of_disjoint hdis] at hh
  unfold light
  rw [← h]
  omega

def charge (C : Pool) (p : ℕ) (α : ℝ) (x : ℚ) (t : ℤ) :=
  if light C p t x then ((pool C p t x).card:ℝ)^α else 0

def factor (α : ℝ) := (2:ℝ)^α / ((2:ℝ)^α - 1)

lemma factor_id (hα : 0 < α) : factor α * ((2:ℝ)^α - 1) = (2:ℝ)^α :=
  div_mul_cancel₀ _ (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)).ne'

lemma factor_pos (hα : 0 < α) : 0 < factor α :=
  div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα))

lemma charge_sum_aux (hα : 0 < α) (C : Pool) (p : ℕ) (x : ℚ) (V : Finset ℤ)
    (hs : 0 ≤ s) (h : ∀ t ∈ V, ((pool C p t x).card:ℝ) ≤ s) :
    ∑ t ∈ V, charge C p α x t ≤ factor α * s^α := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    by_cases hv : V.Nonempty
    · let t := V.min' hv
      have ht : t ∈ V := min'_mem _ _
      rw [← add_sum_erase _ _ ht,charge]
      split
      · next hl =>
        have hsmall (u : ℤ) (hu : u ∈ V.erase t) : ((pool C p u x).card:ℝ) ≤ s/2 := by
          obtain ⟨hn,hu⟩ := mem_erase.mp hu
          have hle : t ≤ u := min'_le _ _ hu
          have hsub := card_le_card (pool_mono C p x (by omega : t+1 ≤ u))
          unfold light at hl
          have hle' : 2*((pool C p u x).card:ℝ) ≤ (pool C p t x).card := by
            exact_mod_cast (Nat.mul_le_mul_left 2 hsub).trans hl
          linarith [h t ht]
        have htail := ih _ (erase_ssubset ht) (s := s/2) (by positivity) hsmall
        apply (add_le_add (Real.rpow_le_rpow (by positivity) (h t ht) hα.le) htail).trans
        rw [Real.div_rpow hs (by norm_num),← mul_div_assoc,← le_sub_iff_add_le',
          div_le_iff₀ (by positivity)]
        linarith [congrArg (fun z => z*s^α) (factor_id hα)]
      · rw [zero_add]
        exact ih _ (erase_ssubset ht) hs (fun u hu => h u (mem_of_mem_erase hu))
    · rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
      exact mul_nonneg (factor_pos hα).le (by positivity)

lemma charge_sum (hα : 0 < α) (C : Pool) (p : ℕ) (x : ℚ) (V : Finset ℤ) :
    ∑ t ∈ V, charge C p α x t ≤ factor α * ((C x).card:ℝ)^α :=
  charge_sum_aux hα C p x V (by positivity)
    (fun _ _ => Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

end
end Erdos52.Digits
end SourceValuationCells

/- Erdos52/PatternMass.lean -/
section SourcePatternMass
/-! Squared matching counts over valuations visible on specified primes. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
noncomputable section

variable {S T E : Finset ℚ} {C : Pool} {p : ℕ} {t : ℤ} {α : ℝ}

def weight (C : Pool) (α : ℝ) (S : Finset ℚ) :=
  ∑ x ∈ S, ((C x).card:ℝ)^α

def small (C : Pool) (p : ℕ) (t : ℤ) (S : Finset ℚ) := S.filter (light C p t)

lemma weight_pos (C : Pool) (α : ℝ) (S : Finset ℚ) : 0 ≤ weight C α S :=
  sum_nonneg (fun _ _ => by positivity)

lemma weight_card (hα : 0 < α) (hc : ∀ x ∈ S, x ∈ C x) : (S.card:ℝ) ≤ weight C α S := by
  rw [← mul_one (S.card:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  exact Real.one_le_rpow (by exact_mod_cast
    (show 1 ≤ (C x).card from card_pos.mpr ⟨x,hc x hx⟩)) hα.le

lemma weight_le (hα : 0 < α) (C : Pool) (p : ℕ) (t : ℤ) (S : Finset ℚ) :
    weight (pool C p t) α S ≤ weight C α S :=
  sum_le_sum fun _ _ => Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hα.le

lemma light_weight (hα : 0 < α) (C : Pool) (p : ℕ) (S : Finset ℚ) (V : Finset ℤ) :
    ∑ t ∈ V, weight (pool C p t) α (small C p t S) ≤ factor α * weight C α S := by
  simp only [weight,small,sum_filter]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun x _ => charge_sum hα C p x V

def matchers (S T : Finset ℚ) (h : ℚ) := S.filter fun x => x+h ∈ T

def energy (S T E : Finset ℚ) :=
  ∑ h ∈ E, ((matchers S T h).card:ℝ)^2

def Coherent (C : Pool) (S T E : Finset ℚ) : Prop :=
  ∀ h ∈ E, ∀ x ∈ S, x+h ∈ T → C x = C (x+h)

lemma match_bound (S T : Finset ℚ) (h : ℚ) :
    ((matchers S T h).card:ℝ)^2 ≤ (S.card:ℝ)*T.card := by
  have h1 : (matchers S T h).card ≤ S.card := card_le_card (filter_subset _ _)
  have h2 : (matchers S T h).card ≤ T.card :=
    card_le_card_of_injOn (· + h) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => add_right_cancel h)
  rw [pow_two]
  exact_mod_cast Nat.mul_le_mul h1 h2

lemma match_split (hp : p.Prime) (hco : Coherent C S T E)
    {h : ℚ} (hh : h ∈ E) (hz : h ≠ 0) (ht : padicValRat p h = t) :
    ((matchers S T h).card:ℝ)^2 ≤
    2 * (((matchers (small C p t S) T h).card:ℝ)^2 +
      ((matchers S (small C p t T) h).card:ℝ)^2) := by
  let A := matchers (small C p t S) T h
  let B := matchers S (small C p t T) h
  have hsub : matchers S T h ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    have hne : x ≠ x+h := by intro he; exact hz (by linarith)
    rcases light_side hp (hco h hh x hx hy) hne (by rwa [add_sub_cancel_left] :
        padicValRat p (x+h-x) = t) with h1|h2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h1⟩,hy⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,mem_filter.mpr ⟨hy,h2⟩⟩)
  have hle : ((matchers S T h).card:ℝ) ≤ A.card + (B.card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le A B)
  apply (pow_le_pow_left₀ (by positivity) hle 2).trans
  change _ ≤ 2*(((A.card:ℝ)^2) + (B.card:ℝ)^2)
  nlinarith [sq_nonneg ((A.card:ℝ)-B.card)]

def group (E : Finset ℚ) (p : ℕ) (t : ℤ) := E.filter fun h => padicValRat p h = t

lemma coherent_smaller {S' T' : Finset ℚ} (hp : p.Prime) (hco : Coherent C S T E)
    (hs : S' ⊆ S) (ht : T' ⊆ T) (t : ℤ) :
    Coherent (pool C p t) S' T' (group E p t) := by
  intro h hh x hx hy
  obtain ⟨hh,he⟩ := mem_filter.mp hh
  exact pool_equal hp (Or.inr (by rw [add_sub_cancel_left,he])) (hco h hh x (hs hx) (ht hy))

lemma energy_split (hp : p.Prime) (hco : Coherent C S T E)
    (hn : ∀ h ∈ E, h ≠ 0) :
    energy S T E ≤ 2 * ∑ t ∈ E.image (padicValRat p),
      (energy (small C p t S) T (group E p t) +
       energy S (small C p t T) (group E p t)) := by
  have hmap : Set.MapsTo (padicValRat p) (↑E : Set ℚ)
      (↑(E.image (padicValRat p)) : Set ℤ) := fun _ h => mem_image_of_mem _ h
  unfold energy
  rw [← sum_fiberwise_of_maps_to hmap,mul_sum]
  apply sum_le_sum
  intro t _
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun h hh => match_split hp hco (mem_filter.mp hh).1
    (hn h (mem_filter.mp hh).1) (mem_filter.mp hh).2

end
end Erdos52.Digits
end SourcePatternMass

/- Erdos52/Patterns.lean -/
section SourcePatterns
/-! A bound exponential in the number of queried primes with an
arbitrarily small power of the auxiliary volume. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
noncomputable section

def pattern (P : List ℕ) (h : ℚ) := P.map fun p => padicValRat p h

variable {S T E : Finset ℚ} {C : Pool} {P : List ℕ} {α : ℝ}

lemma first_stage (h : Set.InjOn (pattern []) (↑E : Set ℚ)) :
    energy S T E ≤ (S.card:ℝ) * T.card := by
  have hc : (E.card:ℝ) ≤ 1 := by
    have ht : E.card ≤ 1 := card_le_one.mpr (fun _ ha _ hb => h ha hb rfl)
    exact_mod_cast ht
  have ht := sum_le_sum (s := E) (fun h _ => match_bound S T h)
  rw [sum_const,nsmul_eq_mul] at ht
  exact ht.trans (mul_le_of_le_one_left (by positivity) hc)

lemma pattern_tail {p : ℕ} (h : Set.InjOn (pattern (p::P)) (↑E : Set ℚ)) (t : ℤ) :
    Set.InjOn (pattern P) (↑(group E p t) : Set ℚ) := by
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  apply h hx hy
  change padicValRat p x :: pattern P x = padicValRat p y :: pattern P y
  rw [hx',hy',he]

def base (α : ℝ) := 4*factor α

lemma combine_weights (hα : 0 < α) (C : Pool) (p : ℕ) (S T : Finset ℚ)
    (V : Finset ℤ) (d : ℕ) :
    2*(∑ t ∈ V,
      ((base α)^d * weight (pool C p t) α (small C p t S) * weight (pool C p t) α T +
       (base α)^d * weight (pool C p t) α S * weight (pool C p t) α (small C p t T))) ≤
    (base α)^(d+1) * weight C α S * weight C α T := by
  have hb : 0 ≤ (base α)^d := pow_nonneg (by unfold base; have := factor_pos hα; positivity) _
  have hs := weight_pos C α S
  have ht := weight_pos C α T
  calc
    _ ≤ 2*∑ t ∈ V, ((base α)^d * weight (pool C p t) α (small C p t S) * weight C α T +
        (base α)^d * weight C α S * weight (pool C p t) α (small C p t T)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum
          intro t _
          exact add_le_add
            (mul_le_mul_of_nonneg_left (weight_le hα C p t T) (mul_nonneg hb (weight_pos _ _ _)))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_le hα C p t S) hb)
              (weight_pos _ _ _))
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum]
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (light_weight hα C p S V) hb) ht
      have h2 := mul_le_mul_of_nonneg_left (light_weight hα C p T V) (mul_nonneg hb hs)
      apply (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)).trans
      rw [pow_succ]
      unfold base
      exact le_of_eq (by ring)

theorem energy_bound (hα : 0 < α) (hp : ∀ p ∈ P, Nat.Prime p)
    (h : Set.InjOn (pattern P) (↑E : Set ℚ)) (hn : ∀ x ∈ E, x ≠ 0)
    (hco : Coherent C S T E)
    (ha : ∀ x ∈ S, x ∈ C x) (hb : ∀ y ∈ T, y ∈ C y) :
    energy S T E ≤ (base α)^P.length * weight C α S * weight C α T := by
  induction P generalizing S T E C with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul]
    exact (first_stage h).trans (mul_le_mul (weight_card hα ha) (weight_card hα hb)
      (Nat.cast_nonneg _) (weight_pos _ _ _))
  | cons p P ih =>
    have hp' := hp p (List.mem_cons_self)
    have htail : ∀ q ∈ P, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    apply (energy_split hp' hco hn).trans
    apply le_trans _ (combine_weights hα C p S T (E.image (padicValRat p)) P.length)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro t _
    have hx (x : ℚ) (h : x ∈ C x) : x ∈ pool C p t x :=
      mem_filter.mpr ⟨h,agree_refl p t x⟩
    have hn' : ∀ x ∈ group E p t, x ≠ 0 := fun _ hg => hn _ (mem_filter.mp hg).1
    apply add_le_add
    · exact ih htail (pattern_tail h t) hn'
        (coherent_smaller hp' hco (filter_subset _ _) Subset.rfl t)
        (fun x hh => hx _ (ha x (mem_filter.mp hh).1)) (fun x hh => hx _ (hb x hh))
    · exact ih htail (pattern_tail h t) hn'
        (coherent_smaller hp' hco Subset.rfl (filter_subset _ _) t)
        (fun x hh => hx _ (ha x hh)) (fun x hh => hx _ (hb x (mem_filter.mp hh).1))

lemma reps {X Y : Type} [DecidableEq X] [DecidableEq Y] (A : Finset X) (f : X → Y)
    [Nonempty X] : ∃ B ⊆ A, Set.InjOn f (↑B : Set X) ∧ B.card = (A.image f).card := by
  have h : ∀ y ∈ A.image f, ∃ x ∈ A, f x = y := fun _ hy => mem_image.mp hy
  choose! g hg hs using h
  have hi : Set.InjOn g (↑(A.image f) : Set Y) := by
    intro i hu j hv he
    exact (hs i hu).symm.trans ((congrArg f he).trans (hs j hv))
  refine ⟨(A.image f).image g,?_,?_,card_image_of_injOn hi⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hg y hy
  · intro x hx z hz he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact congrArg g ((hs i hi).symm.trans (he.trans (hs j hj)))

theorem pattern_count {n : ℕ} {η : ℝ} (hα : 0 < α) (hn : 0 < (n:ℝ))
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : S.Nonempty)
    (h : ∀ x ∈ E, x ≠ 0 ∧ addOverlap S n η x) :
    ((E.image (pattern P)).card:ℝ) ≤ (base α)^P.length * ((S.card:ℝ)^α)^2 * ((n:ℝ)^η)^2 := by
  obtain ⟨B,hb,hi,hcard⟩ := reps E (pattern P)
  let C : Pool := fun _ => S
  have he := energy_bound (C := C) (S := S) (T := S) hα hp hi
    (fun x hx => (h x (hb hx)).1) (fun _ _ _ _ _ => rfl) (fun _ h => h) (fun _ h => h)
  have hl : (B.card:ℝ) * ((n:ℝ)^(-η)*S.card)^2 ≤ energy S S B := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun x hx => pow_le_pow_left₀ (by positivity)
      (Refine.shift_count x (h x (hb hx)).2) 2)
  have hwt : weight C α S = (S.card:ℝ)*(S.card:ℝ)^α := by simp [weight,C]
  have hs' : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hh := hl.trans he
  rw [← hcard]
  rw [hwt,Real.rpow_neg hn.le] at hh
  apply le_of_mul_le_mul_right _ (show 0 < (((n:ℝ)^η)⁻¹*S.card)^2 by positivity)
  apply hh.trans
  exact le_of_eq (by field_simp)

end
end Erdos52.Digits
end SourcePatterns

/- Erdos52/MonomialRecords.lean -/
section SourceMonomialRecords
/-! Uniform counting theorem for monomial records, with arbitrary signed
integer exponents and a common translation for each input coordinate. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Record
open Erdos52.Path
noncomputable section

variable {t : ℕ}

def monomial (a : Fin t → ℤ) (x : Vec t) : ℚ := ∏ i, (x i)^(a i)
def linear (a : Fin t → ℤ) (v : Lattice t) : ValGroup := ∑ i, (a i) • v i

lemma valuation_pow {x : ℚ} (hx : x ≠ 0) (n : ℕ) :
    valVec (x^n) = n • valVec x := by
  induction n with
  | zero => simp [valVec_one]
  | succ n ih => rw [pow_succ,valVec_mul (pow_ne_zero n hx) hx,ih,add_smul,one_smul]

lemma valuation_zpow {x : ℚ} (hx : x ≠ 0) (m : ℤ) :
    valVec (x^m) = m • valVec x := by
  cases m with
  | ofNat n => simpa using valuation_pow hx n
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, valVec_inv,← Nat.cast_add_one,zpow_natCast,valuation_pow hx,neg_smul,natCast_zsmul]

lemma valuation_monomial (a : Fin t → ℤ) (x : Vec t) (hx : ∀ i, x i ≠ 0) :
    valVec (monomial a x) = linear a (tupleValVec x) := by
  suffices hm : ∀ S : Finset (Fin t), valVec (∏ i ∈ S, x i ^ a i) =
      ∑ i ∈ S, a i • valVec (x i) from hm univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [valVec_one]
  | @insert j S hj ih =>
    have hn (i : Fin t) : x i ^ a i ≠ 0 := zpow_ne_zero _ (hx i)
    rw [prod_insert hj,sum_insert hj,valVec_mul (hn j) (prod_ne_zero_iff.mpr (fun i _ => hn i)),
      ih,valuation_zpow (hx j)]

lemma linear_add (a : Fin t → ℤ) (v w : Lattice t) :
    linear a (v+w) = linear a v + linear a w := by
  simp [linear,smul_add,sum_add_distrib]

def Powers (t : ℕ) : List ℕ → Type
  | [] => Unit
  | k::l => (Fin k → Fin t → ℤ) × Powers t l

def eval : (l : List ℕ) → Powers t l → Vec t → Data l
  | [], _, _ => ()
  | _::l, a, x => (fun j => monomial (a.1 j) x,eval l a.2 x)

def act : (l : List ℕ) → Powers t l → Lattice t → Values l
  | [], _, _ => ()
  | _::l, a, v => (fun j => linear (a.1 j) v,act l a.2 v)

lemma translate (l : List ℕ) (a : Powers t l) (x : Vec t) (hx : ∀ j, x j ≠ 0)
    (v : Lattice t) :
    act l a (tupleValVec x + v) = shift l (eval l a x) (act l a v) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    change (Fin k → Fin t → ℤ) × Powers t l at a
    change ((fun j => linear (a.1 j) (tupleValVec x + v)),act l a.2 (tupleValVec x + v)) =
      ((tupleValVec (fun j => monomial (a.1 j) x) + fun j => linear (a.1 j) v),
        shift l (eval l a.2 x) (act l a.2 v))
    exact Prod.ext (funext (fun j => (linear_add _ _ _).trans (by
      change _ = valVec (monomial (a.1 j) x) + linear (a.1 j) v
      rw [valuation_monomial _ x hx]))) (ih a.2)

lemma with_scale (l : List ℕ) (a : Powers t l) (x z : Vec t)
    (hx : ∀ j, x j ≠ 0) (hz : ∀ j, z j ≠ 0) (v : Lattice t) :
    act l a (tupleValVec z + (tupleValVec (fun j => x j / z j) + v)) =
      shift l (eval l a x) (act l a v) := by
  have he : tupleValVec z + tupleValVec (fun j => x j / z j) = tupleValVec x := by
    funext j
    simp only [Pi.add_apply,tupleValVec,valVec_div (hx j) (hz j)]
    abel
  rw [← add_assoc,he,translate _ _ _ hx]

theorem monomial_count (gp : CommonPrimeSupportGeneralPosition)
    (l : List ℕ) (t J : ℕ) {θ ζ : ℝ} (ht : 0 ≤ θ) (hzeta : 0 < ζ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
      ∀ (E : Finset (Vec t)) (z : Vec t), (∀ j, 0 < z j) →
      (∀ x ∈ E, ∀ j, mulOverlap Z n θ (x j/z j)) →
      ∀ (a : Powers t l) (P : Data l → Prop), Equations l P →
      (∀ x ∈ E, P (eval l a x)) →
      ((E.image (eval l a)).card:ℝ) ≤ (n:ℝ)^(2*t*θ+ζ) := by
  obtain ⟨N,hN⟩ := count gp l t J ht hzeta
  refine ⟨N,?_⟩
  intro n hn Z hz hp hsize E z hz' h a P heq hx
  obtain ⟨F,hF,hi,hc⟩ := Digits.reps E (eval l a)
  rw [← hc]
  refine hN n hn Z hz hp hsize _ F (fun x j => x j/z j)
    (fun x hh => h x (hF hh)) P heq (eval l a) (act l a)
    (fun v => act l a (tupleValVec z + v)) hi (fun x hh => hx x (hF hh)) ?_
  intro x hh v
  apply with_scale _ _ _ _ _ (fun j => (hz' j).ne')
  intro j h0
  have hnz := (h x (hF hh) j).1
  simp [h0] at hnz


/-- The entropy version for arbitrary finite laws. No upper bound on
the size of the original support is needed. -/
theorem monomial_entropy (gp : CommonPrimeSupportGeneralPosition)
    (l : List ℕ) (t J : ℕ) {θ ζ : ℝ} (ht : 0 ≤ θ) (hzeta : 0 < ζ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
      ∀ (μ : FinDist (Vec t)) (z : Vec t), (∀ j, 0 < z j) →
      (∀ x ∈ μ.supp, ∀ j, mulOverlap Z n θ (x j/z j)) →
      ∀ (a : Powers t l) (P : Data l → Prop), Equations l P →
      (∀ x ∈ μ.supp, P (eval l a x)) →
      entropy (μ.map (eval l a)) ≤ (2*t*θ+ζ)*Real.logb 2 n := by
  obtain ⟨N,hN⟩ := monomial_count gp l t J ht hzeta
  refine ⟨N+1,?_⟩
  intro n hn Z hz hp hsize μ z hz' h a P heq hx
  have hc := hN n (by omega) Z hz hp hsize μ.supp z hz' h a P heq hx
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr (card_pos.mpr (μ.supp_nonempty.image (eval l a)))) hc
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn0] at hl
  exact (entropy_le_log2_card _).trans hl

end
end Erdos52.Record
end SourceMonomialRecords

/- Erdos52/RecordFibers.lean -/
section SourceRecordFibers
/-! Terminal fiber count for the simultaneous-congruence argument.
Once the unanchored ratio classes contain at least two entries each,
at most floor(t/2) free coordinates remain. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Record
open Erdos52.Path
noncomputable section

variable {t N : ℕ} {E : Finset (Vec t)} {l : List ℕ} {a : Powers t l}

/-- An index outside an unanchored class has its value determined by the
record. Members of a class have their ratios to a representative determined.
These are hypotheses on the rows in E. -/
structure Terminal (E : Finset (Vec t)) (a : Powers t l) where
  reps : Finset (Fin t)
  group : Fin t → Option (Fin t)
  covers : ∀ i j, group i = some j → j ∈ reps
  several : ∀ j ∈ reps, 2 ≤ (univ.filter fun i => group i = some j).card
  nonzero : ∀ x ∈ E, ∀ j ∈ reps, x j ≠ 0
  known : ∀ x ∈ E, ∀ y ∈ E, eval l a x = eval l a y →
    ∀ i, group i = none → x i = y i
  ratio : ∀ x ∈ E, ∀ y ∈ E, eval l a x = eval l a y →
    ∀ i j, group i = some j → x i / x j = y i / y j

namespace Terminal
variable (h : Terminal E a)

theorem few : h.reps.card ≤ t/2 := by
  have hs : h.reps.card*2 ≤ t := by
    calc
      _ = ∑ _j ∈ h.reps, 2 := by simp
      _ ≤ ∑ j ∈ h.reps, (univ.filter fun i => h.group i = some j).card :=
        sum_le_sum h.several
      _ = ∑ j ∈ h.reps.image some, (univ.filter fun i => h.group i = j).card := by
        rw [sum_image (fun _ _ _ _ e => Option.some.inj e)]
      _ ≤ t := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact (card_filter_le _ _).trans (by simp)
  omega

lemma recover {x y : Vec t} (hx : x ∈ E) (hy : y ∈ E) (he : eval l a x = eval l a y)
    (hf : ∀ j ∈ h.reps, x j = y j) : x = y := by
  funext i
  cases hi : h.group i with
  | none => exact h.known x hx y hy he i hi
  | some j =>
    have hj := h.covers i j hi
    have hr := h.ratio x hx y hy he i j hi
    rw [← hf j hj] at hr
    exact (div_left_inj' (h.nonzero x hx j hj)).mp hr

include h in
theorem rows (hn : 1 ≤ N) (hc : ∀ j, (E.image fun x => x j).card ≤ N) :
    E.card ≤ (E.image (eval l a)).card * N^(t/2) := by
  let S := Fintype.piFinset (fun j : h.reps => E.image fun x => x j.val)
  let pack := fun x : Vec t => (eval l a x,fun j : h.reps => x j.val)
  have hi : Set.InjOn pack (↑E : Set (Vec t)) := by
    intro x hx y hy he
    exact h.recover hx hy (Prod.mk.inj he).1
      (fun j hj => congrFun (Prod.mk.inj he).2 ⟨j,hj⟩)
  have hsub : E.image pack ⊆ E.image (eval l a) ×ˢ S := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,Fintype.mem_piFinset.mpr
      (fun j => mem_image_of_mem (fun x : Vec t => x j.val) hx)⟩
  have hS : S.card ≤ N^(t/2) := by
    rw [show S.card = _ from Fintype.card_piFinset _]
    have h1 := prod_le_prod₀ (s := (univ : Finset h.reps))
      (fun _ _ => Nat.zero_le _) (fun j _ => hc j.val)
    rw [prod_const,card_univ,Fintype.card_coe] at h1
    exact h1.trans (Nat.pow_le_pow_right hn h.few)
  have ht := card_le_card hsub
  rw [card_product,card_image_of_injOn hi] at ht
  exact ht.trans (Nat.mul_le_mul_left _ hS)

end Terminal

/-- A fixed positive retention fraction is enough. No dependence on the
sizes of the later blocks appears in the coefficient of θ. -/
theorem retained_rows (gp : CommonPrimeSupportGeneralPosition)
    (l : List ℕ) (t J : ℕ) {θ ζ ρ : ℝ} (ht : 0 ≤ θ) (hzeta : 0 < ζ) (hr : 0 < ρ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
      ∀ (N : ℕ), 1 ≤ N → ∀ (F E : Finset (Vec t)), E ⊆ F → ρ*F.card ≤ (E.card:ℝ) →
      (∀ j, (F.image fun x => x j).card ≤ N) →
      ∀ z : Vec t, (∀ j, 0 < z j) → (∀ x ∈ F, ∀ j, mulOverlap Z n θ (x j/z j)) →
      ∀ (a : Powers t l) (P : Data l → Prop), Equations l P →
      (∀ x ∈ E, P (eval l a x)) → Terminal E a →
      (F.card:ℝ) ≤ (N:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+ζ) := by
  obtain ⟨M,hM⟩ := monomial_count gp l t J ht (show 0 < ζ/2 by positivity)
  obtain ⟨M',hM'⟩ := Parameters.eventually_large (by positivity : 0 ≤ ρ⁻¹)
    (show 0 < ζ/2 by positivity)
  refine ⟨M+M'+1,?_⟩
  intro n hn Z hz hp hsize N hN F E hs hl hc z hz' hm a P heq hx h
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv := hM n (by omega) Z hz hp hsize E z hz' (fun _ hi => hm _ (hs hi)) a P heq hx
  have hrows := h.rows hN (fun j => (card_le_card (image_mono _ hs)).trans (hc j))
  have hh : ρ*F.card ≤ (n:ℝ)^(2*t*θ+ζ/2)*(N:ℝ)^(t/2) := by
    apply hl.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (N:ℝ)^(t/2)))
    exact_mod_cast hrows
  rw [← le_inv_mul_iff₀ hr] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right (hM' n (by omega)) (by positivity)).trans
  conv_rhs => rw [show 2*t*θ+ζ = ζ/2+(2*t*θ+ζ/2) by ring, Real.rpow_add hn0]
  exact le_of_eq (by ring)

end
end Erdos52.Record
end SourceRecordFibers

/- Erdos52/RatioClasses.lean -/
section SourceRatioClasses
/-! A rational subspace tracks differences of valuation columns. Equality
of two coordinate functionals on that space means that their ratio is
constant on each record fiber. The extra coordinate none has value one. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

abbrev Space (t : ℕ) := Submodule ℚ (Vec t)
abbrev Col (t : ℕ) := Option (Fin t)
variable {t r : ℕ} {S : Space t}

def Pos (x : Vec t) := ∀ i, 0 < x i

def col (x : Vec t) : Col t → ℚ
  | none => 1
  | some j => x j

def proj (v : Vec t) : Col t → ℚ
  | none => 0
  | some j => v j

def orders (x : Vec t) (p : ℕ) : Vec t := fun j => (valVec (x j) p : ℚ)

lemma col_pos {x : Vec t} (h : Pos x) (i : Col t) : 0 < col x i := by
  cases i with
  | none => exact one_pos
  | some j => exact h j

lemma proj_orders (x y : Vec t) (u : Col t) (p : ℕ) :
    proj (orders x p - orders y p) u =
      ((valVec (col x u) p - valVec (col y u) p : ℤ) : ℚ) := by
  cases u <;> simp [col,proj,orders]

structure Frame (S : Space t) (r : ℕ) where
  slot : Col t → Fin r
  rep : Fin r → Col t
  right : ∀ j, slot (rep j) = j
  same : ∀ i j, slot i = slot j ↔ ∀ v ∈ S, proj v i = proj v j

lemma exists_frame (S : Space t) : ∃ r, Nonempty (Frame S r) := by
  let f := fun i : Col t => fun v : S => proj v.val i
  let A := univ.image f
  let g : Col t → A := fun i => ⟨f i,mem_image_of_mem _ (mem_univ _)⟩
  have hs : Function.Surjective g := by
    rintro ⟨v,hv⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨i,rfl⟩
  obtain ⟨h,hh⟩ := hs.hasRightInverse
  refine ⟨A.card,⟨⟨fun i => A.equivFin (g i),fun j => h (A.equivFin.symm j),?_,?_⟩⟩⟩
  · intro j
    rw [hh _,Equiv.apply_symm_apply]
  · intro i j
    rw [Equiv.apply_eq_iff_eq]
    constructor
    · intro e v hv
      exact congrFun (congrArg Subtype.val e) ⟨v,hv⟩
    · intro he
      exact Subtype.ext (funext fun v => he v.val v.property)

namespace Frame
variable (D : Frame S r)

def Lone (i : Fin t) := ∀ u, D.slot u = D.slot (some i) → u = some i

lemma relative {x y : Vec t} (hx : Pos x) (hy : Pos y)
    (hc : ∀ p, orders x p - orders y p ∈ S)
    {i j : Col t} (he : D.slot i = D.slot j) :
    col x i / col x j = col y i / col y j := by
  apply eq_of_valVec_eq_pos (div_pos (col_pos hx i) (col_pos hx j))
    (div_pos (col_pos hy i) (col_pos hy j))
  rw [valVec_div (col_pos hx i).ne' (col_pos hx j).ne',
    valVec_div (col_pos hy i).ne' (col_pos hy j).ne']
  ext p
  have hp := (D.same i j).mp he _ (hc p)
  rw [proj_orders,proj_orders] at hp
  simp only [Finsupp.sub_apply]
  have hv := Int.cast_injective (α := ℚ) hp
  omega

def cluster (i : Fin t) : Option (Fin t) :=
  if D.slot (some i) = D.slot none then none else D.rep (D.slot (some i))

lemma cluster_slot (i : Fin t) : D.slot (D.cluster i) = D.slot (some i) := by
  unfold cluster
  split
  · next h => exact h.symm
  · exact D.right _

lemma multiple (h : ¬ ∃ i, D.Lone i) (j : Fin t)
    (hj : ∃ i, D.cluster i = some j) :
    2 ≤ (univ.filter fun i => D.cluster i = some j).card := by
  obtain ⟨i,hi⟩ := hj
  have hn : D.slot none ≠ D.slot (some i) := by
    intro he
    simp [cluster,he.symm] at hi
  have hh : ¬D.Lone i := fun hl => h ⟨i,hl⟩
  unfold Lone at hh
  push Not at hh
  obtain ⟨u,hu,hne⟩ := hh
  cases u with
  | none => exact (hn hu).elim
  | some k =>
    have hki : k ≠ i := fun e => hne (by rw [e])
    have he : D.cluster k = D.cluster i := by unfold cluster; rw [hu]
    have hsub : ({k,i} : Finset (Fin t)) ⊆ univ.filter (fun i => D.cluster i = some j) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,he.trans hi⟩
      · exact mem_filter.mpr ⟨mem_univ _,hi⟩
    simpa [hki] using card_le_card hsub

def terminal {l : List ℕ} {a : Powers t l} {E : Finset (Vec t)}
    (h : ¬ ∃ i, D.Lone i) (hp : ∀ x ∈ E, Pos x)
    (hc : ∀ x ∈ E, ∀ y ∈ E, eval l a x = eval l a y →
      ∀ p, orders x p - orders y p ∈ S) : Terminal E a where
  reps := univ.filter fun j => ∃ i, D.cluster i = some j
  group := D.cluster
  covers i _ he := mem_filter.mpr ⟨mem_univ _,i,he⟩
  several j hj := D.multiple h j (mem_filter.mp hj).2
  nonzero x hx j _ := (hp x hx j).ne'
  known x hx y hy he i hi := by
    have hslot := D.cluster_slot i
    rw [hi] at hslot
    simpa [col] using D.relative (hp x hx) (hp y hy) (hc x hx y hy he) hslot.symm
  ratio x hx y hy he i j hi := by
    have hslot := D.cluster_slot i
    rw [hi] at hslot
    exact D.relative (hp x hx) (hp y hy) (hc x hx y hy he) hslot.symm

end Frame
end
end Erdos52.Congruence
end SourceRatioClasses

/- Erdos52/TestColumn.lean -/
section SourceTestColumn
/-! The coefficient of a singleton column survives grouping, including
when coefficients of all the other columns cancel. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path
noncomputable section

variable {t r : ℕ} {S : Space t}

def expression (a : Col t → ℚ) (x : Vec t) := ∑ i, a i * col x i

def Success (p : ℕ) (d : ℤ) (a : Col t → ℚ) (x : Vec t) :=
  (∀ i, LocalUnit p (x i)) ∧ Precise p d (expression a x)

def normalized (x b : Vec t) : Vec t := fun j => x j / b j

lemma col_normalized (x b : Vec t) (i : Col t) :
    col (normalized x b) i = col x i / col b i := by
  cases i <;> simp [col,normalized]

namespace Frame
variable (D : Frame S r)

def matrix (X : Fin r → Vec t) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => col (X i) (D.rep j)

def compressed (a : Col t → ℚ) (b : Vec t) (j : Fin r) :=
  ∑ i ∈ univ.filter (fun i => D.slot i = j), a i * (col b i / col b (D.rep j))

lemma expand (a : Col t → ℚ) {b x : Vec t} (hb : Pos b) (hx : Pos x)
    (h : ∀ p, orders x p - orders b p ∈ S) :
    (∑ j, D.compressed a b j * col x (D.rep j)) = expression a x := by
  unfold expression
  rw [← sum_fiberwise univ D.slot]
  apply sum_congr rfl
  intro j _
  rw [compressed,sum_mul]
  apply sum_congr rfl
  intro i hi
  have he := D.relative hx hb h (show D.slot i = D.slot (D.rep j) from
    (mem_filter.mp hi).2.trans (D.right j).symm)
  rw [← he,mul_assoc,div_mul_cancel₀ _ (col_pos hx _).ne']

lemma singleton_coeff {i : Fin t} (hl : D.Lone i) (a : Col t → ℚ)
    {b : Vec t} (hb : Pos b) : D.compressed a b (D.slot (some i)) = a (some i) := by
  have he : univ.filter (fun j => D.slot j = D.slot (some i)) = {some i} := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨hl j,fun h => by rw [h]⟩
  rw [compressed,he,sum_singleton,hl _ (D.right _),div_self (col_pos hb _).ne',mul_one]

theorem simultaneous {i : Fin t} (hl : D.Lone i) {p : ℕ} (hp : p.Prime) {d : ℤ}
    {a : Col t → ℚ} (ha : LocalUnit p (a (some i)))
    {b : Vec t} (hb : Pos b) (X : Fin r → Vec t)
    (hx : ∀ j, Pos (X j)) (hf : ∀ j q, orders (X j) q - orders b q ∈ S)
    (hs : ∀ j, Success p d a (X j)) :
    Cancels p d (D.matrix (fun j => normalized (X j) b)) := by
  have hu (j k : Fin r) : LocalUnit p (D.matrix X j k) := by
    change LocalUnit p (col (X j) (D.rep k))
    cases D.rep k with
    | none => exact LocalUnit.one _
    | some v => exact (hs j).1 v
  have ht (j : Fin r) : Precise p d (∑ k, D.compressed a b k * D.matrix X j k) := by
    change Precise p d (∑ k, D.compressed a b k * col (X j) (D.rep k))
    rw [D.expand a hb (hx j) (hf j)]
    exact (hs j).2
  have hd := replace_column hp (D.matrix X) (D.slot (some i)) (D.compressed a b)
    (by rwa [D.singleton_coeff hl a hb]) (fun j k _ => hu j k) ht
  have he : D.matrix (fun j => normalized (X j) b) =
      Matrix.of (fun j k => D.matrix X j k / col b (D.rep k)) := by
    ext j k
    exact col_normalized (X j) b (D.rep k)
  rw [he]
  exact cancel_divide hp _ _ (fun _ => (col_pos hb _).ne') hu hd

end Frame

lemma signs_unit {c : ℚ} (p : ℕ) (h : c = 1 ∨ c = -1) : LocalUnit p c := by
  rcases h with rfl|rfl
  · exact LocalUnit.one p
  · exact ⟨by norm_num,by rw [padicValRat.neg,padicValRat.one]⟩

end
end Erdos52.Congruence
end SourceTestColumn

/- Erdos52/Specialization.lean -/
section SourceSpecialization
/-! Specialization to a single sample. For product laws, a nonzero
coefficient tensor vanishing with probability b forces a nonzero
one-block linear combination vanishing with probability at least b/m.
The feature functions may in particular be Laurent monomials. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Specialize
noncomputable section

variable {Ω A : Type} [Fintype Ω] [Fintype A] {m : ℕ}

def cons {X : Type} (x : X) (v : Fin m → X) : Fin (m+1) → X := Fin.cons x v

lemma expand {X R : Type} [Fintype X] [AddCommMonoid R] (f : (Fin (m+1) → X) → R) :
    ∑ v, f v = ∑ x, ∑ u : Fin m → X, f (cons x u) := by
  rw [← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ => X)) _ _ (fun _ => rfl)

def block (f : A → Ω → ℚ) (g : (Fin m → A) → ℚ) (u : Fin m → Ω) :=
  ∑ v, g v * ∏ i, f (v i) (u i)

def line (f : A → Ω → ℚ) (c : A → ℚ) (x : Ω) := ∑ a, c a*f a x

def row (g : (Fin (m+1) → A) → ℚ) (a : A) (v : Fin m → A) := g (cons a v)

omit [Fintype Ω] in
lemma slice (f : A → Ω → ℚ) (g : (Fin (m+1) → A) → ℚ) (x : Ω) (u : Fin m → Ω) :
    block f g (cons x u) = line f (fun a => block f (row g a) u) x := by
  unfold block line
  rw [expand]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  apply sum_congr rfl
  intro v _
  rw [Fin.prod_univ_succ]
  simp only [row,cons,Fin.cons_zero,Fin.cons_succ]
  ring

def mass (w : Ω → ℝ) (u : Fin m → Ω) := ∏ i, w (u i)

omit [Fintype Ω] in
lemma mass_cons (w : Ω → ℝ) (x : Ω) (u : Fin m → Ω) :
    mass w (cons x u) = w x * mass w u := by
  simp [mass,Fin.prod_univ_succ,cons]

lemma total (w : Ω → ℝ) (hw : ∑ x, w x = 1) (m : ℕ) :
    (∑ u : Fin m → Ω, mass w u) = 1 := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    rw [expand]
    simp_rw [mass_cons,← mul_sum,ih,mul_one]
    exact hw

def zeroMass (w : Ω → ℝ) (f : A → Ω → ℚ) (g : (Fin m → A) → ℚ) :=
  ∑ u, if block f g u = 0 then mass w u else 0

def lineMass (w : Ω → ℝ) (f : A → Ω → ℚ) (c : A → ℚ) :=
  ∑ x, if line f c x = 0 then w x else 0

lemma zeroStep (w : Ω → ℝ) (f : A → Ω → ℚ) (g : (Fin (m+1) → A) → ℚ) :
    zeroMass w f g =
    ∑ u : Fin m → Ω, mass w u * lineMass w f (fun a => block f (row g a) u) := by
  unfold zeroMass
  rw [expand,sum_comm]
  apply sum_congr rfl
  intro u _
  rw [lineMass,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [slice,mass_cons]
  split <;> simp [mul_comm]

lemma row_nonzero {g : (Fin (m+1) → A) → ℚ} (hg : g ≠ 0) : ∃ a, row g a ≠ 0 := by
  by_contra! h
  apply hg
  funext v
  have hh := congrFun (h (v 0)) (Fin.tail v)
  simpa [row,cons,Fin.cons_self_tail] using hh

theorem specialize {w : Ω → ℝ} (hw : ∑ x, w x = 1) (hn : ∀ x, 0 ≤ w x)
    (f : A → Ω → ℚ) (g : (Fin m → A) → ℚ) (hg : g ≠ 0) (hm : 0 < m) :
    ∃ c : A → ℚ, c ≠ 0 ∧ zeroMass w f g ≤ (m:ℝ)*lineMass w f c := by
  obtain ⟨a⟩ : Nonempty A := by
    by_contra hemp
    apply hg
    funext v
    exact (hemp ⟨v ⟨0,hm⟩⟩).elim
  have hwit : ∃ c : A → ℚ, c ≠ 0 := ⟨fun _ => 1,fun h => one_ne_zero (congrFun h a)⟩
  let Z := fun c : A → ℚ => univ.filter fun x => line f c x = 0
  let S := univ.powerset.filter fun V : Finset Ω => ∃ c, c ≠ 0 ∧ Z c = V
  obtain ⟨c,hc⟩ := hwit
  have hz : ∀ c, c ≠ 0 → Z c ∈ S :=
    fun c h => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),c,h,rfl⟩
  obtain ⟨V,hV,hmax⟩ := S.exists_max_image (fun V => ∑ x ∈ V, w x) ⟨_,hz c hc⟩
  obtain ⟨d,hd,rfl⟩ := (mem_filter.mp hV).2
  have hu (c : A → ℚ) (hc : c ≠ 0) : lineMass w f c ≤ lineMass w f d := by
    simpa only [Z,sum_filter,lineMass] using hmax _ (hz c hc)
  have hd0 : 0 ≤ lineMass w f d := sum_nonneg (fun x _ => by split <;> [exact hn x; exact le_rfl])
  refine ⟨d,hd,?_⟩
  clear hm
  induction m with
  | zero =>
    have h0 : g default ≠ 0 := fun h => hg (funext fun v => by rwa [Subsingleton.elim v default])
    simp [zeroMass,block,h0]
  | succ m ih =>
    obtain ⟨a,ha⟩ := row_nonzero hg
    have hpoint (u : Fin m → Ω) :
        mass w u * lineMass w f (fun j => block f (row g j) u) ≤
        (if block f (row g a) u = 0 then mass w u else 0) + mass w u * lineMass w f d := by
      have hm : 0 ≤ mass w u := prod_nonneg fun _ _ => hn _
      split
      · have h1 : lineMass w f (fun j => block f (row g j) u) ≤ 1 := by
          apply le_trans _ hw.le
          apply sum_le_sum
          intro x _
          split <;> [exact le_rfl;exact hn x]
        exact (mul_le_of_le_one_right hm h1).trans (le_add_of_nonneg_right (mul_nonneg hm hd0))
      · next h =>
        rw [zero_add]
        exact mul_le_mul_of_nonneg_left (hu _ (fun h0 => h (congrFun h0 a))) hm
    have hs := sum_le_sum (s := univ) (fun u _ => hpoint u)
    rw [← zeroStep,sum_add_distrib,← sum_mul,total w hw,one_mul] at hs
    have hi := ih (row g a) ha
    unfold zeroMass at hi
    push_cast
    linarith

end
end Erdos52.Specialize
end SourceSpecialization

/- Erdos52/SimultaneousMass.lean -/
section SourceSimultaneousMass
/-! A lower bound for the probability of simultaneous success, for
arbitrary weights on the places and independent samples from a finite law. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Specialize
noncomputable section

variable {A B : Type}

structure Weights (A : Type) where
  support : Finset A
  w : A → ℝ
  nonneg : ∀ i ∈ support, 0 ≤ w i
  total : ∑ i ∈ support, w i = 1

namespace Weights
variable (μ : Weights A)

def prob (P : A → Prop) := ∑ x ∈ μ.support, if P x then μ.w x else 0

lemma mono {P Q : A → Prop} (h : ∀ x ∈ μ.support, P x → Q x) :
    μ.prob P ≤ μ.prob Q := by
  apply sum_le_sum
  intro x hx
  by_cases hp : P x
  · rw [ite_eq_left hp,ite_eq_left (h x hx hp)]
  · rw [ite_eq_right hp]
    split <;> [exact μ.nonneg x hx;exact le_rfl]

lemma le_one (P : A → Prop) : μ.prob P ≤ 1 := by
  apply le_trans _ μ.total.le
  apply sum_le_sum
  intro x hx
  split <;> [exact le_rfl;exact μ.nonneg x hx]

lemma nonneg_prob (P : A → Prop) : 0 ≤ μ.prob P := by
  apply sum_nonneg
  intro x hx
  split <;> [exact μ.nonneg x hx;exact le_rfl]

lemma average_swap (ν : Weights B) (R : A → B → Prop) :
    ∑ i ∈ μ.support, μ.w i * ν.prob (R i) =
    ∑ j ∈ ν.support, ν.w j * μ.prob (fun i => R i j) := by
  simp only [prob,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  by_cases h : R i j <;> simp [h,mul_comm]

lemma threshold {f : A → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, f i ≤ 1)
    (h : c ≤ ∑ i ∈ μ.support, μ.w i*f i) :
    c/2 ≤ μ.prob (fun i => c/2 ≤ f i) := by
  have h1 : (∑ i ∈ μ.support, μ.w i*f i) ≤
      ∑ i ∈ μ.support, (μ.w i*(c/2) + if c/2 ≤ f i then μ.w i else 0) := by
    apply sum_le_sum
    intro i hi
    have hw := μ.nonneg i hi
    split
    · exact (mul_le_of_le_one_right hw (hf i)).trans (le_add_of_nonneg_left (by positivity))
    · next hh =>
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (not_le.mp hh).le hw
  rw [sum_add_distrib,← sum_mul,μ.total,one_mul] at h1
  unfold prob
  linarith

lemma power_lower {f : A → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, f i ≤ 1)
    (h0 : ∀ i, 0 ≤ f i) (h : c ≤ ∑ i ∈ μ.support, μ.w i*f i) (r : ℕ) :
    (c/2)^(r+1) ≤ ∑ i ∈ μ.support, μ.w i*f i^r := by
  have ht := μ.threshold hc hf h
  rw [pow_succ']
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (c/2)^r)).trans
  rw [prob,sum_mul]
  apply sum_le_sum
  intro i hi
  have hw := μ.nonneg i hi
  by_cases hh : c/2 ≤ f i
  · rw [ite_eq_left hh]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) hw
  · rw [ite_eq_right hh,zero_mul]
    exact mul_nonneg hw (pow_nonneg (h0 i) _)

end Weights

variable [Fintype A] {w : A → ℝ} (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i)
include hw hn

def law (w : A → ℝ) (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i) : Weights A where
  support := univ
  w := w
  nonneg i _ := hn i
  total := hw

def batch (w : A → ℝ) (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i) (r : ℕ) :
    Weights (Fin r → A) :=
  law (mass w) (Specialize.total w hw r) (fun _ => prod_nonneg (fun _ _ => hn _))

lemma independent (P : A → Prop) (r : ℕ) :
    (batch w hw hn r).prob (fun u => ∀ j, P (u j)) = (law w hw hn |>.prob P)^r := by
  let f := fun (_ : Fin r) (x : A) => if P x then w x else 0
  have hs := Fintype.prod_sum f
  have he : ∏ i, ∑ j, f i j = (law w hw hn |>.prob P)^r := by
    simp only [f,prod_const,card_univ,Fintype.card_fin]; rfl
  rw [← he,hs]
  apply sum_congr rfl
  intro u _
  split
  · next h =>
    change (∏ j, w (u j)) = _
    exact prod_congr rfl fun j _ => (ite_eq_left (h j)).symm
  · next h =>
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact (prod_eq_zero (mem_univ j) (show f j (u j) = 0 from ite_eq_right hj)).symm

theorem batch_success (ν : Weights B) (R : A → B → Prop) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, c ≤ ν.prob (R i)) (r : ℕ) :
    (c/2)^(r+1)/2 ≤ (batch w hw hn r).prob
      (fun u => (c/2)^(r+1)/2 ≤ ν.prob (fun p => ∀ j, R (u j) p)) := by
  let μ := law w hw hn
  let f := fun p => μ.prob (fun i => R i p)
  have hm : c ≤ ∑ p ∈ ν.support, ν.w p*f p := by
    unfold f
    rw [← μ.average_swap ν R]
    calc
      c = ∑ i ∈ μ.support, μ.w i*c := by rw [← sum_mul,μ.total,one_mul]
      _ ≤ _ := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i) (μ.nonneg i hi))
  have hp := ν.power_lower hc (fun p => μ.le_one _) (fun p => μ.nonneg_prob _) hm r
  apply Weights.threshold _ (by positivity) (fun _ => ν.le_one _)
  rw [Weights.average_swap (batch w hw hn r) ν (fun u p => ∀ j, R (u j) p)]
  apply hp.trans
  apply le_of_eq
  refine sum_congr rfl fun p _ => ?_
  rw [independent hw hn (fun i => R i p) r]

end
end Erdos52.Congruence
end SourceSimultaneousMass

/- Erdos52/LogDirections.lean -/
section SourceLogDirections
/-! Keep rational subspaces of directions, so there is no choice of
a lattice basis at intermediate stages. Each new exponent cuts out a
strictly smaller subspace. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

abbrev Exponent (t : ℕ) := Fin t → ℤ

variable {t m : ℕ} {S : Space t} {x y : Vec t}

def form (a : Exponent t) (v : Vec t) : ℚ := ∑ i, (a i:ℚ)*v i

def cut (S : Space t) (a : Exponent t) : Space t where
  carrier := {v | v ∈ S ∧ form a v = 0}
  zero_mem' := ⟨S.zero_mem,by simp [form]⟩
  add_mem' := by
    rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    refine ⟨S.add_mem hv hw,?_⟩
    rw [show form a (v+w) = form a v + form a w by simp [form,mul_add,sum_add_distrib],hv',hw',zero_add]
  smul_mem' := by
    rintro c v ⟨hv,hv'⟩
    refine ⟨S.smul_mem c hv,?_⟩
    have h : form a (c • v) = c*form a v := by
      unfold form
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
    rw [h,hv',mul_zero]

def New (S : Space t) (a : Exponent t) := ∃ v ∈ S, form a v ≠ 0

def Separate (S : Space t) (a : Fin m → Exponent t) :=
  ∀ i j, i ≠ j → New S (a i - a j)

theorem cut_rank {a : Exponent t} (h : New S a) :
    Module.finrank ℚ (cut S a) < Module.finrank ℚ S := by
  apply Submodule.finrank_lt_finrank_of_lt
  obtain ⟨v,hv,hne⟩ := h
  exact ⟨fun _ h => h.1,fun he => hne (he hv).2⟩

lemma mono_ne (hx : Pos x) (a : Exponent t) : monomial a x ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx i).ne'

lemma mono_sub (hx : Pos x) (a b : Exponent t) :
    monomial (a-b) x = monomial a x / monomial b x := by
  unfold monomial
  rw [← prod_div_distrib]
  exact prod_congr rfl fun i _ => zpow_sub₀ (hx i).ne' _ _

lemma mono_div (a : Exponent t) (x y : Vec t) :
    monomial a (normalized x y) = monomial a x / monomial a y := by
  simp only [monomial,normalized,div_zpow,prod_div_distrib]

lemma orders_div (hx : Pos x) (hy : Pos y) (p : ℕ) :
    orders (normalized x y) p = orders x p - orders y p := by
  funext i
  simp [orders,normalized,valVec_div (hx i).ne' (hy i).ne']

lemma read_form (hx : Pos x) (a : Exponent t) (p : ℕ) :
    (valVec (monomial a x) p : ℚ) = form a (orders x p) := by
  rw [valuation_monomial a x (fun i => (hx i).ne')]
  simp [linear,tupleValVec,form,orders]

lemma cut_mem {a : Exponent t} (hx : Pos x) (hy : Pos y)
    (h : monomial a x = monomial a y) {p : ℕ} (hv : orders x p - orders y p ∈ S) :
    orders x p - orders y p ∈ cut S a := by
  refine ⟨hv,?_⟩
  have hp : Pos (normalized x y) := fun i => div_pos (hx i) (hy i)
  rw [← orders_div hx hy,← read_form hp,mono_div,h,div_self (mono_ne hy _),valVec_one]
  simp

structure Moduli where
  places : Finset ℕ
  prime : ∀ p ∈ places, Nat.Prime p
  some_place : places.Nonempty
  digits : ℕ → ℕ
  positive : ∀ p ∈ places, 0 < digits p

namespace Moduli
variable (P : Moduli)

def wt (p : ℕ) := (P.digits p:ℝ) * Real.logb 2 p
def total := ∑ p ∈ P.places, P.wt p

lemma wt_pos (p : ℕ) (hp : p ∈ P.places) : 0 < P.wt p :=
  mul_pos (Nat.cast_pos.mpr (P.positive p hp)) (Real.logb_pos (by norm_num)
    (by exact_mod_cast (P.prime _ hp).one_lt))

lemma total_pos : 0 < P.total := sum_pos (fun p hp => P.wt_pos p hp) P.some_place

def measure : Weights ℕ where
  support := P.places
  w p := P.wt p / P.total
  nonneg p hp := (div_pos (P.wt_pos p hp) P.total_pos).le
  total := by rw [← sum_div];exact div_self P.total_pos.ne'

def size (x : ℚ) := ∑ p ∈ P.places, |(valVec x p : ℝ)| * Real.logb 2 p

def Bounded (C : ℝ) (x : Vec t) :=
  Pos x ∧ (∀ p, p ∉ P.places → orders x p = 0) ∧ ∀ i, P.size (x i) ≤ C*P.total

lemma relative_size (hx : Pos x) (hy : Pos y) (i : Fin t) :
    P.size (normalized x y i) ≤ P.size (x i) + P.size (y i) := by
  unfold size
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [normalized,valVec_div (hx i).ne' (hy i).ne',Finsupp.sub_apply,Int.cast_sub,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _)
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast (P.prime p hp).one_lt.le))

lemma bounded_div {C : ℝ} (hx : P.Bounded C x) (hy : P.Bounded C y) :
    P.Bounded (C+C) (normalized x y) := by
  refine ⟨fun i => div_pos (hx.1 i) (hy.1 i),?_,?_⟩
  · intro p hp
    rw [orders_div hx.1 hy.1,hx.2.1 p hp,hy.2.1 p hp,sub_self]
  · intro i
    rw [add_mul]
    exact (P.relative_size hx.1 hy.1 i).trans (add_le_add (hx.2.2 i) (hy.2.2 i))

def score (a : Col t → ℚ) (x : Vec t) :=
  P.measure.prob (fun p => Success p (P.digits p) a x)

end Moduli
end
end Erdos52.Congruence
end SourceLogDirections

/- Erdos52/DeterminantEscape.lean -/
section SourceDeterminantEscape
/-! Interface to the geometric cancellation argument. The interface asks
only for non-containment in general position on a determinant locus. It
does not involve popularity, the test coefficients, or cardinality estimates.
The polynomial coefficients may depend on the moduli. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record Erdos52.Specialize
noncomputable section

variable {t r m : ℕ} {S : Space t} {c C : ℝ}

def features (a : Fin m → Exponent t) (j : Fin m) (x : Vec t) := monomial (a j) x

def Locus (D : Frame S r) (P : Moduli) (C b : ℝ) (X : Fin r → Vec t) :=
  (∀ j, P.Bounded C (X j)) ∧ (∀ j p, orders (X j) p ∈ S) ∧
    b ≤ P.measure.prob (fun p => Cancels p (P.digits p) (D.matrix X))

def Vanishes (D : Frame S r) (C b : ℝ) (a : Fin m → Exponent t) : Prop :=
  ∀ P : Moduli, ∃ G : (Fin r → Fin m) → ℚ, G ≠ 0 ∧
    ∀ X, Locus D P C b X → block (features a) G X = 0

/-- The remaining determinant case of arithmetic cancellation on a torus.
Every coordinate functional in a frame is distinct on S. This condition
rules out a determinant which vanishes identically on that torus. -/
def DeterminantEscape : Prop :=
  ∀ (t r : ℕ) (S : Space t) (D : Frame S r), (∃ i, D.Lone i) →
    ∀ C b : ℝ, 0 < C → 0 < b →
      ∃ m : ℕ, ∃ a : Fin m → Exponent t, Separate S a ∧ Vanishes D C b a

def Signed (u : Col t → ℚ) := ∀ j, u (some j) = 1 ∨ u (some j) = -1

def Inputs (P : Moduli) (C c : ℝ) (u : Col t → ℚ) (F : Finset (Vec t)) :=
  ∀ x ∈ F, P.Bounded C x ∧ c ≤ P.score u x

def batchRate (c : ℝ) (r : ℕ) := (c/2)^(r+1)/2

lemma rate_pos (hc : 0 < c) (r : ℕ) : 0 < batchRate c r := by
  unfold batchRate
  positivity

variable {P : Moduli} {u : Col t → ℚ} {E : Finset (Vec t)}

theorem batch_relation (D : Frame S r) {i : Fin t} (hi : D.Lone i)
    (hs : Signed u) (hc : 0 < c) (hE : Inputs P C c u E)
    (hco : ∀ x ∈ E, ∀ y ∈ E, ∀ p, orders x p - orders y p ∈ S)
    {b : Vec t} (hb : b ∈ E)
    {a : Fin m → Exponent t} (hv : Vanishes D (C+C) (batchRate c r) a)
    {w : E → ℝ} (hw : ∑ j, w j = 1) (hn : ∀ j, 0 ≤ w j) :
    ∃ G : (Fin r → Fin m) → ℚ, G ≠ 0 ∧ batchRate c r ≤
      zeroMass w (fun j x => features a j (normalized x.val b)) G := by
  obtain ⟨G,hG,hzero⟩ := hv P
  let R := fun (x : E) p => Success p (P.digits p) u x.val
  have hmass := batch_success hw hn P.measure R hc.le (fun x => (hE _ x.property).2) r
  refine ⟨G,hG,hmass.trans ?_⟩
  apply sum_le_sum
  intro X _
  split
  case isFalse =>
    split
    · exact prod_nonneg (fun _ _ => hn _)
    · exact le_rfl
  case isTrue h =>
    apply le_of_eq
    symm
    apply ite_eq_left
    let Y := fun j => normalized (X j).val b
    apply hzero Y
    refine ⟨fun j => P.bounded_div (hE _ (X j).property).1 (hE b hb).1,?_,?_⟩
    · intro j p
      unfold Y
      rw [orders_div (hE _ (X j).property).1.1 (hE b hb).1.1]
      exact hco _ (X j).property b hb p
    · apply h.trans
      apply Weights.mono
      intro p hp hs'
      exact D.simultaneous hi (P.prime p hp) (signs_unit p (hs i)) (hE b hb).1.1
        (fun j => (X j).val) (fun j => (hE _ (X j).property).1.1)
        (fun j => hco _ (X j).property b hb) hs'

def vector (a : Fin m → Exponent t) (x : Vec t) : Vec m := fun j => monomial (a j) x

lemma clear_reference {b : Vec t} (hb : Pos b) (a : Fin m → Exponent t)
    {f : Vec m} (hf : f ≠ 0) :
    ∃ g : Vec m, g ≠ 0 ∧ ∀ x : Vec t,
      line (fun j x => features a j (normalized x b)) f x = dot g (vector a x) := by
  let g := fun j => f j / monomial (a j) b
  refine ⟨g,?_,fun x => ?_⟩
  · intro hz
    apply hf
    funext j
    exact (div_eq_zero_iff.mp (congrFun hz j)).resolve_right (mono_ne hb _)
  · refine sum_congr rfl fun j _ => ?_
    dsimp only [vector,g,features]
    rw [mono_div]
    ring

theorem positive_relation (D : Frame S r) {i : Fin t} (hi : D.Lone i)
    (hs : Signed u) (hc : 0 < c) (hE : Inputs P C c u E)
    (hco : ∀ x ∈ E, ∀ y ∈ E, ∀ p, orders x p - orders y p ∈ S)
    (hne : E.Nonempty)
    {a : Fin m → Exponent t} (hv : Vanishes D (C+C) (batchRate c r) a) :
    ∃ g : Vec m, g ≠ 0 ∧ batchRate c r / r * E.card ≤
      ((E.filter (fun x => dot g (vector a x) = 0)).card:ℝ) := by
  obtain ⟨b,hb⟩ := hne
  let w : E → ℝ := fun _ => (E.card:ℝ)⁻¹
  have hpos : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr (show E.Nonempty from ⟨b,hb⟩))
  have hsum : ∑ x, w x = 1 := by simp [w,hpos.ne']
  have hnn (x : E) : 0 ≤ w x := by unfold w; positivity
  obtain ⟨G,hG,hg⟩ := batch_relation D hi hs hc hE hco hb hv hsum hnn
  have hr : 0 < r := Fin.pos (D.slot none)
  obtain ⟨f,hf,hl⟩ := specialize hsum hnn _ G hG hr
  obtain ⟨g,hg',he⟩ := clear_reference (hE _ hb).1.1 a hf
  refine ⟨g,hg',?_⟩
  let Q := fun x => dot g (vector a x) = 0
  have heq : lineMass w (fun j (x : E) => features a j (normalized x.val b)) f =
      ((E.filter Q).card:ℝ) / E.card := by
    have hl' (x : E) :
        line (fun j (x : E) => features a j (normalized x.val b)) f x = dot g (vector a x.val) :=
      he x.val
    unfold lineMass
    simp_rw [hl']
    change (∑ x : E, if Q x.val then (E.card:ℝ)⁻¹ else 0) = _
    rw [← sum_subtype E (fun x => Iff.rfl) (fun x => if Q x then (E.card:ℝ)⁻¹ else 0),
      ← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rw [heq] at hl
  rw [← le_div_iff₀ hpos,div_le_iff₀ (Nat.cast_pos.mpr hr : (0:ℝ) < r),mul_comm]
  exact hg.trans hl

end
end Erdos52.Congruence
end SourceDeterminantEscape

/- Erdos52/CharacterCoordinates.lean -/
section SourceCharacterCoordinates
/-! The image of the integer character lattice in functions on the
direction space is finitely generated and torsion-free. A basis of this
image provides integral coordinates in both directions, without taking
roots of any of the row entries. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

variable {t d r : ℕ} {S : Space t} {x : Vec t}

def pairing (v : Vec t) : Exponent t →ₗ[ℤ] ℚ where
  toFun a := form a v
  map_add' := by
    intro a b
    simp [form,add_mul,sum_add_distrib]
  map_smul' := by
    intro c a
    simp only [form,Pi.smul_apply,smul_eq_mul,Int.cast_mul,RingHom.id_apply,zsmul_eq_mul,
      mul_assoc,mul_sum]

def restrictChars (S : Space t) : Exponent t →ₗ[ℤ] (S → ℚ) where
  toFun a v := pairing v.val a
  map_add' a b := funext fun v => (pairing v.val).map_add a b
  map_smul' c a := funext fun v => (pairing v.val).map_smul c a

structure Chart (S : Space t) (d : ℕ) where
  coord : Exponent t →ₗ[ℤ] Exponent d
  onto : Function.Surjective coord
  eq : ∀ a b, coord a = coord b ↔ ∀ v ∈ S, form a v = form b v

theorem chart_exists (S : Space t) : ∃ d, Nonempty (Chart S d) := by
  let f := restrictChars S
  let _ : Module.Finite ℤ (LinearMap.range f) := Module.Finite.range f
  obtain ⟨d,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := LinearMap.range f)
  let e := b.equivFun
  refine ⟨d,⟨⟨e.toLinearMap.comp f.rangeRestrict,?_,?_⟩⟩⟩
  · intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    obtain ⟨a,ha⟩ := (show ∃ a, f a = z.val from z.property)
    exact ⟨a,congrArg e (show f.rangeRestrict a = z from Subtype.ext ha)⟩
  · intro a a'
    change e (f.rangeRestrict a) = e (f.rangeRestrict a') ↔ _
    rw [e.injective.eq_iff]
    constructor
    · intro he v hv
      exact congrFun (congrArg Subtype.val he) ⟨v,hv⟩
    · intro h
      exact Subtype.ext (funext fun v => h v.val v.property)

def axis (j : Fin t) : Exponent t := fun i => if j = i then 1 else 0

lemma axis_eval (v : Vec t) (j : Fin t) : form (axis j) v = v j := by
  simp [axis,form,ite_mul]

lemma axis_decomposition (a : Exponent t) : ∑ j, a j • axis j = a := by
  funext i
  simp [Finset.sum_apply,axis,mul_ite]

def unitChar : Col t → Exponent t
  | none => 0
  | some j => axis j

lemma unit_form (v : Vec t) (i : Col t) : form (unitChar i) v = proj v i := by
  cases i with
  | none => simp [unitChar,form,proj]
  | some j => exact axis_eval v j

lemma mono_pos (hx : Pos x) (a : Exponent t) : 0 < monomial a x :=
  prod_pos fun i _ => zpow_pos (hx i) _

lemma unit_eval (x : Vec t) (i : Col t) : monomial (unitChar i) x = col x i := by
  cases i with
  | none => simp [unitChar,monomial,col]
  | some j =>
    unfold unitChar monomial
    rw [prod_eq_single j]
    · simp [axis,col]
    · intro k _ hk
      simp [axis,Ne.symm hk]
    · simp

namespace Chart
variable (T : Chart S d)

def back (a : Exponent d) : Exponent t := Function.surjInv T.onto a

lemma coord_back (a : Exponent d) : T.coord (T.back a) = a :=
  Function.rightInverse_surjInv T.onto _

lemma distinguish {a b : Exponent d} (h : a ≠ b) : New S (T.back a - T.back b) := by
  by_contra hn
  unfold New at hn
  push Not at hn
  apply h
  rw [← T.coord_back a,← T.coord_back b,T.eq]
  intro v hv
  apply sub_eq_zero.mp
  change pairing v _ - pairing v _ = 0
  rw [← map_sub]
  exact hn v hv

def columns (D : Frame S r) (j : Fin r) := T.coord (unitChar (D.rep j))

lemma distinct (D : Frame S r) : Function.Injective (T.columns D) := by
  intro i j he
  have hf := (T.eq _ _).mp he
  have hh : D.slot (D.rep i) = D.slot (D.rep j) := by
    apply (D.same _ _).mpr
    intro v hv
    simpa only [unit_form] using hf v hv
  rwa [D.right,D.right] at hh

def point (x : Vec t) : Vec d := fun j => monomial (T.back (axis j)) x

lemma point_pos (hx : Pos x) : Pos (T.point x) := fun _ => mono_pos hx _

lemma pull_form (a : Exponent d) {v : Vec t} (hv : v ∈ S) :
    form (T.back a) v = form a (fun j => form (T.back (axis j)) v) := by
  have he : T.coord (T.back a) = T.coord (∑ j, a j • T.back (axis j)) := by
    rw [T.coord_back,map_sum]
    simp only [map_smul,T.coord_back,axis_decomposition]
  rw [(T.eq _ _).mp he v hv]
  change pairing v (∑ j, a j • T.back (axis j)) = _
  rw [map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,zsmul_eq_mul];rfl

lemma coordinates (hx : Pos x) (p : ℕ) :
    orders (T.point x) p = fun j => form (T.back (axis j)) (orders x p) :=
  funext fun _ => read_form hx _ _

lemma pull (hx : Pos x) (hS : ∀ p, orders x p ∈ S) (a : Exponent d) :
    monomial (T.back a) x = monomial a (T.point x) := by
  apply eq_of_valVec_eq_pos (mono_pos hx _) (mono_pos (T.point_pos hx) _)
  ext p
  apply Int.cast_injective (α := ℚ)
  rw [read_form hx,read_form (T.point_pos hx),T.coordinates hx,T.pull_form a (hS p)]

lemma recover (hx : Pos x) (hS : ∀ p, orders x p ∈ S) (i : Col t) :
    monomial (T.coord (unitChar i)) (T.point x) = col x i := by
  rw [← T.pull hx hS,← unit_eval]
  apply eq_of_valVec_eq_pos (mono_pos hx _) (mono_pos hx _)
  ext p
  apply Int.cast_injective (α := ℚ)
  rw [read_form hx,read_form hx]
  exact (T.eq _ _).mp (T.coord_back _) _ (hS p)

end Chart
end
end Erdos52.Congruence
end SourceCharacterCoordinates

/- Erdos52/ChartHeight.lean -/
section SourceChartHeight
/-! Bounds on heights and prime supports in a character chart, independent
of the input rows and the finite list of places. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

variable {t d : ℕ} {S : Space t} {x : Vec t} {C : ℝ} {P : Moduli}

def norm1 (a : Exponent t) : ℝ := ∑ i, |(a i:ℝ)|

lemma real_valuation (hx : Pos x) (a : Exponent t) (p : ℕ) :
    (valVec (monomial a x) p : ℝ) = ∑ i, (a i:ℝ)*(valVec (x i) p:ℝ) := by
  rw [valuation_monomial a x (fun i => (hx i).ne')]
  simp [linear,tupleValVec]

lemma mono_size (h : P.Bounded C x) (a : Exponent t) :
    P.size (monomial a x) ≤ norm1 a * (C*P.total) := by
  calc
    _ ≤ ∑ p ∈ P.places, ∑ j,
        |(a j : ℝ)| * (|(valVec (x j) p:ℝ)| * Real.logb 2 p) := by
      apply sum_le_sum
      intro p hp
      rw [real_valuation h.1]
      have hlo : 0 ≤ Real.logb 2 p :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (P.prime p hp).one_lt.le)
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hlo).trans
      rw [sum_mul]
      exact sum_le_sum fun j _ => le_of_eq (by rw [abs_mul,mul_assoc])
    _ = ∑ j, |(a j:ℝ)| * P.size (x j) := by
      rw [sum_comm]
      simp only [Moduli.size,mul_sum]
    _ ≤ _ := by
      rw [norm1,sum_mul]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h.2.2 j) (abs_nonneg _)

namespace Chart

variable (T : Chart S d)

def heightFactor := 1 + ∑ j, norm1 (T.back (axis j))

lemma factor_pos : 0 < T.heightFactor :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

lemma bounded_point (hC : 0 < C) (h : P.Bounded C x) :
    P.Bounded (T.heightFactor*C) (T.point x) := by
  refine ⟨T.point_pos h.1,?_,?_⟩
  · intro p hp
    rw [T.coordinates h.1,h.2.1 p hp]
    funext i
    simp [form]
  · intro i
    have hle : norm1 (T.back (axis i)) ≤ T.heightFactor := by
      apply le_add_of_nonneg_of_le zero_le_one
      exact single_le_sum (f := fun j => norm1 (T.back (axis j)))
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    rw [mul_assoc]
    exact (mono_size h _).trans (mul_le_mul_of_nonneg_right hle (mul_pos hC P.total_pos).le)

end Chart
end
end Erdos52.Congruence
end SourceChartHeight

/- Erdos52/LaurentInput.lean -/
section SourceLaurentInput
/-! The geometric input is the cancellation statement for a *fixed*
Laurent polynomial. Several independent batches may enter its conclusion.
This file isolates that input from all finite extraction and counting. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record Erdos52.Specialize
noncomputable section

variable {Ω A : Type} [Fintype A] {m r d : ℕ}

/-- If a polynomial vanishes on the entire Cartesian power of a set,
there is a one-block combination vanishing on the whole set. -/
lemma full_specialization (f : A → Ω → ℚ) (P : Ω → Prop)
    (G : (Fin m → A) → ℚ) (hg : G ≠ 0)
    (h : ∀ x, (∀ i, P (x i)) → block f G x = 0) :
    ∃ c : A → ℚ, c ≠ 0 ∧ ∀ x, P x → line f c x = 0 := by
  induction m with
  | zero =>
    have h1 : G default ≠ 0 :=
      fun h0 => hg (funext fun v => by rw [Subsingleton.elim v default]; exact h0)
    have ht := h Fin.elim0 (fun i => Fin.elim0 i)
    simp [block,h1] at ht
  | succ m ih =>
    by_cases hz : ∃ u : Fin m → Ω, (∀ i, P (u i)) ∧
        (fun j => block f (row G j) u) ≠ 0
    · obtain ⟨u,hu,hv⟩ := hz
      refine ⟨_,hv,fun x hx => ?_⟩
      rw [← slice]
      apply h
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => simpa only [Specialize.cons,Fin.cons_succ] using hu i
    · obtain ⟨a,ha⟩ := row_nonzero hg
      apply ih (row G a) ha
      intro u hu
      have he : (fun j => block f (row G j) u) = 0 := by
        by_contra hne
        exact hz ⟨u,hu,hne⟩
      exact congrFun he a

/-- The coefficient is part of the term in the local valuation. -/
def term (e : A → Fin r → Exponent d) (c : A → ℚ) (X : Fin r → Vec d) (a : A) :=
  c a * ∏ j, monomial (e a j) (X j)

def localGain (e : A → Fin r → Exponent d) (c : A → ℚ) (X : Fin r → Vec d)
    (P : Moduli) (p : ℕ) :=
  ∃ a, Precise p ((P.digits p:ℤ) + padicValRat p (term e c X a)) (∑ i, term e c X i)

def GoodBatch (e : A → Fin r → Exponent d) (c : A → ℚ) (P : Moduli)
    (C b : ℝ) (X : Fin r → Vec d) :=
  (∀ i, P.Bounded C (X i)) ∧ b ≤ P.measure.prob (localGain e c X P)

def products (a : Fin m → Exponent d) (u : Fin r → Fin m) (X : Fin r → Vec d) :=
  ∏ j, monomial (a (u j)) (X j)

/-- Hypothesis from Section 8. The input dimension is r*d. The output
polynomial is fixed before the moduli are chosen. Padding the support by
zero coefficients allows the same finite exponent list for each row. -/
def LaurentCancellation : Prop :=
  ∀ (d r : ℕ), 1 ≤ d → 1 ≤ r → ∀ (A : Type) [Fintype A] [Nonempty A],
    ∀ (e : A → Fin r → Exponent d) (c : A → ℚ), Function.Injective e → (∀ i, c i ≠ 0) →
    ∀ C b : ℝ, 0 < C → 0 < b →
    ∃ (l m : ℕ) (a : Fin m → Exponent d) (G : (Fin l → Fin r → Fin m) → ℚ),
      1 ≤ l ∧ Function.Injective a ∧ G ≠ 0 ∧
      ∀ (P : Moduli) (X : Fin l → Fin r → Vec d), (∀ i, GoodBatch e c P C b (X i)) →
        block (products a) G X = 0

lemma one_batch [Nonempty A] (h : LaurentCancellation) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (e : A → Fin r → Exponent d) (c : A → ℚ) (he : Function.Injective e) (hc : ∀ i, c i ≠ 0)
    {C b : ℝ} (hC : 0 < C) (hb : 0 < b) :
    ∃ (m : ℕ) (a : Fin m → Exponent d), Function.Injective a ∧
      ∀ P : Moduli, ∃ g : (Fin r → Fin m) → ℚ, g ≠ 0 ∧
        ∀ X, GoodBatch e c P C b X → block (features a) g X = 0 := by
  obtain ⟨l,m,a,G,_,hi,hne,hg⟩ := h d r hd hr A e c he hc C b hC hb
  refine ⟨m,a,hi,fun P => ?_⟩
  exact full_specialization (products a) (GoodBatch e c P C b) G hne (hg P)

end
end Erdos52.Congruence
end SourceLaurentInput

/- Erdos52/RelationSelection.lean -/
section SourceRelationSelection
/-! After fixing the previous record, the coefficients of a relation
can vary with its fiber. One common subset of monomials is chosen over
all fibers, so the next block has a fixed exponent matrix. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record Erdos52.Equation
noncomputable section

variable {t m r : ℕ} {B : Type} {S : Space t} {E : Finset (Vec t)}
    {C c : ℝ} {P : Moduli} {u : Col t → ℚ}

def Compatible (S : Space t) (E : Finset (Vec t)) (key : Vec t → B) :=
  ∀ x ∈ E, ∀ y ∈ E, key x = key y → ∀ p, orders x p - orders y p ∈ S

def ways (m : ℕ) := (univ : Finset (Fin m)).powerset.filter (fun I => 2 ≤ I.card)

structure Block (S : Space t) where
  width : ℕ
  positive : 1 ≤ width
  powers : Fin width → Exponent t
  pivot : Fin width
  fresh : New S (powers pivot)

namespace Block
variable (A : Block S)

def value (x : Vec t) : Vec A.width := vector A.powers x
def space := cut S (A.powers A.pivot)

lemma rank : Module.finrank ℚ A.space < Module.finrank ℚ S := cut_rank A.fresh

def fits (key : Vec t → B) (E : Finset (Vec t)) :=
  ∃ f : B → Vec A.width, ∀ x ∈ E, IsNonDegenerate (f (key x)) (A.value x)

lemma refine_key (key : Vec t → B) (h : Compatible S E key)
    (hp : ∀ x ∈ E, Pos x) :
    Compatible A.space E (fun x => (key x,A.value x)) := by
  intro x hx y hy he p
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  exact cut_mem (hp x hx) (hp y hy) (congrFun h2 A.pivot) (h x hx y hy h1 p)

end Block

variable {a : Fin m → Exponent t}

def toBlock (hs : Separate S a) (J : ways m) : Block S :=
  let I := J.val
  have h2 : 2 ≤ I.card := (mem_filter.mp J.property).2
  let j := I.min' (card_pos.mp (by omega))
  let L := I.erase j
  have hj : j ∈ I := min'_mem _ _
  have hl : 1 ≤ L.card := by
    have := card_erase_add_one hj
    unfold L
    omega
  let b : Fin L.card := ⟨0,hl⟩
  ⟨L.card,hl,fun v => a (idx L v) - a j,b,hs _ _ (mem_erase.mp (idx_mem L b)).1⟩

lemma eq_block (hs : Separate S a) (J : ways m) (g : B → Vec m) (key : Vec t → B)
    (hp : ∀ x ∈ E, Pos x)
    (hm : ∀ x ∈ E, Minimal (g (key x)) (vector a x) J.val) :
    (toBlock hs J).fits key E := by
  let I := J.val
  have h2 : 2 ≤ I.card := (mem_filter.mp J.property).2
  let j := I.min' (card_pos.mp (by omega))
  let L := I.erase j
  have hj : j ∈ I := min'_mem _ _
  refine ⟨fun z => firstCoeff L j (g z),?_⟩
  intro x hx
  let y := vector a x
  let b := g (key x)
  have h : Minimal b y I := hm x hx
  have hn (v : Fin m) : y v ≠ 0 := mono_ne (hp x hx) (a v)
  have hd : -(b j*y j) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (h.nz j hj) (hn j))
  have he (U : Finset (Fin m)) :
      (∑ v ∈ U, b v / (-b j) * (y v / y j)) = (∑ v ∈ U, b v*y v) / -(b j*y j) := by
    rw [sum_div]
    exact sum_congr rfl fun v _ => by rw [div_mul_div_comm,neg_mul]
  have hv : IsNonDegenerate (firstCoeff L j b) (ratios L j y) := by
    apply from_subset L (fun v => b v/(-b j)) (fun v => y v/y j)
    · rw [he,h.erase_sum hj,div_self hd]
    · intro U hU hne
      rw [he]
      apply div_ne_zero _ hd
      apply h.proper U (hU.trans (erase_subset _ _)) hne
      exact fun e => notMem_erase j I (hU (e ▸ hj))
  have hv' : (toBlock hs J).value x = ratios L j y := by
    funext v
    exact mono_sub (hp x hx) (a (idx L v)) (a j)
  rwa [hv']

lemma two_terms {b y : Vec m} {I : Finset (Fin m)}
    (h : Minimal b y I) (hn : ∀ i, y i ≠ 0) : 2 ≤ I.card := by
  obtain ⟨j,hj⟩ := h.nonempty
  have ht : (I.erase j).Nonempty := by
    by_contra he
    have hs := h.erase_sum hj
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hs
    exact (neg_ne_zero.mpr (mul_ne_zero (h.nz j hj) (hn j))) hs.symm
  have := card_pos.mpr ht
  have := card_erase_add_one hj
  omega

lemma across_fibers (key : Vec t → B) (b : ℝ) (a : Fin m → Exponent t)
    (h : ∀ z ∈ E.image key, let F := E.filter fun x => key x = z
      ∃ g : Vec m, g ≠ 0 ∧ b*F.card ≤ ((F.filter fun x => dot g (vector a x) = 0).card:ℝ)) :
    ∃ g : B → Vec m, (∀ x ∈ E, g (key x) ≠ 0) ∧ b*E.card ≤
      ((E.filter fun x => dot (g (key x)) (vector a x) = 0).card:ℝ) := by
  choose! g hg hl using h
  let U := E.filter fun x => dot (g (key x)) (vector a x) = 0
  have he := card_eq_sum_card_fiberwise (s := E) (t := E.image key) (f := key)
    (fun _ hx => mem_image_of_mem _ hx)
  have hu := card_eq_sum_card_fiberwise (s := U) (t := E.image key) (f := key)
    (fun _ hx => mem_image_of_mem _ (mem_filter.mp hx).1)
  refine ⟨g,fun x hx => hg _ (mem_image_of_mem _ hx),?_⟩
  change b*E.card ≤ (U.card:ℝ)
  rw [hu,he,Nat.cast_sum,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro z hz
  apply (hl z hz).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,hv⟩ := mem_filter.mp hx
  obtain ⟨hx,hz'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by rwa [hz']⟩,hz'⟩

end
end Erdos52.Congruence
end SourceRelationSelection

/- Erdos52/RankStep.lean -/
section SourceRankStep
/-! One rank step, uniform in the moduli, coefficients, and existing
partition. Only the space of directions determines the finite menu. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record Erdos52.Equation
noncomputable section

variable {t m r : ℕ} {B : Type} {S : Space t} {E : Finset (Vec t)}
    {C c : ℝ} {P : Moduli} {u : Col t → ℚ}

theorem choose_relation {a : Fin m → Exponent t} (sep : Separate S a)
    (key : Vec t → B) (hp : ∀ x ∈ E, Pos x) (hne : E.Nonempty)
    (g : B → Vec m) (hg : ∀ x ∈ E, g (key x) ≠ 0)
    {b : ℝ} (hb : 0 < b) (h : b*E.card ≤
      ((E.filter fun x => dot (g (key x)) (vector a x) = 0).card:ℝ)) :
    ∃ J : ways m, ∃ F ⊆ E, F.Nonempty ∧ (b/(2:ℝ)^m)*E.card ≤ (F.card:ℝ) ∧
      (toBlock sep J).fits key F := by
  let U := E.filter fun x => dot (g (key x)) (vector a x) = 0
  let R := fun x I => Minimal (g (key x)) (vector a x) I
  have hl : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hu : U.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hb hl).trans_le h))
  have hw : ((ways m).card:ℝ) ≤ (2:ℝ)^m := by
    have h0 : (ways m).card ≤ 2^m := (card_filter_le _ _).trans (by simp)
    exact_mod_cast h0
  have hcover (x : Vec t) (hx : x ∈ U) : ∃ I ∈ ways m, R x I := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨I,hI,hr⟩ := minimal_exists (hg x hx) he
    exact ⟨I,mem_filter.mpr ⟨hI,two_terms hr (fun j => mono_ne (hp x hx) (a j))⟩,hr⟩
  have hb' : 0 < b/(2:ℝ)^m*E.card := by positivity
  have hbudget : ((ways m).card:ℝ)*(b/(2:ℝ)^m*E.card) ≤ U.card := by
    apply (mul_le_mul_of_nonneg_right hw hb'.le).trans
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
    exact h
  obtain ⟨I,hI,hf⟩ := Refine.shared_choice R hu hcover hbudget
  have hsub : U.filter (fun x => R x I) ⊆ E := (filter_subset _ _).trans (filter_subset _ _)
  exact ⟨⟨I,hI⟩,_,hsub,card_pos.mp (Nat.cast_pos.mp (hb'.trans_le hf)),hf,
    eq_block sep ⟨I,hI⟩ g key (fun x hx => hp x (hsub hx)) (fun _ hx => (mem_filter.mp hx).2)⟩

theorem rank_step (escape : DeterminantEscape) (D : Frame S r) (hl : ∃ i, D.Lone i)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ (m : ℕ) (a : Fin m → Exponent t) (sep : Separate S a) (β : ℝ), 0 < β ∧
    ∀ (P : Moduli) (u : Col t → ℚ), Signed u → ∀ E : Finset (Vec t),
      E.Nonempty → Inputs P C c u E → ∀ (B : Type) (key : Vec t → B),
        Compatible S E key → ∃ J : ways m, ∃ F ⊆ E, F.Nonempty ∧
          β*E.card ≤ (F.card:ℝ) ∧ (toBlock sep J).fits key F := by
  obtain ⟨m,a,sep,hv⟩ := escape t r S D hl (C+C) (batchRate c r) (by positivity) (rate_pos hc r)
  obtain ⟨i,hi⟩ := hl
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr (Fin.pos (D.slot none))
  have hb := div_pos (rate_pos hc r) hr
  refine ⟨m,a,sep,(batchRate c r / r)/(2:ℝ)^m,by positivity,?_⟩
  intro P u hu E he hin B key hco
  obtain ⟨g,hg,hl⟩ := across_fibers (E := E) key (batchRate c r / r) a (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    let F := E.filter fun y => key y = key x
    have hf : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have ht : Inputs P C c u F := fun y hy => hin y (mem_filter.mp hy).1
    apply positive_relation D hi hu hc ht _ hf hv
    intro v hv w hw
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    exact hco v hv w hw (hv'.trans hw'.symm))
  exact choose_relation sep key (fun x hx => (hin x hx).1.1) he g hg hb hl

end
end Erdos52.Congruence
end SourceRankStep

/- Erdos52/CongruenceDescent.lean -/
section SourceCongruenceDescent
/-! Rank descent with a finite set of block lengths. All shapes and
the common retained fraction are fixed before the moduli and test values. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

variable {t : ℕ} {B : Type} {S : Space t} {E F : Finset (Vec t)}
    {C c : ℝ} {l : List ℕ} {key : Vec t → B}

def Legal (E : Finset (Vec t)) (key : Vec t → B) (a : Powers t l) :=
  ∀ z, Equations l (fun v => ∃ x ∈ E, key x = z ∧ eval l a x = v)

def Complete (E : Finset (Vec t)) (key : Vec t → B) (a : Powers t l) :=
  ∃ (U : Space t) (r : ℕ) (D : Frame U r), (¬ ∃ i, D.Lone i) ∧
    Compatible U E (fun x => (key x,eval l a x))

lemma legal_add (A : Block S) {a : Powers t l} (hf : A.fits key F) (hs : E ⊆ F)
    (h : Legal E (fun x => (key x,A.value x)) a) :
    Legal E key (l := A.width::l) (A.powers,a) := by
  obtain ⟨g,hg⟩ := hf
  intro z
  rw [Equations]
  refine ⟨A.positive,⟨g z,?_⟩,?_⟩
  · intro u v hw
    obtain ⟨x,hx,rfl,he⟩ := hw
    change (A.value x,eval l a x) = (u,v) at he
    rw [← (Prod.mk.inj he).1]
    exact hg x (hs hx)
  · intro u
    have hp : (fun v => ∃ x ∈ E, key x = z ∧ eval (A.width::l) (A.powers,a) x = (u,v)) =
        (fun v => ∃ x ∈ E, (key x,A.value x) = (z,u) ∧ eval l a x = v) := by
      funext v
      apply propext
      change (∃ x ∈ E, key x = z ∧ (A.value x,eval l a x) = (u,v)) ↔ _
      simp only [Prod.mk.injEq,and_assoc]
    rw [hp]
    exact h (z,u)

lemma complete_add (A : Block S) {a : Powers t l}
    (h : Complete E (fun x => (key x,A.value x)) a) :
    Complete E key (l := A.width::l) (A.powers,a) := by
  obtain ⟨U,r,D,hn,hc⟩ := h
  refine ⟨U,r,D,hn,?_⟩
  intro x hx y hy he
  change (key x,A.value x,eval l a x) = (key y,A.value y,eval l a y) at he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  obtain ⟨h2,h3⟩ := Prod.mk.inj h2
  exact hc x hx y hy (Prod.ext (Prod.ext h1 h2) h3)

lemma uniform_lower {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ f i := by
  by_cases he : Nonempty ι
  · let _ := he
    obtain ⟨i,_,hi⟩ := univ.exists_min_image f univ_nonempty
    exact ⟨f i,h i,fun j => hi j (mem_univ _)⟩
  · exact ⟨1,one_pos,fun i => (he ⟨i⟩).elim⟩

def Produces (S : Space t) (C c : ℝ) (L : Finset (List ℕ)) (ρ : ℝ) : Prop :=
  ∀ (P : Moduli) (u : Col t → ℚ), Signed u →
    ∀ E : Finset (Vec t), E.Nonempty → Inputs P C c u E →
    ∀ (B : Type) (key : Vec t → B), Compatible S E key →
    ∃ l ∈ L, ∃ (a : Powers t l) (F : Finset (Vec t)), F ⊆ E ∧ F.Nonempty ∧
      ρ*E.card ≤ (F.card:ℝ) ∧ Legal F key a ∧ Complete F key a

lemma stop {r : ℕ} (D : Frame S r) (hl : ¬ ∃ i, D.Lone i) :
    Produces S C c {[]} 1 := by
  intro P u hu E he hin B key hco
  refine ⟨[],mem_singleton_self _,(),E,Subset.rfl,he,by simp,fun _ => trivial,
    S,r,D,hl,?_⟩
  intro x hx y hy h
  exact hco x hx y hy (Prod.mk.inj h).1

lemma descend {r : ℕ} (escape : DeterminantEscape) (D : Frame S r)
    (hl : ∃ i, D.Lone i) (hC : 0 < C) (hc : 0 < c)
    (ih : ∀ A : Block S, ∃ L ρ, 0 < ρ ∧ Produces A.space C c L ρ) :
    ∃ L ρ, 0 < ρ ∧ Produces S C c L ρ := by
  obtain ⟨m,a,sep,β,hβ,hstep⟩ := rank_step escape D hl hC hc
  let A := fun J : ways m => toBlock sep J
  have hsmall : ∀ J : ways m, ∃ L ρ, 0 < ρ ∧ Produces (A J).space C c L ρ :=
    fun J => ih (A J)
  choose L ρ hρ hsub using hsmall
  obtain ⟨b,hb,hb'⟩ := uniform_lower ρ hρ
  let shapes := univ.biUnion (fun J : ways m => (L J).image (List.cons (A J).width))
  refine ⟨shapes,b*β,mul_pos hb hβ,?_⟩
  intro P u hu E he hin B key hco
  obtain ⟨J,F,hf,hne,hsize,hfits⟩ := hstep P u hu E he hin B key hco
  have hin' : Inputs P C c u F := fun x hx => hin x (hf hx)
  have hkey : Compatible S F key := fun x hx y hy => hco x (hf hx) y (hf hy)
  have hn := (A J).refine_key key hkey (fun x hx => (hin' x hx).1.1)
  obtain ⟨l,hl',a',G,hg,hg',hbig,hlegal,hcomplete⟩ :=
    hsub J P u hu F hne hin' _ _ hn
  refine ⟨(A J).width::l,mem_biUnion.mpr ⟨J,mem_univ _,mem_image_of_mem _ hl'⟩,
    ((A J).powers,a'),G,hg.trans hf,hg',?_,legal_add (A J) hfits hg hlegal,
    complete_add (A J) hcomplete⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsize hb.le).trans
    ((mul_le_mul_of_nonneg_right (hb' J) (Nat.cast_nonneg _)).trans hbig)

theorem uniform_records (escape : DeterminantEscape) (hC : 0 < C) (hc : 0 < c)
    (S : Space t) : ∃ L ρ, 0 < ρ ∧ Produces S C c L ρ := by
  suffices go : ∀ n : ℕ, ∀ U : Space t, Module.finrank ℚ U = n →
      ∃ L ρ, 0 < ρ ∧ Produces U C c L ρ from go _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU
    obtain ⟨r,⟨D⟩⟩ := exists_frame U
    by_cases hl : ∃ i, D.Lone i
    · apply descend escape D hl hC hc
      intro A
      exact ih _ (A.rank.trans_eq hU) A.space rfl
    · exact ⟨{[]},1,one_pos,stop D hl⟩

end
end Erdos52.Congruence
end SourceCongruenceDescent

/- Erdos52/SimultaneousCongruences.lean -/
section SourceSimultaneousCongruences
/-! Simultaneous congruence bound with the coefficient 2t. A single
threshold is used across all retained shapes and all choices of moduli. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

variable {t : ℕ} {l : List ℕ} {F : Finset (Vec t)} {a : Powers t l}

lemma terminal_at_root (hp : ∀ x ∈ F, Pos x) (h : Complete F (fun _ => ()) a) :
    Nonempty (Terminal F a) := by
  obtain ⟨S,r,D,hl,hc⟩ := h
  exact ⟨D.terminal hl hp (fun x hx y hy he => hc x hx y hy (Prod.ext rfl he))⟩

/-- The input rows need no upper bound on the height of their individual
entries beyond the explicit weighted support bound in Inputs. -/
def SimultaneousCongruences : Prop :=
  ∀ (t J : ℕ) (θ ζ C c : ℝ), 0 ≤ θ → 0 < ζ → 0 < C → 0 < c →
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
    ∀ N : ℕ, 1 ≤ N → ∀ E : Finset (Vec t), (∀ j, (E.image fun x => x j).card ≤ N) →
    ∀ z : Vec t, (∀ j, 0 < z j) → (∀ x ∈ E, ∀ j, mulOverlap Z n θ (x j / z j)) →
    ∀ P : Moduli, ∀ u : Col t → ℚ, Signed u → Inputs P C c u E →
    (E.card:ℝ) ≤ (N:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+ζ)

theorem simultaneous_congruences (gp : CommonPrimeSupportGeneralPosition)
    (escape : DeterminantEscape) : SimultaneousCongruences := by
  intro t J θ ζ C c ht hzeta hC hc
  obtain ⟨L,ρ,hρ,hr⟩ := uniform_records escape hC hc (⊤ : Space t)
  have hcount := fun l : List ℕ => retained_rows gp l t J ht hzeta hρ
  choose n₀ hn₀ using hcount
  refine ⟨L.sup n₀,?_⟩
  intro n hn Z hz hp hsize N hN E hE z hz' hm P u hu hin
  by_cases he : E.Nonempty
  · obtain ⟨l,hl,a,F,hF,hne,hkeep,hlegal,hterm⟩ :=
      hr P u hu E he hin Unit (fun _ => ()) (fun _ _ _ _ _ _ => Submodule.mem_top)
    obtain ⟨hterminal⟩ := terminal_at_root (fun x hx => (hin x (hF hx)).1.1) hterm
    exact hn₀ l n ((le_sup (f := n₀) hl).trans hn) Z hz hp hsize N hN E F hF
      hkeep hE z hz' hm a _ (hlegal ()) (fun x hx => ⟨x,hx,rfl,rfl⟩) hterminal
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    positivity

end
end Erdos52.Congruence
end SourceSimultaneousCongruences

/- Erdos52/LaurentCongruences.lean -/
section SourceLaurentCongruences
/-! From the fixed Laurent-polynomial cancellation hypothesis to
simultaneous congruences. The determinant, the direction space and the
list of possible record lengths are all independent of the prime set. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record Erdos52.Specialize
noncomputable section

variable {t r d : ℕ} {S : Space t}

def sgn (σ : Equiv.Perm (Fin r)) : ℚ := (Equiv.Perm.sign σ : ℤ)

lemma sign_ne (σ : Equiv.Perm (Fin r)) : sgn σ ≠ 0 := by
  unfold sgn
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

namespace Chart
variable (T : Chart S d) (D : Frame S r)

def detPowers (σ : Equiv.Perm (Fin r)) (i : Fin r) := T.columns D (σ.symm i)

lemma detPowers_inj : Function.Injective (T.detPowers D) := by
  intro σ τ h
  have he : σ.symm = τ.symm := by
    apply Equiv.ext
    intro i
    exact T.distinct D (congrFun h i)
  exact congrArg Equiv.symm he

include T in
lemma positive_dimension (h : ∃ i, D.Lone i) : 1 ≤ d := by
  obtain ⟨i,hi⟩ := h
  by_contra! hn
  have he : T.columns D (D.slot none) = T.columns D (D.slot (some i)) := by
    funext j
    have hj := j.isLt
    omega
  exact (show (none : Col t) ≠ some i by simp) (hi none (T.distinct D he))

variable {X : Fin r → Vec t}

lemma det_term (hx : ∀ j, Pos (X j)) (hs : ∀ j p, orders (X j) p ∈ S)
    (σ : Equiv.Perm (Fin r)) :
    term (T.detPowers D) sgn (fun i => T.point (X i)) σ =
      sgn σ * ∏ j, D.matrix X (σ j) j := by
  unfold term
  congr 1
  rw [← Equiv.prod_comp σ (fun i => monomial (T.detPowers D σ i) (T.point (X i)))]
  apply prod_congr rfl
  intro j _
  rw [detPowers,Equiv.symm_apply_apply]
  exact T.recover (hx _) (hs _) (D.rep j)

lemma transfer_locus {P : Moduli} {C b : ℝ} (hc : 0 < C) (h : Locus D P C b X) :
    GoodBatch (T.detPowers D) sgn P (T.heightFactor*C) b (fun i => T.point (X i)) := by
  obtain ⟨hx,hs,hh⟩ := h
  have hp : ∀ i, Pos (X i) := fun i => (hx i).1
  have he : ∑ σ, term (T.detPowers D) sgn (fun i => T.point (X i)) σ =
      (D.matrix X).det := by
    rw [Matrix.det_apply']
    exact sum_congr rfl fun σ _ => T.det_term D hp hs σ
  refine ⟨fun j => T.bounded_point hc (hx j),hh.trans (P.measure.mono ?_)⟩
  intro p _ hg
  refine ⟨1,?_⟩
  rw [he,T.det_term D hp hs,show sgn (1 : Equiv.Perm (Fin r)) = 1 by simp [sgn],one_mul]
  exact (hg 1).2

end Chart

theorem escape_of_laurent (hl : LaurentCancellation) : DeterminantEscape := by
  intro t r S D hD C b hC hb
  obtain ⟨d,⟨T⟩⟩ := chart_exists S
  have hd := T.positive_dimension D hD
  have hr : 1 ≤ r := Fin.pos (D.slot none)
  obtain ⟨m,a,ha,hg⟩ := one_batch hl hd hr (T.detPowers D) sgn (T.detPowers_inj D)
    sign_ne (mul_pos T.factor_pos hC) hb
  refine ⟨m,fun j => T.back (a j),fun i j h => T.distinguish (ha.ne h),?_⟩
  intro P
  obtain ⟨g,hg',hgood⟩ := hg P
  refine ⟨g,hg',?_⟩
  intro X hx
  have hzero := hgood _ (T.transfer_locus D hC hx)
  apply Eq.trans _ hzero
  apply sum_congr rfl
  intro u _
  apply congrArg (g u * ·)
  apply prod_congr rfl
  exact fun j _ => T.pull (hx.1 j).1 (hx.2.1 j) (a (u j))

theorem simultaneous_of_laurent (gp : CommonPrimeSupportGeneralPosition)
    (hl : LaurentCancellation) : SimultaneousCongruences :=
  simultaneous_congruences gp (escape_of_laurent hl)

end
end Erdos52.Congruence
end SourceLaurentCongruences

/- Erdos52/WordRows.lean -/
section SourceWordRows
/-! The signs in the dyadic concatenation are fixed before any word
or output value is selected. A word gives one ordered tuple of labels. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Refine
noncomputable section

structure Layout (m t : ℕ) where
  labels : Word m → Vec t
  injective : Function.Injective labels
  entries : ∀ {F} {w}, w ∈ tuples F m → ∀ j, labels w j ∈ F
  sign : Vec t
  pm : ∀ j, sign j = 1 ∨ sign j = -1
  evaluate : ∀ (y : ℚ → ℚ) w, signed y m w = ∑ i, sign i*y (labels w i)

def doubleLayout {m t : ℕ} (L : Layout m t) : Layout (m+1) (t+t) where
  labels w := Fin.append (L.labels w.1) (L.labels w.2)
  injective := by
    intro u v h
    change Word m × Word m at u v
    change Fin.append (L.labels u.1) (L.labels u.2) = Fin.append (L.labels v.1) (L.labels v.2) at h
    apply Prod.ext
    · apply L.injective
      funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd t i)
    · apply L.injective
      funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd t i)
  entries := by
    intro F w hw j
    change w ∈ tuples F m ×ˢ tuples F m at hw
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    cases j using Fin.addCases with
    | left i => simpa only [Fin.append_left] using L.entries h1 i
    | right i => simpa only [Fin.append_right] using L.entries h2 i
  sign := Fin.append L.sign (fun j => -L.sign j)
  pm := by
    intro j
    cases j using Fin.addCases with
    | left i => simpa only [Fin.append_left] using L.pm i
    | right i =>
      rw [Fin.append_right]
      rcases L.pm i with h|h <;> simp [h]
  evaluate := by
    intro y w
    change signed y m w.1 - signed y m w.2 = _
    rw [Fin.sum_univ_add,L.evaluate,L.evaluate]
    simp only [Fin.append_left,Fin.append_right,neg_mul,sum_neg_distrib,sub_eq_add_neg]

def layout : (m : ℕ) → Layout m (2^m)
  | 0 => { labels := fun w _ => w
           injective := fun _ _ h => congrFun h ⟨0,by simp⟩
           entries := fun h _ => h
           sign := fun _ => 1
           pm := fun _ => Or.inl rfl
           evaluate := by intro y w; change y w = ∑ _ : Fin (2^0), 1*y w; simp }
  | m+1 => (show 2^m+2^m = (2:ℕ)^(m+1) by rw [pow_succ,mul_two]) ▸ doubleLayout (layout m)

variable {m t : ℕ}

def test (L : Layout m t) (q : ℚ) : Col t → ℚ
  | none => -q
  | some i => L.sign i

lemma signed_test (L : Layout m t) (q : ℚ) : Signed (test L q) := L.pm

lemma expression_eq (L : Layout m t) (x : Vec t) (q : ℚ) :
    expression (test L q) x = (∑ i, L.sign i*x i) - q := by
  rw [expression,Fintype.sum_option]
  simp only [test,col,mul_one]
  ring

lemma exact_test (L : Layout m t) {F : Finset ℚ} {y : ℚ → ℚ} {b : ℚ}
    {w : Word m} (hw : w ∈ sums F y m b) (A : ℚ) :
    ∑ j, L.sign j*(y (L.labels w j) / A) = b / A := by
  have he := (mem_filter.mp hw).2
  rw [← he,L.evaluate,sum_div]
  exact sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm

lemma close_test (L : Layout m t) {p : ℕ} {d : ℤ} (hp : p.Prime)
    {x y : Vec t} {b : ℚ} (he : ∑ j, L.sign j*y j = b)
    (hu : ∀ j, LocalUnit p (x j)) (hv : ∀ j, Precise p d (x j-y j)) :
    Success p d (test L b) x := by
  refine ⟨hu,?_⟩
  rw [expression_eq,← he,← sum_sub_distrib]
  apply Precise.sum hp
  intro i _
  rw [← mul_sub]
  exact (unit_product_iff hp (signs_unit p (L.pm i))).mpr (hv i)

end
end Erdos52.Congruence
end SourceWordRows

/- Erdos52/SparseTransfer.lean -/
section SourceSparseTransfer
/-! Turn coordinated tests on a residue fiber into a bound for each
signed value. The number of possible modulus rows is paid only once. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Refine
noncomputable section

variable {m t J n : ℕ} {θ ζ a C c : ℝ} {Z F : Finset ℚ}

def UniformCount (n J t : ℕ) (θ ζ C c : ℝ) :=
  ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
    ∀ N : ℕ, 1 ≤ N → ∀ E : Finset (Vec t), (∀ j, (E.image fun x => x j).card ≤ N) →
    ∀ z : Vec t, (∀ j, 0 < z j) → (∀ x ∈ E, ∀ j, mulOverlap Z n θ (x j/z j)) →
    ∀ P : Moduli, ∀ u : Col t → ℚ, Signed u → Inputs P C c u E →
    (E.card:ℝ) ≤ (N:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+ζ)

def closeAt (P : Moduli) (g y : ℚ → ℚ) (A : ℚ) (i : ℚ) (p : ℕ) :=
  LocalUnit p (g i) ∧ Precise p (P.digits p) (g i - y i/A)

/-- The modulus may depend on the ordered tuple, even inside one
signed-value fiber. -/
structure Fiber (Z F : Finset ℚ) (y : ℚ → ℚ) (n t : ℕ) (a θ C c : ℝ) where
  g : ℚ → ℚ
  A : ℚ
  z : ℚ
  positive : 0 < z
  inj : Set.InjOn g (↑F : Set ℚ)
  overlaps : ∀ i ∈ F, mulOverlap Z n θ (g i/z)
  rows : Finset Moduli
  few : (rows.card:ℝ) ≤ (n:ℝ)^(a/4)
  tested : ∀ x : Vec t, (∀ j, x j ∈ F) →
    ∃ P ∈ rows, P.Bounded C (g ∘ x) ∧
      c ≤ P.measure.prob (fun p => ∀ j, closeAt P g y A (x j) p)

namespace Fiber
variable {y : ℚ → ℚ} (H : Fiber Z F y n t a θ C c) (L : Layout m t)

def pack (w : Word m) : Vec t := H.g ∘ L.labels w

lemma pack_inj {b : ℚ} : Set.InjOn (H.pack L) (↑(sums F y m b) : Set (Word m)) := by
  intro u hu v hv he
  apply L.injective
  funext i
  exact H.inj (L.entries (mem_filter.mp hu).1 i) (L.entries (mem_filter.mp hv).1 i)
    (congrFun he i)

def setAt (b : ℚ) (P : Moduli) :=
  ((sums F y m b).image (H.pack L)).filter fun x =>
    P.Bounded C x ∧ c ≤ P.score (test L (b/H.A)) x

lemma covered (b : ℚ) :
    (sums F y m b).image (H.pack L) ⊆ H.rows.biUnion (H.setAt L b) := by
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  obtain ⟨P,hp,hb,hc⟩ := H.tested (L.labels w) (L.entries (mem_filter.mp hw).1)
  refine mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨mem_image_of_mem _ hw,hb,?_⟩⟩
  apply hc.trans
  apply Weights.mono
  intro p hp' h
  exact close_test L (P.prime p hp') (y := fun j => y (L.labels w j)/H.A)
    (exact_test L hw H.A) (fun j => (h j).1) (fun j => (h j).2)

lemma cap (hcount : UniformCount n J t θ ζ C c)
    (hz : Z.Nonempty) (hp : Positive Z) (hsize : Z.card ≤ n^J)
    (hf : F.Nonempty) (b : ℚ) (P : Moduli) :
    ((H.setAt L b P).card:ℝ) ≤ (F.card:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+ζ) := by
  apply hcount Z hz hp hsize F.card (card_pos.mpr hf) (H.setAt L b P) _
      (fun _ => H.z) (fun _ => H.positive) _ P (test L (b/H.A)) (signed_test _ _)
  · exact fun _ h => (mem_filter.mp h).2
  · intro j
    apply le_trans _ (card_image_le (s := F) (f := H.g))
    apply card_le_card
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    exact mem_image_of_mem _ (L.entries (mem_filter.mp hw).1 j)
  · intro x hx j
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    exact H.overlaps _ (L.entries (mem_filter.mp hw).1 j)

include H L in
lemma sum_bound (hcount : UniformCount n J t θ (a/4) C c)
    (hz : Z.Nonempty) (hp : Positive Z) (hsize : Z.card ≤ n^J)
    (hf : F.Nonempty) (hn : 0 < (n:ℝ)) (b : ℚ) :
    ((sums F y m b).card:ℝ) ≤ (F.card:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+a/2) := by
  let V := (F.card:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+a/4)
  calc
    _ = (((sums F y m b).image (H.pack L)).card:ℝ) := by rw [card_image_of_injOn (H.pack_inj L)]
    _ ≤ ∑ P ∈ H.rows, ((H.setAt L b P).card:ℝ) := by
      exact_mod_cast (card_le_card (H.covered L b)).trans card_biUnion_le
    _ ≤ H.rows.card * V := by
      simpa only [sum_const,nsmul_eq_mul] using
        sum_le_sum (s := H.rows) (fun P _ => H.cap L hcount hz hp hsize hf b P)
    _ ≤ (n:ℝ)^(a/4)*V := mul_le_mul_of_nonneg_right H.few (by unfold V; positivity)
    _ = _ := by
      unfold V
      conv_rhs => rw [show 2*t*θ+a/2 = a/4 + (2*t*θ+a/4) by ring, Real.rpow_add hn]
      ring

end Fiber

lemma sparse_of_fiber {y : ℚ → ℚ} (hcount : UniformCount n J (2^(m+1)) θ (a/4) C c)
    (hz : Z.Nonempty) (hp : Positive Z) (hsize : Z.card ≤ n^J)
    (hn : 0 < (n:ℝ))
    (h : F.Nonempty → Nonempty (Fiber Z F y n (2^(m+1)) a θ C c)) :
    Sparse F y n m a θ := by
  intro b
  by_cases hf : F.Nonempty
  · obtain ⟨H⟩ := h hf
    have h0 := H.sum_bound (layout (m+1)) hcount hz hp hsize hf hn b
    rw [show (2:ℕ)^(m+1)/2 = 2^m by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]] at h0
    push_cast at h0
    exact h0
  · have h0 : (tuples F (m+1)).card = 0 := by
      rw [tuples_card,not_nonempty_iff_eq_empty.mp hf,card_empty,zero_pow (by positivity)]
    have he : (sums F y (m+1) b).card = 0 :=
      Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans_eq h0)
    rw [he,Nat.cast_zero]
    positivity

end
end Erdos52.Congruence
end SourceSparseTransfer

/- Erdos52/Direction.lean -/
section SourceDirection
/-! The predetermined test only sees the witnesses, a center, a base,
and the widths of one row. It does not use the sampled coordinate. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section

def coord (s : Bool) (v : Plane) := if s then v.1 else v.2

def ratio (s : Bool) (i : ℚ) := if s then i⁻¹ else i

def label (s : Bool) (e i : ℚ) := ratio s (i / e)

def witness (Δ : ℚ → Plane) (s : Bool) (i : ℚ) := coord s (Δ i)

def Fit (Δ : ℚ → Plane) (i : ℚ) :=
  (Δ i).2 ≠ 0 ∧ (Δ i).1 = i*(Δ i).2

variable {p n t : ℕ} {Z : Finset ℚ} {θ C : ℝ} {s : Bool} {i e b : ℚ}
  {P : Moduli} {Δ : ℚ → Plane}

lemma ratio_positive (s : Bool) (hi : 0 < i) : 0 < ratio s i := by
  cases s <;> simp [ratio,hi]

lemma ratio_injective (s : Bool) : Function.Injective (ratio s) := by
  cases s
  · exact fun _ _ h => h
  · exact inv_injective

lemma ratio_div (s : Bool) (i e : ℚ) : ratio s (i / e) = ratio s i / ratio s e := by
  cases s <;> simp [ratio,div_eq_mul_inv,mul_comm]

lemma label_overlap (s : Bool) (he : 0 < e) (hi : mulOverlap Z n θ i) :
    mulOverlap Z n θ (label s e i / (ratio s e)⁻¹) := by
  rw [label,ratio_div,div_inv_eq_mul,div_mul_cancel₀ _ (ratio_positive s he).ne']
  cases s
  · exact hi
  · exact mulOverlap_inv hi

lemma witness_ne (s : Bool) (hi : 0 < i) (h : Fit Δ i) : witness Δ s i ≠ 0 := by
  cases s
  · exact h.1
  · change (Δ i).1 ≠ 0
    rw [h.2]
    exact mul_ne_zero hi.ne' h.1

lemma opposite (s : Bool) (hi : 0 < i) (h : Fit Δ i) :
    witness Δ (!s) i = ratio s i * witness Δ s i := by
  cases s
  · exact h.2
  · change (Δ i).2 = i⁻¹ * (Δ i).1
    rw [h.2,inv_mul_cancel_left₀ hi.ne']

def Within (P : Moduli) (C : ℝ) (e i : ℚ) :=
  (∀ p, p ∉ P.places → valVec (i/e) p = 0) ∧ P.size (i/e) ≤ C*P.total

lemma bounded (s : Bool) (he : 0 < e) {x : Vec t}
    (h : ∀ j, 0 < x j ∧ Within P C e (x j)) : P.Bounded C (label s e ∘ x) := by
  refine ⟨fun j => ratio_positive s (div_pos (h j).1 he),?_,?_⟩
  · intro p hp
    funext j
    change (valVec (ratio s (x j / e)) p : ℚ) = 0
    cases s
    · change (valVec (x j / e) p : ℚ) = 0
      rw [(h j).2.1 p hp,Int.cast_zero]
    · change (valVec (x j / e)⁻¹ p : ℚ) = 0
      rw [valVec_inv,Finsupp.neg_apply,(h j).2.1 p hp,neg_zero,Int.cast_zero]
  · intro j
    cases s
    · exact (h j).2.2
    · change P.size (x j / e)⁻¹ ≤ C*P.total
      simpa only [Moduli.size,valVec_inv,Finsupp.neg_apply,Int.cast_neg,abs_neg] using (h j).2.2

def Rule (Δ : ℚ → Plane) (s : Bool) (e b : ℚ) (x : Vec t) (P : Moduli) (p : ℕ) :=
  ∀ j, padicValRat p (x j) = padicValRat p e ∧
    Precise p (padicValRat p (witness Δ s b) + P.digits p)
      (witness Δ s (x j) - witness Δ s b)

lemma unit_label (s : Bool) (hp : p.Prime) (hi : 0 < i) (he : 0 < e)
    (h : padicValRat p i = padicValRat p e) : LocalUnit p (label s e i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨(ratio_positive s (div_pos hi he)).ne',?_⟩
  cases s
  · change padicValRat p (i/e) = 0
    rw [padicValRat.div hi.ne' he.ne',h,sub_self]
  · change padicValRat p (i/e)⁻¹ = 0
    rw [padicValRat.inv,padicValRat.div hi.ne' he.ne',h,sub_self,neg_zero]

lemma Precise_quotient {z u : ℚ} {d : ℤ} (hp : p.Prime) (hu : u ≠ 0)
    (h : Precise p (padicValRat p u + d) z) : Precise p d (z/u) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hz : z = 0
  · rw [hz,zero_div]; exact Precise.zero _ _
  right
  rw [padicValRat.div hz hu]
  have := h.resolve_left hz
  omega

lemma rule_close (hp : p.Prime) (he : 0 < e) (hb : witness Δ s b ≠ 0)
    (hi : 0 < i) (hf : Fit Δ i) (hv : padicValRat p i = padicValRat p e)
    (hz : Precise p (padicValRat p (witness Δ s b) + P.digits p)
      (witness Δ s i - witness Δ s b)) :
    closeAt P (label s e) (witness Δ (!s)) (ratio s e * witness Δ s b) i p := by
  have hu := unit_label s hp hi he hv
  refine ⟨hu,?_⟩
  rw [opposite s hi hf,show ratio s i * witness Δ s i / (ratio s e * witness Δ s b) =
      label s e i * (witness Δ s i / witness Δ s b) by rw [label,ratio_div,div_mul_div_comm]]
  rw [show label s e i - label s e i * (witness Δ s i / witness Δ s b) =
      label s e i * (-(witness Δ s i - witness Δ s b) / witness Δ s b) by
        rw [neg_sub,sub_div,div_self hb,mul_sub,mul_one]]
  exact (unit_product_iff hp hu).mpr (Precise_quotient hp hb hz.neg)

end
end Erdos52.Sample
end SourceDirection

/- Erdos52/Readings.lean -/
section SourceReadings
/-! A reading is reduction of one coordinate modulo one additive
subgroup per selected row. Thresholds may be negative. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section

structure Row where
  P : Moduli
  p : ℕ
  mem : p ∈ P.places

lemma Row.prime (r : Row) : r.p.Prime := r.P.prime _ r.mem

def Row.width (r : Row) := (r.P.digits r.p : ℤ)

abbrev Rows := ℕ → Row

variable {t n m J : ℕ} {C c a θ : ℝ} {E D F Z : Finset ℚ} {Δ : ℚ → Plane}
    {I : Finset ℕ} {T : Rows} {s : Bool} {u : ℕ → ℤ} {e : ℚ}

def ker (T : Rows) (I : Finset ℕ) (s : Bool) (u : ℕ → ℤ) : AddSubgroup Plane where
  carrier := {v | ∀ l ∈ I, Precise (T l).p (u l) (coord s v)}
  zero_mem' := fun l _ => by simp [coord,Precise]
  add_mem' := by
    intro v w hv hw l hl
    rw [show coord s (v+w) = coord s v + coord s w by cases s <;> rfl]
    exact Precise.add (T l).prime (hv l hl) (hw l hl)
  neg_mem' := by
    intro v hv l hl
    rw [show coord s (-v) = -coord s v by cases s <;> rfl]
    exact (hv l hl).neg

def Low (Δ : ℚ → Plane) (T : Rows) (I : Finset ℕ) (s : Bool) (u : ℕ → ℤ) (i : ℚ) :=
  ∀ l ∈ I, padicValRat (T l).p (witness Δ s i) + (T l).width ≤ u l

def read (Δ : ℚ → Plane) (T : Rows) (E : Finset ℚ) (I : Finset ℕ)
    (s : Bool) (u : ℕ → ℤ) : Test Plane ℚ where
  ker := ker T I s u
  low := E.filter (Low Δ T I s u)

/-- All tests are on the original labels. Neither a residue class nor
a signed value appears in this transfer property. -/
def Transfer (Δ : ℚ → Plane) (T : Rows) (E : Finset ℚ) (I : Finset ℕ) (t : ℕ) (c : ℝ) :=
  ∀ s : Bool, ∀ e ∈ E, ∀ b ∈ E, ∀ x : Vec t, (∀ j, x j ∈ E) →
    (∀ l ∈ I, Rule Δ s e b x (T l).P (T l).p) →
    ∃ l ∈ I, c ≤ (T l).P.measure.prob (Rule Δ s e b x (T l).P)

def Record (T : Rows) (I : Finset ℕ) (C : ℝ) (e : ℚ) (D : Finset ℚ) :=
  ∀ i ∈ D, ∀ l ∈ I, Within (T l).P C e i ∧
    padicValRat (T l).p i = padicValRat (T l).p e

lemma hit {b i : ℚ} (h : Low Δ T I s u b)
    (heq : Δ i - Δ b ∈ ker T I s u) (l : ℕ) (hl : l ∈ I) :
    Precise (T l).p (padicValRat (T l).p (witness Δ s b) + (T l).P.digits (T l).p)
      (witness Δ s i - witness Δ s b) := by
  have hz : Precise (T l).p (u l) (coord s (Δ i - Δ b)) := heq l hl
  rw [show coord s (Δ i - Δ b) = witness Δ s i - witness Δ s b by cases s <;> rfl] at hz
  exact hz.imp_right (fun hv => (h l hl).trans hv)

lemma has_fiber (hmul : ∀ i ∈ E, mulOverlap Z n θ i) (hfit : ∀ i ∈ E, Fit Δ i)
    (hf : F.Nonempty) (hsub : F ⊆ E) (he : e ∈ E) (hr : Record T I C e F)
    (hlo : ∀ i ∈ F, Low Δ T I s u i)
    (hsame : ∀ i ∈ F, ∀ b ∈ F, Δ i - Δ b ∈ ker T I s u)
    (hI : (I.card:ℝ) ≤ (n:ℝ)^(a/4)) (ht : Transfer Δ T E I t c) :
    Nonempty (Fiber Z F (witness Δ (!s)) n t a θ C c) := by
  obtain ⟨b,hb⟩ := hf
  have he' := (hmul e he).1
  have hb' := witness_ne s (hmul b (hsub hb)).1 (hfit b (hsub hb))
  refine ⟨⟨label s e,ratio s e * witness Δ s b,(ratio s e)⁻¹,
    inv_pos.mpr (ratio_positive s he'),?_,fun i hi => label_overlap s he' (hmul i (hsub hi)),
    I.image (fun l => (T l).P),(Nat.cast_le.mpr card_image_le).trans hI,?_⟩⟩
  · intro i _ j _ h
    exact (div_left_inj' he'.ne').mp (ratio_injective s h)
  · intro x hx
    have hxe (j : Fin t) := hsub (hx j)
    obtain ⟨l,hl,hs⟩ := ht s e he b (hsub hb) x hxe
      (fun l hl j => ⟨(hr _ (hx j) l hl).2,
        hit (hlo b hb) (hsame _ (hx j) b hb) l hl⟩)
    refine ⟨(T l).P,mem_image_of_mem _ hl,bounded s he'
      (fun j => ⟨(hmul _ (hxe j)).1,(hr _ (hx j) l hl).1⟩),hs.trans ?_⟩
    apply Weights.mono
    intro p hp h j
    exact rule_close ((T l).P.prime _ hp) he' hb' (hmul _ (hxe j)).1 (hfit _ (hxe j))
      (h j).1 (h j).2

end
end Erdos52.Sample
end SourceReadings

/- Erdos52/OnlineChoice.lean -/
section SourceOnlineChoice
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section


/-! A deterministic online choice of the sampled prime. Each test
accrues a multiplicative penalty for a hit of low predicted mass.
The sum of all penalties grows by at most a factor of two per row. -/

abbrev TestRule := Moduli → ℕ → Prop
abbrev Policy := List Row → (P : Moduli) → {p : ℕ // p ∈ P.places}

def history (T : Rows) : ℕ → List Row
  | 0 => []
  | i+1 => T i :: history T i

def Follows (g : Policy) (T : Rows) (m : ℕ) :=
  ∀ i < m, (T i).p = (g (history T i) (T i).P).val

namespace Online
variable {R : Finset TestRule} {L : ℝ} {P : Moduli} {m : ℕ} {T : Rows}

def rare (L : ℝ) (u : TestRule) (P : Moduli) (p : ℕ) :=
  u P p ∧ P.measure.prob (u P) < L⁻¹

def hits (L : ℝ) (u : TestRule) : List Row → ℕ
  | [] => 0
  | r :: h => hits L u h + if rare L u r.P r.p then 1 else 0

def cost (R : Finset TestRule) (L : ℝ) (h : List Row) :=
  ∑ u ∈ R, L^(hits L u h)

def mass (R : Finset TestRule) (L : ℝ) (h : List Row) (P : Moduli) (p : ℕ) :=
  ∑ u ∈ R, if rare L u P p then L^(hits L u h) else 0

lemma rare_prob (hL : 0 < L) (u : TestRule) (P : Moduli) :
    P.measure.prob (rare L u P) ≤ L⁻¹ := by
  by_cases ht : P.measure.prob (u P) < L⁻¹
  · exact (P.measure.mono fun _ _ h => h.1).trans ht.le
  · have he : rare L u P = fun _ => False := by funext; simp [rare,ht]
    rw [he]
    simp [Weights.prob,hL.le]

lemma choose_one (R : Finset TestRule) (hL : 0 < L) (h : List Row) (P : Moduli) :
    ∃ p ∈ P.places, mass R L h P p ≤ L⁻¹ * cost R L h := by
  have he : (∑ p ∈ P.places, P.measure.w p * mass R L h P p) ≤
      ∑ p ∈ P.places, P.measure.w p * (L⁻¹ * cost R L h) := by
    conv_rhs => rw [← sum_mul,show (∑ p ∈ P.places, P.measure.w p) = 1 from P.measure.total,one_mul]
    unfold mass cost
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro u _
    apply le_trans _ (mul_le_mul_of_nonneg_right (rare_prob hL u P)
      (pow_nonneg hL.le (hits L u h)))
    unfold Weights.prob
    rw [sum_mul]
    apply sum_le_sum
    intro p _
    split <;> simp
  obtain ⟨p,hp,hle⟩ := exists_le_of_sum_le P.some_place he
  exact ⟨p,hp,le_of_mul_le_mul_left hle (div_pos (P.wt_pos p hp) P.total_pos)⟩

def choose (R : Finset TestRule) (hL : 0 < L) : Policy :=
  fun h P => ⟨(choose_one R hL h P).choose,(choose_one R hL h P).choose_spec.1⟩

lemma cost_step (hL : 0 < L) (h : List Row) (r : Row)
    (hsel : r.p = (choose R hL h r.P).val) :
    cost R L (r :: h) ≤ 2 * cost R L h := by
  have hmass : mass R L h r.P r.p ≤ L⁻¹ * cost R L h := by
    rw [hsel]
    exact (choose_one R hL h r.P).choose_spec.2
  calc
    _ ≤ cost R L h + L * mass R L h r.P r.p := by
      unfold cost mass
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro u _
      rw [hits]
      split
      · rw [pow_succ']
        exact le_add_of_nonneg_left (by positivity)
      · simp
    _ ≤ cost R L h + L*(L⁻¹ * cost R L h) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hL.le)
    _ = _ := by rw [mul_inv_cancel_left₀ hL.ne',two_mul]

lemma cost_bound (hL : 0 < L) (hf : Follows (choose R hL) T m) :
    cost R L (history T m) ≤ 2^m * (R.card:ℝ) := by
  induction m with
  | zero => simp [cost,history,hits]
  | succ i ih =>
    rw [history,pow_succ',mul_assoc]
    exact (cost_step hL _ _ (hf i (by omega))).trans (mul_le_mul_of_nonneg_left
      (ih (fun j hj => hf j (by omega))) (by norm_num))

end Online

end
end Erdos52.Sample
end SourceOnlineChoice

/- Erdos52/OnlineTransfer.lean -/
section SourceOnlineTransfer
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section


/-! Every sequence of moduli may be chosen adaptively. The policy has
the transfer property along all resulting paths, for all large row sets. -/

namespace Online
variable {R : Finset TestRule} {L : ℝ} {m t n q : ℕ} {T : Rows}
    {E : Finset ℚ} {Δ : ℚ → Plane} {I : Finset ℕ}

lemma count_hits (T : Rows) (u : TestRule) (L : ℝ) (m : ℕ) :
    hits L u (history T m) =
      ((range m).filter fun i => rare L u (T i).P (T i).p).card := by
  rw [card_filter]
  induction m with
  | zero => simp [history,hits]
  | succ m ih => rw [sum_range_succ,history,hits,ih]

lemma force (hL : 1 ≤ L) (hL' : 0 < L)
    (hf : Follows (choose R hL') T m) (hbig : 2^m * (R.card:ℝ) < L^q)
    (hI : I ⊆ range m) (hi : q ≤ I.card) {u : TestRule} (hu : u ∈ R)
    (h : ∀ l ∈ I, u (T l).P (T l).p) :
    ∃ l ∈ I, L⁻¹ ≤ (T l).P.measure.prob (u (T l).P) := by
  by_contra! hz
  have he : q ≤ hits L u (history T m) := by
    rw [count_hits]
    exact hi.trans (card_le_card fun i hmem => mem_filter.mpr
      ⟨hI hmem,h i hmem,hz i hmem⟩)
  have ht : L^hits L u (history T m) ≤ cost R L (history T m) :=
    single_le_sum (f := fun v => L^hits L v (history T m))
      (fun _ _ => by positivity) hu
  exact hbig.not_ge ((pow_le_pow_right₀ hL he).trans (ht.trans (cost_bound hL' hf)))

def tests (E : Finset ℚ) (Δ : ℚ → Plane) (t : ℕ) : Finset TestRule :=
  (univ : Finset (Bool × E × E × (Fin t → E))).image fun a =>
    Rule Δ a.1 a.2.1.val a.2.2.1.val (fun j => (a.2.2.2 j).val)

lemma member {s : Bool} {e b : ℚ} {x : Vec t} (he : e ∈ E) (hb : b ∈ E)
    (hx : ∀ j, x j ∈ E) :
    Rule Δ s e b x ∈ tests E Δ t := by
  exact mem_image.mpr ⟨(s,⟨e,he⟩,⟨b,hb⟩,fun j => ⟨x j,hx j⟩),mem_univ _,rfl⟩

lemma size (hn : 2 ≤ n) (he : E.card ≤ n) :
    (tests E Δ t).card ≤ n^(t+3) := by
  unfold tests
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_coe]
  calc
    _ ≤ n*(n*(n*n^t)) := by gcongr
    _ = _ := by ring

theorem simultaneous (hn : 2 ≤ n) (he : E.card ≤ n) (hL : 1 ≤ L)
    (hL' : 0 < L) (hf : Follows (choose (tests E Δ t) hL') T m)
    (hbig : 2^m * (n:ℝ)^(t+3) < L^q) (hI : I ⊆ range m) (hi : q ≤ I.card) :
    Transfer Δ T E I t L⁻¹ := by
  have hs : ((tests E Δ t).card:ℝ) ≤ (n:ℝ)^(t+3) := by exact_mod_cast size hn he
  intro s e he b hb x hx
  exact force hL hL' hf ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt hbig)
    hI hi (member he hb hx)

end Online

end
end Erdos52.Sample
end SourceOnlineTransfer

/- Erdos52/Profiles.lean -/
section SourceProfiles
/-! Bound the number of valuation records of any list of primes on both
witness coordinates. The base of the exponential is fixed before the
primes are known. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
open Refine
noncomputable section

variable {n J : ℕ} {a η α : ℝ} {T U E : Finset ℚ} {Δ : ℚ → Plane}

def traceAt (Δ : ℚ → Plane) (P : List ℕ) (i : ℚ) :=
  (pattern P (Δ i).1,pattern P (Δ i).2)

def Profiles (E : Finset ℚ) (Δ : ℚ → Plane) (n : ℕ) (a D : ℝ) : Prop :=
  ∀ P : List ℕ, (∀ p ∈ P, Nat.Prime p) →
    ((E.image (traceAt Δ P)).card:ℝ) ≤ D^P.length * (n:ℝ)^a

lemma one_estimate (hα : 0 < α) (hn : 1 ≤ (n:ℝ)) {P : List ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (ht : T.Nonempty) (hts : T.card ≤ n^J)
    (h : ∀ x ∈ E, x ≠ 0 ∧ addOverlap T n η x) :
    ((E.image (pattern P)).card:ℝ) ≤ (base α)^P.length * (n:ℝ)^(2*(J*α+η)) := by
  have hn0 : (0:ℝ) < n := by linarith
  have hb : 0 ≤ base α := by unfold base; have := factor_pos hα; positivity
  have hz : (T.card:ℝ)^α ≤ (n:ℝ)^((J:ℝ)*α) := by
    rw [Real.rpow_natCast_mul hn0.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hts) hα.le
  apply (pattern_count hα hn0 hp ht h).trans
  rw [mul_add,two_mul,two_mul,Real.rpow_add hn0,Real.rpow_add hn0,Real.rpow_add hn0 η]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [pow_two]
  gcongr

theorem profiles (hα : 0 < α) (hn : 1 ≤ (n:ℝ)) (hgap : 4*(J*α+η) ≤ a)
    (ht : T.Nonempty) (hu : U.Nonempty) (hts : T.card ≤ n^J) (hus : U.card ≤ n^J)
    (h : ∀ i ∈ E, (Δ i).1 ≠ 0 ∧ (Δ i).2 ≠ 0 ∧
      addOverlap T n η (Δ i).1 ∧ addOverlap U n η (Δ i).2) :
    Profiles E Δ n a (base α ^ 2) := by
  intro P hp
  let A := E.image fun i => (Δ i).1
  let B := E.image fun i => (Δ i).2
  have h1 := one_estimate (E := A) (η := η) hα hn hp ht hts (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨(h i hi).1,(h i hi).2.2.1⟩)
  have h2 := one_estimate (E := B) (η := η) hα hn hp hu hus (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨(h i hi).2.1,(h i hi).2.2.2⟩)
  have hsub : E.image (traceAt Δ P) ⊆ A.image (pattern P) ×ˢ B.image (pattern P) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_image_of_mem (fun i => (Δ i).1) hi),
      mem_image_of_mem _ (mem_image_of_mem (fun i => (Δ i).2) hi)⟩
  have hh : ((E.image (traceAt Δ P)).card:ℝ) ≤
      ((A.image (pattern P)).card:ℝ) * (B.image (pattern P)).card := by
    rw [← Nat.cast_mul,← card_product]
    exact Nat.cast_le.mpr (card_le_card hsub)
  have hn0 : (0:ℝ) < n := by linarith
  have hb : 0 ≤ base α := by unfold base; have := factor_pos hα; positivity
  apply (hh.trans (mul_le_mul h1 h2 (by positivity) (by positivity))).trans
  rw [mul_mul_mul_comm,← pow_two,← pow_mul, mul_comm P.length, pow_mul,
    ← Real.rpow_add hn0]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)

end
end Erdos52.Digits
end SourceProfiles

/- Erdos52/ProfileCost.lean -/
section SourceProfileCost
/-! A weighted sum over sublists of the selected prime list. Reading a
specified valuation pair splits this cost exactly over the corresponding
fibers. Repeated primes are allowed. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
open Refine
noncomputable section

def reading (Δ : ℚ → Plane) (p : ℕ) (i : ℚ) :=
  (padicValRat p (Δ i).1,padicValRat p (Δ i).2)

def part (F : Finset ℚ) (f : ℚ → ℤ × ℤ) (v : ℤ × ℤ) :=
  F.filter fun i => f i = v

def cost (Δ : ℚ → Plane) (s : ℝ) (E : Finset ℚ) :
    List ℕ → List ℕ → ℝ
  | Q, [] => (E.image (traceAt Δ Q)).card
  | Q, p::P => cost Δ s E Q P + s * cost Δ s E (Q ++ [p]) P

variable {s D a : ℝ} {Δ : ℚ → Plane} {E F : Finset ℚ} {n : ℕ}

lemma cost_nonneg (hs : 0 ≤ s) (Δ : ℚ → Plane) (E : Finset ℚ) (Q P : List ℕ) :
    0 ≤ cost Δ s E Q P := by
  induction P generalizing Q with
  | nil => rw [cost]; positivity
  | cons p P ih => rw [cost]; exact add_nonneg (ih Q) (mul_nonneg hs (ih _))

lemma cost_mono (hs : 0 ≤ s) (h : F ⊆ E) (Δ : ℚ → Plane) (Q P : List ℕ) :
    cost Δ s F Q P ≤ cost Δ s E Q P := by
  induction P generalizing Q with
  | nil =>
    rw [cost,cost]
    exact Nat.cast_le.mpr (card_le_card (image_mono _ h))
  | cons p P ih =>
    rw [cost,cost]
    exact add_le_add (ih Q) (mul_le_mul_of_nonneg_left (ih _) hs)

lemma cost_bound (hs : 0 ≤ s) (h : Profiles E Δ n a D)
    (Q P : List ℕ) (hq : ∀ p ∈ Q, Nat.Prime p) (hp : ∀ p ∈ P, Nat.Prime p) :
    cost Δ s E Q P ≤ D^Q.length * (n:ℝ)^a * (1+s*D)^P.length := by
  induction P generalizing Q with
  | nil => simpa [cost] using h Q hq
  | cons p P ih =>
    have ht : ∀ p ∈ P, Nat.Prime p := fun _ hh => hp _ (List.mem_cons_of_mem _ hh)
    have hq' : ∀ v ∈ Q ++ [p], Nat.Prime v := by
      intro v hv
      rcases List.mem_append.mp hv with h|h
      · exact hq v h
      · rw [List.mem_singleton.mp h]
        exact hp _ List.mem_cons_self
    rw [cost]
    apply (add_le_add (ih Q hq ht) (mul_le_mul_of_nonneg_left (ih _ hq' ht) hs)).trans
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add,pow_succ]
    exact le_of_eq (by ring)

def tag (v : ℤ × ℤ) (u : List ℤ × List ℤ) := (v.1::u.1,v.2::u.2)

def front (u : List ℤ × List ℤ) := (u.1.headD 0,u.2.headD 0)

lemma trace_cons (Δ : ℚ → Plane) (p : ℕ) (Q : List ℕ) (i : ℚ) :
    traceAt Δ (p::Q) i = tag (reading Δ p i) (traceAt Δ Q i) := rfl

lemma part_trace (Δ : ℚ → Plane) (p : ℕ) (E : Finset ℚ) (Q : List ℕ) (v : ℤ × ℤ) :
    ((part E (reading Δ p) v).image (traceAt Δ Q)).card =
    ((E.image (traceAt Δ (p::Q))).filter fun u => front u = v).card := by
  have hi : Function.Injective (tag v) := by
    rintro ⟨x,y⟩ ⟨u,w⟩ h
    simpa [tag] using h
  rw [← card_image_of_injective _ hi,image_image]
  congr 1
  ext u
  constructor
  · intro hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,by rw [trace_cons,he]; rfl⟩,rfl⟩
  · intro hu
    obtain ⟨hu,hv⟩ := mem_filter.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    change reading Δ p i = v at hv
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hv⟩,by rw [trace_cons,hv]; rfl⟩

lemma cost_split (Δ : ℚ → Plane) (s : ℝ) (E : Finset ℚ) (p : ℕ) (Q P : List ℕ) :
    (∑ v ∈ E.image (reading Δ p), cost Δ s (part E (reading Δ p) v) Q P) =
      cost Δ s E (p::Q) P := by
  induction P generalizing Q with
  | nil =>
    simp only [cost,part_trace]
    rw [← Nat.cast_sum]
    congr 1
    symm
    apply card_eq_sum_card_fiberwise
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_image_of_mem (reading Δ p) hi
  | cons q P ih =>
    simp only [cost,sum_add_distrib,← mul_sum,ih]
    rfl

end
end Erdos52.Digits
end SourceProfileCost

/- Erdos52/Palette.lean -/
section SourcePalette
/-! A deterministic small-alphabet selection lemma. Either the heavy
values capture most of the mass, or one light fiber is favorable when
measured against the square of its remaining projection cost. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
open Refine
noncomputable section

variable {s D a : ℝ} {Δ : ℚ → Plane} {E : Finset ℚ} {n K : ℕ}

lemma take_light {N x c d : ℝ} (hs : 0 < s) (hN : 0 < N) (_hd : 0 ≤ d)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hl : x ≤ s^4*N) (hf : N*s^2*c ≤ x*d) :
    N*c^2 ≤ x*d^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < s^4*N by positivity)
  calc
    _ = (N*s^2*c)^2 := by ring
    _ ≤ (x*d)^2 := pow_le_pow_left₀ (by positivity) hf 2
    _ = x*(x*d^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)

lemma choose_group (hs : 0 < s) (hs' : s < 1) (hk : 1 ≤ (K:ℝ)*s^4)
    (he : E.Nonempty) (f : ℚ → ℤ × ℤ) (C : Finset ℚ → ℝ)
    (hn : ∀ F, 0 ≤ C F) (hm : ∀ F ⊆ E, C F ≤ C E) :
    ∃ F ⊆ E, F.Nonempty ∧ (F.image f).card ≤ K ∧
      (1-s)*E.card*(C F)^2 ≤ F.card * (C E + s * ∑ v ∈ E.image f, C (part E f v))^2 := by
  let V := E.image f
  let N : ℝ := E.card
  let w := fun v => ((part E f v).card:ℝ)
  let d := C E + s * ∑ v ∈ V, C (part E f v)
  have hN : 0 < N := Nat.cast_pos.mpr (card_pos.mpr he)
  have hc : C E ≤ d := le_add_of_nonneg_right (mul_nonneg hs.le (sum_nonneg (fun _ _ => hn _)))
  have hd : 0 ≤ d := (hn _).trans hc
  have hsum : ∑ v ∈ V, w v = N := by
    unfold w N part
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise (f := f) (s := E) (t := V)
      (fun _ h => mem_image_of_mem _ h)).symm
  let H := V.filter fun v => s^4*N ≤ w v
  have hw (v : ℤ × ℤ) : 0 ≤ w v := Nat.cast_nonneg _
  have hh : (H.card:ℝ)*(s^4*N) ≤ ∑ v ∈ H, w v := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ h => (mem_filter.mp h).2
  have hle : (∑ v ∈ H, w v) ≤ N := by
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hw _)).trans_eq hsum
  have hsize : H.card ≤ K := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ (by positivity : 0 < s^4*N)
    exact (hh.trans hle).trans (by rw [← mul_assoc]; exact le_mul_of_one_le_left hN.le hk)
  by_cases hg : (1-s)*N ≤ ∑ v ∈ H, w v
  · let F := E.filter fun i => f i ∈ H
    have hF : (1-s)*N ≤ F.card := by
      apply hg.trans
      unfold w part
      rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    have hne : F.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos (sub_pos.mpr hs') hN).trans_le hF))
    have hsub : F.image f ⊆ H := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hi).2
    refine ⟨F,filter_subset _ _,hne,(card_le_card hsub).trans hsize,?_⟩
    exact mul_le_mul hF (pow_le_pow_left₀ (hn _) ((hm F (filter_subset _ _)).trans hc) 2)
      (sq_nonneg _) (Nat.cast_nonneg _)
  · let L := V \ H
    have hl : s*N < ∑ v ∈ L, w v := by
      have ht : (∑ v ∈ L, w v) + ∑ v ∈ H, w v = N :=
        (sum_sdiff (show H ⊆ V from filter_subset _ _)).trans hsum
      linarith
    have hne : L.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty.mp hem,sum_empty] at hl
      exact (mul_pos hs hN).not_gt hl
    have hv : ∃ v ∈ L, N*s^2*C (part E f v) ≤ w v*d := by
      by_contra! h
      have hl' := sum_lt_sum_of_nonempty hne h
      rw [← sum_mul,← mul_sum] at hl'
      have hsub : (∑ v ∈ L, C (part E f v)) ≤ ∑ v ∈ V, C (part E f v) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => hn _)
      have hbound : s*(∑ v ∈ L, C (part E f v)) ≤ d :=
        (mul_le_mul_of_nonneg_left hsub hs.le).trans (le_add_of_nonneg_left (hn _))
      linarith [mul_le_mul_of_nonneg_left hbound (mul_pos hs hN).le,
        mul_le_mul_of_nonneg_right hl.le hd]
    obtain ⟨v,hv,ht⟩ := hv
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hv
    have hsmall : w v ≤ s^4*N := le_of_not_ge (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
    obtain ⟨i,hi,heq⟩ := mem_image.mp hi
    have hsub : (part E f v).image f ⊆ {v} := by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact mem_singleton.mpr (mem_filter.mp hx).2
    have hk1 : 1 ≤ K := by
      by_contra! h
      rw [show K = 0 by omega] at hk
      norm_num at hk
    refine ⟨part E f v,filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,heq⟩⟩,
      (card_le_card hsub).trans (by simpa using hk1),?_⟩
    apply le_trans _ (take_light hs hN hd (hn _) (hw _) hsmall ht)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hN.le (by linarith)) (sq_nonneg _)

theorem select_palette (hs : 0 < s) (hs' : s < 1) (hk : 1 ≤ (K:ℝ)*s^4)
    (Δ : ℚ → Plane) (P : List ℕ) (he : E.Nonempty) :
    ∃ F ⊆ E, F.Nonempty ∧ (∀ p ∈ P, (F.image (reading Δ p)).card ≤ K) ∧
      (1-s)^P.length*E.card ≤ F.card*(cost Δ s E [] P)^2 := by
  induction P generalizing E with
  | nil =>
    refine ⟨E,Subset.rfl,he,by simp,?_⟩
    have hc : (1:ℝ) ≤ cost Δ s E [] [] := by
      rw [cost]
      exact_mod_cast (show 1 ≤ (E.image (traceAt Δ [])).card from card_pos.mpr (he.image _))
    simpa only [List.length_nil,pow_zero,one_mul] using
      le_mul_of_one_le_right (Nat.cast_nonneg E.card : (0:ℝ) ≤ _)
        (one_le_pow₀ (n := 2) hc)
  | cons p P ih =>
    obtain ⟨F,hf,hne,hk',hg⟩ := choose_group hs hs' hk he (reading Δ p)
      (fun A => cost Δ s A [] P) (fun _ => cost_nonneg hs.le _ _ _ _)
      (fun _ h => cost_mono hs.le h _ _ _)
    rw [cost_split] at hg
    obtain ⟨A,ha,hne',hv,hl⟩ := ih hne
    refine ⟨A,ha.trans hf,hne',?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with heq|h'
      · subst q
        exact (card_le_card (image_mono _ ha)).trans hk'
      · exact hv q h'
    · have hF : (0:ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr hne)
      have hs0 : 0 < 1-s := sub_pos.mpr hs'
      apply le_of_mul_le_mul_right _ hF
      rw [List.length_cons,pow_succ,cost]
      have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ (1-s)*E.card by positivity)
      have h2 := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg A.card : (0:ℝ) ≤ _)
      simp only [List.nil_append] at *
      linarith

end
end Erdos52.Digits
end SourcePalette

/- Erdos52/SeparatedPairs.lean -/
section SourceSeparatedPairs
/-! A sufficient local separation condition. These counts do not involve
the auxiliary translation sets or their cardinalities. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Refine
noncomputable section

variable {Δ : ℚ → Plane} {R : Finset (Test Plane ℚ)} {W E : Finset ℚ}
    {Q M A : ℝ} {k : ℕ}

def high (Δ : ℚ → Plane) (F : Finset ℚ) (r : Test Plane ℚ) :=
  F.filter fun i => Δ i ∈ r.ker

def separated (Δ : ℚ → Plane) (F : Finset ℚ) (r : Test Plane ℚ) : ℝ :=
  ((F ∩ r.low).card:ℝ) * (high Δ F r).card

def ManyPairs (Δ : ℚ → Plane) (R : Finset (Test Plane ℚ)) (F : Finset ℚ) : Prop :=
  (F.card:ℝ)^2 ≤ 8 * ∑ r ∈ R, separated Δ F r

lemma useful_test (hM : 0 < M) (hc : 8*(R.card:ℝ) ≤ M) (hw : (0:ℝ) < W.card)
    (h : ManyPairs Δ R W) :
    ∃ r ∈ R, (W.card:ℝ) ≤ M*(W ∩ r.low).card ∧ (W.card:ℝ) ≤ M*(high Δ W r).card := by
  unfold ManyPairs at h
  have hr : R.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
    nlinarith
  obtain ⟨r,hr,hmax⟩ := R.exists_max_image (separated Δ W) hr
  have hmax' := sum_le_sum (s := R) hmax
  rw [sum_const,nsmul_eq_mul] at hmax'
  have hh : (W.card:ℝ)^2 ≤ M*separated Δ W r := by
    calc
      _ ≤ 8*((R.card:ℝ)*separated Δ W r) := h.trans (by gcongr)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (by unfold separated; positivity)
  have h1 : ((W ∩ r.low).card:ℝ) ≤ W.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have h2 : ((high Δ W r).card:ℝ) ≤ W.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  unfold separated at hh
  refine ⟨r,hr,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hw
    rw [← pow_two,mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hM.le)
  · apply le_of_mul_le_mul_right _ hw
    rw [← pow_two,mul_assoc,mul_comm ((high Δ W r).card:ℝ)]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) hM.le)

def SeparatedBlocks (Δ : ℚ → Plane) (E : Finset ℚ) (R : Finset (Test Plane ℚ))
    (Q M : ℝ) (k : ℕ) : Prop :=
  ∀ F ⊆ E, Q^49 ≤ (F.card:ℝ) → ∃ (W : Finset ℚ) (A : ℝ), W ⊆ F ∧
    M*Q^46 ≤ A ∧ M^k*A ≤ (W.card:ℝ) ∧
    ∀ D ⊆ W, A ≤ (D.card:ℝ) → ManyPairs Δ R D

theorem cuts_of_pairs (hQ : 0 < Q) (hM : 1 ≤ M) (hc : 8*(R.card:ℝ) ≤ M)
    (h : SeparatedBlocks Δ E R Q M k) : Blocks Δ E R Q k := by
  intro F hf hl
  obtain ⟨W,A,hs,hA,hW,hD⟩ := h F hf hl
  have hM' : 0 < M := by linarith
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA
  refine ⟨W,A,M,hs,ha.le,hM,hW,?_⟩
  intro D hd he
  obtain ⟨r,hr,h1,h2⟩ := useful_test hM' hc (ha.trans_le he) (hD D hd he)
  exact ⟨r,hr,le_of_mul_le_mul_left (hA.trans (he.trans h1)) hM',h2⟩

/-- A finite obstruction for candidate quotient labels. The signed
count on each record and the pair separation are independent inputs. -/
theorem no_table {T U : Finset ℚ} {n J m : ℕ} {η θ a : ℝ}
    (ht : T.Nonempty) (hu : U.Nonempty) (hts : T.card ≤ n^J) (hus : U.card ≤ n^J)
    (hn : 1 < (n:ℝ)) (hk : 2*J < a*(k:ℝ)) (hQ : 4 ≤ (n:ℝ)^a)
    (hq : 2 ≤ (n:ℝ)^(a-2*η)) (he : ((n:ℝ)^a)^50 ≤ (E.card:ℝ))
    (h : ∀ i ∈ E, addOverlap T n η (Δ i).1 ∧ addOverlap U n η (Δ i).2)
    (hm : 1 ≤ M) (hc : 8*(R.card:ℝ) ≤ M) (hs : M^k ≤ (n:ℝ)^a)
    (hgap : (J:ℝ)+(2*2^(m+1)*θ+a/2)+2^(m+1)*η ≤ 2^m*a)
    (hlo : ∀ r ∈ R, r.low ⊆ E) (hsum : ∀ r ∈ R, SparseRead Δ r n m a θ) :
    ¬ SeparatedBlocks Δ E R ((n:ℝ)^a) M k := by
  have hthin := thin_of_sparse hn.le ht hu hts hus hgap
    (fun r hr i hi => h i (hlo r hr hi)) hsum
  have hcount : (R.card:ℝ) ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) R.card]
  exact fun hb => obstruction ht hu hts hus hn hk hQ hq he h hm hcount hs hthin
    (cuts_of_pairs (by linarith) hm hc hb)

end
end Erdos52.Refine
end SourceSeparatedPairs

/- Erdos52/Intersection.lean -/
section SourceIntersection
/-! An alternative reduction of Estimate I to a statement that only
mentions popular dilations, bounded valuation profiles, and residue tests.
It has no additive auxiliary sets in its hypotheses. The extraction of
the tests is a remaining arithmetic input. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Refine Digits

def ResidueExtraction : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/100 →
    ∀ θ : ℝ, 0 < θ → θ ≤ a/1000 → ∀ J : ℕ, 1 ≤ J →
    ∀ D : ℝ, 0 < D → ∀ k m : ℕ, 1 ≤ k →
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z E : Finset ℚ,
      Z.Nonempty → Positive Z → Z.card ≤ n^J → (n:ℝ)^(100*a) < E.card →
      (∀ i ∈ E, mulOverlap Z n θ i) →
      ∀ Δ : ℚ → Plane, (∀ i ∈ E, (Δ i).2 ≠ 0 ∧ (Δ i).1 = i*(Δ i).2) →
        Profiles E Δ n a D →
      ∃ (F : Finset ℚ) (R : Finset (Test Plane ℚ)) (M : ℝ),
        F ⊆ E ∧ ((n:ℝ)^a)^50 ≤ (F.card:ℝ) ∧ 1 ≤ M ∧ 8*R.card ≤ M ∧
        M^k ≤ (n:ℝ)^a ∧ (∀ r ∈ R, r.low ⊆ F) ∧
        (∀ r ∈ R, SparseRead Δ r n m a θ) ∧ SeparatedBlocks Δ F R ((n:ℝ)^a) M k

lemma Refine.lengths {a θ η : ℝ} (ha : 0 < a) (ht : θ ≤ a/1000) (he : η ≤ a/100)
    (J : ℕ) : ∃ k m : ℕ, 1 ≤ k ∧ 2*(J:ℝ) < a*(k:ℝ) ∧
      (J:ℝ)+(2*2^(m+1)*θ+a/2)+2^(m+1)*η ≤ 2^m*a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(J:ℝ)/a)
  have h := (div_lt_iff₀ ha).mp hk
  have hk' : 1 ≤ k := Nat.cast_pos.mp ((by positivity : 0 ≤ 2*(J:ℝ)/a).trans_lt hk)
  have hc : 0 < a - 4*θ - 2*η := by linarith
  obtain ⟨m,hm⟩ := exists_nat_ge (((J:ℝ)+a/2)/(a-4*θ-2*η))
  have hm' : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hh := (div_le_iff₀ hc).mp (hm.trans hm')
  refine ⟨k,m,hk',by linarith,?_⟩
  rw [pow_succ]
  linarith

set_option maxHeartbeats 800000 in
theorem intersection_of_extraction (hex : ResidueExtraction) : IntersectionEstimate := by
  intro δ hd hd1 η θ _ hη ht hθ J hJ
  let a := δ/100
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1/100 := by unfold a; linarith
  have ht' : θ ≤ a/1000 := by unfold a; linarith
  have he' : η ≤ a/100 := by unfold a; linarith
  let α := a/(8*J)
  have hJ0 : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have hα : 0 < α := by unfold α; positivity
  have hgap : 4*(J*α+η) ≤ a := by
    have h : α*(8*(J:ℝ)) = a := div_mul_cancel₀ _ (by positivity)
    linarith
  have hd' : 0 < base α ^ 2 := by unfold base; have := factor_pos hα; positivity
  obtain ⟨k,m,hk,hk',hs⟩ := Refine.lengths ha ht' he' J
  obtain ⟨N,hN⟩ := hex a ha ha1 θ ht ht' J hJ _ hd' k m hk
  obtain ⟨P,hP⟩ := Parameters.eventually_large (by norm_num : (0:ℝ) ≤ 4) ha
  obtain ⟨Q,hQ⟩ := Parameters.eventually_large (by norm_num : (0:ℝ) ≤ 2)
    (show 0 < a-2*η by linarith)
  refine ⟨N+P+Q+2,?_⟩
  intro n hn Z hz hp hz' U V hu hv hu' hv' E hE
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  by_contra! hlarge
  have hlarge' : (n:ℝ)^(100*a) < E.card := by
    rwa [show 100*a = δ by unfold a;ring]
  have hol (i : ℚ) (hi : i ∈ E) := (hE i hi).2
  choose! b hb hb' hb'' using hol
  let Δ := fun i : ℚ => (i*b i,b i)
  have hprof : Profiles E Δ n a (base α ^ 2) :=
    profiles (Δ := Δ) (E := E) hα hn1.le hgap hu hv hu' hv' (fun i hi =>
      ⟨mul_ne_zero (hE i hi).1.1.ne' (hb i hi),hb i hi,hb'' i hi,hb' i hi⟩)
  obtain ⟨F,R,M,hf,hsize,hm,hc,hmk,hlo,hsum,hpair⟩ :=
    hN n (by omega) Z E hz hp hz' hlarge' (fun i hi => (hE i hi).1) Δ
      (fun i hi => ⟨hb i hi,rfl⟩) hprof
  exact no_table (Δ := Δ) (R := R) hu hv hu' hv' hn1 hk' (hP n (by omega)) (hQ n (by omega)) hsize
    (fun i hi => ⟨hb'' i (hf hi),hb' i (hf hi)⟩) hm hc hmk hs hlo hsum hpair

theorem integer_sum_product_of_extraction_and_cover
    (hex : ResidueExtraction) (gp : CommonPrimeSupportGeneralPosition) : IntegerSumProduct :=
  integer_sum_product_of_intersection_and_cover (intersection_of_extraction hex) gp

end Erdos52
end SourceIntersection

/- Erdos52/SmallAlphabet.lean -/
section SourceSmallAlphabet
/-! Uniform alphabet size for any list of at most B log₂ n primes.
This is the only property of the witnesses needed at the entry to the
sampling and congruence portion of the argument. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Refine
namespace Digits
noncomputable section

variable {a B D s : ℝ} {n K : ℕ} {Δ : ℚ → Plane} {E : Finset ℚ}

def Alphabet (E : Finset ℚ) (Δ : ℚ → Plane) (n : ℕ) (a B : ℝ) (K : ℕ) : Prop :=
  ∀ F ⊆ E, F.Nonempty → ∀ P : List ℕ,
    (∀ p ∈ P, Nat.Prime p) → (P.length:ℝ) ≤ B*Real.logb 2 n →
    ∃ A ⊆ F, (F.card:ℝ) ≤ A.card * (n:ℝ)^(3*a) ∧
      ∀ p ∈ P, (A.image (reading Δ p)).card ≤ K

lemma choose_price (ha : 0 < a) (hb : 0 < B) (hd : 0 < D) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (1+s*D)^2 ≤ (1-s)*(2:ℝ)^(a/B) := by
  let r := (2:ℝ)^(a/B)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have hr0 : 0 < r := by linarith
  let s := min (1/2) ((r-1)/(D^2+2*D+r))
  have hs : 0 < s := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hs' : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht := (le_div_iff₀ (by positivity : 0 < D^2+2*D+r)).mp
    (show s ≤ (r-1)/(D^2+2*D+r) from min_le_right _ _)
  refine ⟨s,hs,hs',?_⟩
  change (1+s*D)^2 ≤ (1-s)*r
  linarith [mul_le_mul_of_nonneg_right (show s^2 ≤ s by nlinarith) (sq_nonneg D)]

lemma price_power {l : ℕ} (ha : 0 < a) (hb : 0 < B) (hn : 1 ≤ (n:ℝ))
    (hl : (l:ℝ) ≤ B*Real.logb 2 n) :
    ((2:ℝ)^(a/B))^l ≤ (n:ℝ)^a := by
  have hn0 : (0:ℝ) < n := by linarith
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mp
  rw [Real.logb_rpow (by norm_num) (by norm_num),Real.logb_rpow_eq_mul_logb_of_pos hn0]
  exact (mul_le_mul_of_nonneg_left hl (div_pos ha hb).le).trans
    (le_of_eq (by rw [← mul_assoc,div_mul_cancel₀ _ hb.ne']))

lemma palette_bound (ha : 0 < a) (hb : 0 < B) (_hd : 0 < D)
    (hs : 0 < s) (hs' : s < 1) (hk : 1 ≤ (K:ℝ)*s^4)
    (hc : (1+s*D)^2 ≤ (1-s)*(2:ℝ)^(a/B)) (hn : 1 ≤ (n:ℝ))
    (hp : Profiles E Δ n a D) : Alphabet E Δ n a B K := by
  intro F hf hne P hprime hl
  have hp' : Profiles F Δ n a D := fun P hh =>
    (Nat.cast_le.mpr (card_le_card (image_mono _ hf))).trans (hp P hh)
  obtain ⟨A,hA,_,hv,hlow⟩ := select_palette hs hs' hk Δ P hne
  refine ⟨A,hA,?_,hv⟩
  have hcost := cost_bound hs.le hp' [] P (by simp) hprime
  rw [List.length_nil,pow_zero,one_mul] at hcost
  have hprice : ((1+s*D)^P.length)^2 ≤ (1-s)^P.length*(n:ℝ)^a := by
    rw [← pow_mul,mul_comm P.length,pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) hc P.length).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (price_power ha hb hn hl)
      (pow_nonneg (sub_pos.mpr hs').le _)
  have hcost' := pow_le_pow_left₀ (cost_nonneg hs.le Δ F [] P) hcost 2
  rw [mul_pow] at hcost'
  have hh := hcost'.trans (mul_le_mul_of_nonneg_left hprice (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (pow_pos (sub_pos.mpr hs') P.length)
  apply (hlow.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))).trans
  have hn0 : (0:ℝ) < n := by linarith
  rw [show 3*a = a+a+a by ring,Real.rpow_add hn0,Real.rpow_add hn0]
  exact le_of_eq (by ring)

theorem alphabet_uniform (ha : 0 < a) (hb : 0 < B) (hd : 0 < D) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ E Δ, Profiles E Δ n a D →
      Alphabet E Δ n a B K := by
  obtain ⟨s,hs,hs',hc⟩ := choose_price ha hb hd
  obtain ⟨k,hk⟩ := exists_nat_ge (1/s^4)
  refine ⟨k+2,by omega,?_⟩
  have hk' : 1 ≤ ((k+2:ℕ):ℝ)*s^4 := by
    rw [← div_le_iff₀ (by positivity)]
    exact hk.trans (Nat.cast_le.mpr (by omega))
  exact fun _ hn _ _ hp => palette_bound ha hb hd hs hs' hk' hc hn hp

end
end Digits
open Digits

/-- A version of the remaining input with the alphabet constant chosen
after the allowed number of prime readings has been fixed. -/
def BoundedAlphabetExtraction : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/100 →
    ∀ θ : ℝ, 0 < θ → θ ≤ a/1000 → ∀ J : ℕ, 1 ≤ J →
    ∀ k m : ℕ, 1 ≤ k → ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ, 2 ≤ K →
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z E : Finset ℚ,
      Z.Nonempty → Positive Z → Z.card ≤ n^J → (n:ℝ)^(100*a) < E.card →
      (∀ i ∈ E, mulOverlap Z n θ i) →
      ∀ Δ : ℚ → Plane, (∀ i ∈ E, (Δ i).2 ≠ 0 ∧ (Δ i).1 = i*(Δ i).2) →
        Alphabet E Δ n a B K →
      ∃ (F : Finset ℚ) (R : Finset (Test Plane ℚ)) (M : ℝ),
        F ⊆ E ∧ ((n:ℝ)^a)^50 ≤ (F.card:ℝ) ∧ 1 ≤ M ∧ 8*R.card ≤ M ∧
        M^k ≤ (n:ℝ)^a ∧ (∀ r ∈ R, r.low ⊆ F) ∧
        (∀ r ∈ R, SparseRead Δ r n m a θ) ∧ SeparatedBlocks Δ F R ((n:ℝ)^a) M k

theorem extraction_of_alphabet (hex : BoundedAlphabetExtraction) : ResidueExtraction := by
  intro a ha ha' θ ht ht' J hJ D hd k m hk
  obtain ⟨B,hB,h⟩ := hex a ha ha' θ ht ht' J hJ k m hk
  obtain ⟨K,hK,hk'⟩ := alphabet_uniform ha hB hd
  obtain ⟨N,hN⟩ := h K hK
  refine ⟨N+1,?_⟩
  intro n hn Z E hz hp hsize he hmul Δ heq hprof
  exact hN n (by omega) Z E hz hp hsize he hmul Δ heq
    (hk' n (by exact_mod_cast (show 1 ≤ n by omega)) E Δ hprof)

theorem integer_sum_product_of_alphabet_and_cover
    (hex : BoundedAlphabetExtraction) (gp : CommonPrimeSupportGeneralPosition) :
    IntegerSumProduct :=
  integer_sum_product_of_extraction_and_cover (extraction_of_alphabet hex) gp

end Erdos52
end SourceSmallAlphabet

/- Erdos52/LowReading.lean -/
section SourceLowReading
/-! Pass from exact sampled exponents on each class to a simultaneous
signed count on every fiber. The center may lie outside the fiber. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence
noncomputable section
variable {n m J t : ℕ} {C c a θ : ℝ} {E D F L Z : Finset ℚ} {Δ : ℚ → Plane}
    {I : Finset ℕ} {T : Rows} {s : Bool} {u : ℕ → ℤ} {e : ℚ}

def Covered (E L : Finset ℚ) (T : Rows) (I : Finset ℕ) (C Q : ℝ) :=
  ∃ W : Finset (Finset ℚ), (W.card:ℝ) ≤ Q^5 ∧ L ⊆ W.biUnion id ∧
    ∀ D ∈ W, D ⊆ E ∧ ∃ e ∈ E, Record T I C e D

lemma Covered.sub {Q : ℝ} (h : Covered E L T I C Q) : L ⊆ E := by
  obtain ⟨W,_,hw,hr⟩ := h
  intro i hi
  obtain ⟨D,hD,hi⟩ := mem_biUnion.mp (hw hi)
  exact (hr D hD).1 hi

lemma sparse_read (hcount : UniformCount n J (2^(m+1)) θ (a/4) C c)
    (hn : 0 < (n:ℝ)) (hz : Z.Nonempty) (hp : Positive Z) (hsize : Z.card ≤ n^J)
    (hmul : ∀ i ∈ E, mulOverlap Z n θ i) (hfit : ∀ i ∈ E, Fit Δ i)
    (hI : (I.card:ℝ) ≤ (n:ℝ)^(a/4)) (ht : Transfer Δ T E I (2^(m+1)) c)
    (hcover : Covered E L T I C ((n:ℝ)^a)) (s : Bool) (u : ℕ → ℤ) :
    SparseRead Δ (read Δ T L I s u) n m a θ := by
  let r := read Δ T L I s u
  obtain ⟨W,hW,hw,hr⟩ := hcover
  refine ⟨W.image (fun D => D ∩ r.low),(Nat.cast_le.mpr card_image_le).trans hW,?_,?_⟩
  · intro i hi
    obtain ⟨D,hD,h⟩ := mem_biUnion.mp (hw (mem_filter.mp hi).1)
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hD,mem_inter.mpr ⟨h,hi⟩⟩
  · intro V hV
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hV
    refine ⟨inter_subset_right,?_⟩
    intro z
    let F := (D ∩ r.low).filter fun i => QuotientAddGroup.mk (Δ i) = z
    obtain ⟨hsub,e,he,hrec⟩ := hr _ hD
    have hd : F ⊆ D := (filter_subset _ _).trans inter_subset_left
    have hl : F ⊆ r.low := (filter_subset _ _).trans inter_subset_right
    have h : Sparse F (witness Δ (!s)) n m a θ := by
      apply sparse_of_fiber hcount hz hp hsize hn
      intro hf
      apply has_fiber hmul hfit hf (hd.trans hsub) he
        (fun i hi => hrec i (hd hi)) (fun i hi => (mem_filter.mp (hl hi)).2) _ hI ht
      intro i hi b hb
      exact QuotientAddGroup.eq_iff_sub_mem.mp
        ((mem_filter.mp hi).2.trans (mem_filter.mp hb).2.symm)
    cases s
    · exact Or.inl h
    · exact Or.inr h

def Sampled (E : Finset ℚ) (Δ : ℚ → Plane) (r : Test Plane ℚ) (n t : ℕ)
    (a C c : ℝ) :=
  ∃ (T : Rows) (I : Finset ℕ) (L : Finset ℚ) (s : Bool) (u : ℕ → ℤ),
    (I.card:ℝ) ≤ (n:ℝ)^(a/4) ∧ Transfer Δ T E I t c ∧
    Covered E L T I C ((n:ℝ)^a) ∧ r = read Δ T L I s u

lemma Sampled.low {r : Test Plane ℚ} (h : Sampled E Δ r n t a C c) : r.low ⊆ E := by
  obtain ⟨T,I,L,s,u,_,_,h,rfl⟩ := h
  exact (filter_subset _ _).trans h.sub

end
end Erdos52.Sample
end SourceLowReading

/- Erdos52/Sampling.lean -/
section SourceSampling
/-! Composing the geometric and sampling inputs. In this formulation
the sampling condition has no conclusion about additive fibers, tuple
counts, or the distribution of signed sums. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Refine Congruence Sample Digits

def SamplingExtraction : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/100 →
    ∀ θ : ℝ, 0 < θ → θ ≤ a/1000 → ∀ J : ℕ, 1 ≤ J →
    ∀ k t : ℕ, 1 ≤ k → ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ, 2 ≤ K →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z E : Finset ℚ,
      Z.Nonempty → Positive Z → Z.card ≤ n^J → (n:ℝ)^(100*a) < E.card →
      (∀ i ∈ E, mulOverlap Z n θ i) →
      ∀ Δ : ℚ → Plane, (∀ i ∈ E, Fit Δ i) → Alphabet E Δ n a B K →
      ∃ (F : Finset ℚ) (R : Finset (Test Plane ℚ)) (M : ℝ),
        F ⊆ E ∧ ((n:ℝ)^a)^50 ≤ (F.card:ℝ) ∧ 1 ≤ M ∧ 8*R.card ≤ M ∧
        M^k ≤ (n:ℝ)^a ∧ (∀ r ∈ R, Sampled F Δ r n t a C c) ∧
        SeparatedBlocks Δ F R ((n:ℝ)^a) M k

theorem alphabet_of_sampling (hs : SamplingExtraction) (hc : SimultaneousCongruences) :
    BoundedAlphabetExtraction := by
  intro a ha ha' θ ht ht' J hJ k m hk
  obtain ⟨B,hB,h⟩ := hs a ha ha' θ ht ht' J hJ k (2^(m+1)) hk
  refine ⟨B,hB,?_⟩
  intro K hK
  obtain ⟨C,c,hC,hc',N,hN⟩ := h K hK
  obtain ⟨N',hN'⟩ := hc (2^(m+1)) J θ (a/4) C c ht.le (by positivity) hC hc'
  refine ⟨N+N'+1,?_⟩
  intro n hn Z E hz hp hsize he hmul Δ heq hal
  obtain ⟨F,R,M,hf,hcard,hm,hr,hpow,hread,hsep⟩ :=
    hN n (by omega) Z E hz hp hsize he hmul Δ heq hal
  refine ⟨F,R,M,hf,hcard,hm,hr,hpow,fun r h => (hread r h).low,?_,hsep⟩
  intro r h
  obtain ⟨T,I,L,s,u,hI,htr,hcov,rfl⟩ := hread r h
  exact sparse_read (hN' n (by omega)) (by exact_mod_cast (show 0 < n by omega))
    hz hp hsize (fun i hi => hmul i (hf hi)) (fun i hi => heq i (hf hi)) hI htr hcov s u

theorem integer_sum_product_of_sampling_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : SamplingExtraction) : IntegerSumProduct :=
  integer_sum_product_of_alphabet_and_cover
    (alphabet_of_sampling hs (simultaneous_of_laurent gp hl)) gp

end Erdos52
end SourceSampling

/- Erdos52/BlockTable.lean -/
section SourceBlockTable
/-! A block description of the sampling lemma. An identifier at depth
j encodes the entire response prefix before block j. Only the first
disagreement and the all-agreement cases are needed. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Digits
noncomputable section

structure Table where
  row : Rows
  block : ℕ → Finset ℕ
  key : ℕ → ℚ → ℕ
  q : ℕ

variable {E F W : Finset ℚ} {Δ : ℚ → Plane} {d t j n : ℕ} {C c B a β : ℝ}

namespace Table
variable (H : Table)

def entry (l : ℕ) (i : ℚ) := padicValRat (H.row l).p i

def Agree (j : ℕ) (i b : ℚ) :=
  ∀ l ∈ H.block j, |H.entry l i - H.entry l b| ≤ 4*((H.row l).width-1)

def indices (d : ℕ) := (range d).biUnion H.block

structure Valid (Δ : ℚ → Plane) (E : Finset ℚ) (d t : ℕ) (C c : ℝ) : Prop where
  start : ∀ i ∈ E, ∀ b ∈ E, H.key 0 i = H.key 0 b
  finish : Set.InjOn (H.key d) (↑E : Set ℚ)
  step : ∀ j < d, ∀ i ∈ E, ∀ b ∈ E, H.key j i = H.key j b →
    H.Agree j i b → H.key (j+1) i = H.key (j+1) b
  residual : ∀ j < d, ∀ i ∈ E, ∀ b ∈ E, H.key j i = H.key j b →
    (∀ l ∈ H.block j, H.entry l i = H.entry l b) →
    ∀ l ∈ H.block j, Within (H.row l).P C b i
  tests : ∀ j < d, ∀ I ⊆ H.block j, H.q ≤ I.card → Transfer Δ H.row E I t c

structure Budget (d n : ℕ) (B a β : ℝ) : Prop where
  pos : 0 < H.q
  short : (H.q:ℝ) ≤ β*Real.logb 2 n
  size : ∀ j < d, (d:ℝ)*(H.block j).card ≤ B*Real.logb 2 n
  few : ∀ j < d, ((H.block j).card:ℝ) ≤ (n:ℝ)^(a/4)

variable {H}

lemma Valid.restrict (h : H.Valid Δ E d t C c) (hf : F ⊆ E) :
    H.Valid Δ F d t C c := by
  refine ⟨fun i hi b hb => h.start i (hf hi) b (hf hb),
    fun _ hi _ hb => h.finish (hf hi) (hf hb),
    fun j hj i hi b hb => h.step j hj i (hf hi) b (hf hb),
    fun j hj i hi b hb => h.residual j hj i (hf hi) b (hf hb),?_⟩
  intro j hj I hI hq s e he b hb x hx
  exact h.tests j hj I hI hq s e (hf he) b (hf hb) x (fun v => hf (hx v))

lemma Budget.length (h : H.Budget d n B a β) (hd : 0 < d) :
    ((H.indices d).card:ℝ) ≤ B*Real.logb 2 n := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ) < d)
  calc
    _ ≤ (d:ℝ)*∑ j ∈ range d, ((H.block j).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) (by positivity)
    _ ≤ ∑ _j ∈ range d, B*Real.logb 2 n := by
      rw [mul_sum]
      exact sum_le_sum fun j hj => h.size j (mem_range.mp hj)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

lemma width_pos (r : Row) : 0 < r.width := by
  unfold Row.width
  exact_mod_cast r.P.positive _ r.mem

end Table
end
end Erdos52.Sample
end SourceBlockTable

/- Erdos52/SmallCodes.lean -/
section SourceSmallCodes
/-! Sparse subsets of a common alphabet. The same bound pays for
a reading and for the exception positions of a pair of responses. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
noncomputable section
variable {α : Type} {x n L δ r : ℝ} {q k : ℕ}

def codes (S : Finset α) (q : ℕ) := S.powerset.filter fun A => A.card ≤ q

lemma codes_cost (S : Finset α) (q : ℕ) (hx : 0 < x) (hx' : x ≤ 1) :
    ((codes S q).card:ℝ) ≤ (x+1)^S.card * (x⁻¹)^q := by
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hx q),← nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ A ∈ codes S q, x^A.card := sum_le_sum (fun A hA =>
      pow_le_pow_of_le_one hx.le hx' (mem_filter.mp hA).2)
    _ ≤ ∑ A ∈ S.powerset, x^A.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by simpa using sum_pow_mul_eq_add_pow x 1 S

lemma price (hn : 1 < n) (hr : 0 ≤ r) (hx : 0 ≤ x) (hb : x ≤ (2:ℝ)^r)
    (hk : (k:ℝ) ≤ L*Real.logb 2 n) : x^k ≤ n^(r*L) := by
  calc
    _ ≤ ((2:ℝ)^r)^k := pow_le_pow_left₀ hx hb _
    _ = (2:ℝ)^(r*k) := (Real.rpow_mul_natCast (by norm_num) r k).symm
    _ ≤ (2:ℝ)^(r*(L*Real.logb 2 n)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hk hr)
    _ = _ := by
      rw [show r*(L*Real.logb 2 n) = Real.logb 2 n * (r*L) by ring,
        Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_logb (by norm_num)
          (by norm_num) (by linarith : 0 < n)]

lemma powerset_price (S : Finset α) (hn : 1 < n) (h : (S.card:ℝ) ≤ L*Real.logb 2 n) :
    (S.powerset.card:ℝ) ≤ n^L := by
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  simpa using price hn (le_of_lt (by norm_num : (0:ℝ) < 1)) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num) h

lemma cheap_codes (hL : 0 < L) (hd : 0 < δ) :
    ∃ β : ℝ, 0 < β ∧ ∀ n : ℝ, 1 < n → ∀ S : Finset α,
    (S.card:ℝ) ≤ L*Real.logb 2 n → ∀ q : ℕ, (q:ℝ) ≤ β*Real.logb 2 n →
    ((codes S (4*q)).card:ℝ) ≤ n^δ := by
  let r := δ/(2*L)
  have hr : 0 < r := by unfold r; positivity
  let x := min (1/2) ((2:ℝ)^r-1)
  have hx : 0 < x := lt_min (by norm_num) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr))
  have hx1 : x < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hx2 : x+1 ≤ (2:ℝ)^r := (le_sub_iff_add_le).mp (min_le_right _ _)
  let u := Real.logb 2 x⁻¹
  have hu : 0 < u := Real.logb_pos (by norm_num) (one_lt_inv₀ hx |>.mpr hx1)
  let β := δ/(8*u)
  refine ⟨β,by unfold β; positivity,?_⟩
  intro n hn S hS q hq
  have h₁ := price hn hr.le (by positivity) hx2 hS
  have h₂ := price hn hu.le (by positivity : 0 ≤ x⁻¹)
    (Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (inv_pos.mpr hx)).ge
    (show ((4*q:ℕ):ℝ) ≤ (4*β)*Real.logb 2 n by push_cast; linarith)
  change (x⁻¹)^(4*q) ≤ n^(u*(4*β)) at h₂
  apply (codes_cost S (4*q) hx hx1.le).trans
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add (by linarith : 0 < n)]
  congr 1
  unfold r β
  field_simp
  ring

end
end Erdos52.Sample
end SourceSmallCodes

/- Erdos52/Tokens.lean -/
section SourceTokens
/-! One token stores the index of a row and the observed pair of
witness valuations. A set of tokens remembers its domain as well. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


abbrev Token := ℕ × ℤ × ℤ

def slot (H : Table) (Δ : ℚ → Plane) (i : ℚ) (l : ℕ) : Token :=
  (l,reading Δ (H.row l).p i)

def tokens (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (j : ℕ) : Finset Token :=
  (H.block j).biUnion fun l => F.image fun i => H.slot Δ i l

def code (H : Table) (Δ : ℚ → Plane) (i : ℚ) (I : Finset ℕ) := I.image (H.slot Δ i)

def domain (A : Finset Token) := A.image Prod.fst

def threshold (A : Finset Token) (s : Bool) (l : ℕ) :=
  ∑ v ∈ A, if v.1 = l then (if s then v.2.1 else v.2.2) else 0

lemma slot_inj (H : Table) (Δ : ℚ → Plane) (i : ℚ) : Function.Injective (H.slot Δ i) :=
  fun _ _ h => congrArg Prod.fst h

lemma code_domain (H : Table) (Δ : ℚ → Plane) (i : ℚ) (I : Finset ℕ) :
    domain (H.code Δ i I) = I := by
  rw [domain,code,image_image]
  change I.image id = I
  rw [image_id]

lemma code_threshold (H : Table) (Δ : ℚ → Plane) (i : ℚ) (s : Bool) {l : ℕ} (hl : l ∈ I) :
    threshold (H.code Δ i I) s l = padicValRat (H.row l).p (witness Δ s i) := by
  unfold threshold code
  rw [sum_image (H.slot_inj Δ i).injOn]
  cases s <;> simp [slot,reading,witness,coord,hl]

lemma code_sub (H : Table) (Δ : ℚ → Plane) (hi : i ∈ F) (hI : I ⊆ H.block j) :
    H.code Δ i I ⊆ H.tokens Δ F j := by
  intro v hv
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
  exact mem_biUnion.mpr ⟨l,hI hl,mem_image_of_mem _ hi⟩

lemma code_eq {I' : Finset ℕ} (h : H.code Δ i I = H.code Δ b I') :
    I = I' ∧ ∀ l ∈ I, reading Δ (H.row l).p i = reading Δ (H.row l).p b := by
  refine ⟨by simpa only [code_domain] using congrArg domain h,?_⟩
  intro l hl
  have hv : H.slot Δ i l ∈ H.code Δ b I' := h ▸ mem_image_of_mem _ hl
  obtain ⟨l',_,he⟩ := mem_image.mp hv
  have he' : l' = l := congrArg Prod.fst he
  subst l'
  exact congrArg Prod.snd he.symm

lemma entry_diff (H : Table) (hi : 0 < i) (hf : Fit Δ i) (l : ℕ) :
    H.entry l i = padicValRat (H.row l).p (Δ i).1 - padicValRat (H.row l).p (Δ i).2 := by
  let _ : Fact (H.row l).p.Prime := ⟨(H.row l).prime⟩
  rw [hf.2,padicValRat.mul hi.ne' hf.1,add_sub_cancel_right]
  rfl

lemma equal_entry (hi : 0 < i) (hf : Fit Δ i) (hb : 0 < b) (hg : Fit Δ b)
    {l : ℕ} (h : reading Δ (H.row l).p i = reading Δ (H.row l).p b) :
    H.entry l i = H.entry l b := by
  rw [H.entry_diff hi hf l,H.entry_diff hb hg l]
  exact congrArg (fun z : ℤ × ℤ => z.1 - z.2) h

def Limited (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (d K : ℕ) :=
  ∀ l ∈ H.indices d, (F.image (reading Δ (H.row l).p)).card ≤ K

lemma token_count (h : H.Limited Δ F d K) (hj : j < d) :
    (H.tokens Δ F j).card ≤ (H.block j).card*K := by
  unfold tokens
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro l hl
  have h' := h l (mem_biUnion.mpr ⟨j,mem_range.mpr hj,hl⟩)
  apply le_trans _ (card_image_le.trans h' : ((F.image (reading Δ (H.row l).p)).image
    (fun z => (l,z))).card ≤ K)
  rw [image_image]
  exact le_rfl

structure Cheap (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (d : ℕ) (Q U : ℝ) : Prop where
  full : ∀ j < d, ((H.tokens Δ F j).powerset.card:ℝ) ≤ Q
  few : ∀ j < d, ((codes (H.tokens Δ F j) (4*H.q)).card:ℝ) ≤ U

end
end Erdos52.Sample.Table
end SourceTokens

/- Erdos52/LargePrefixes.lean -/
section SourceLargePrefixes
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! Keep entire large prefix classes. Even after splitting into exact
records, the class count is paid for by two powers of the size gap. -/
def cell {α : Type} [DecidableEq α] (W : Finset ℚ) (f : ℚ → α) (u : α) :=
  W.filter fun i => f i = u

def heavy (H : Table) (F : Finset ℚ) (j : ℕ) (Q : ℝ) :=
  (F.image (H.key j)).filter fun v => Q^48 ≤ ((cell F (H.key j) v).card:ℝ)

def pool (H : Table) (F : Finset ℚ) (j : ℕ) (Q : ℝ) :=
  F.filter fun i => H.key j i ∈ H.heavy F j Q

lemma in_pool (hw : W ⊆ F) (hsize : Q^48 ≤ (W.card:ℝ))
    (hkey : ∀ i ∈ W, ∀ b ∈ W, H.key j i = H.key j b) : W ⊆ H.pool F j Q := by
  intro i hi
  refine mem_filter.mpr ⟨hw hi,mem_filter.mpr ⟨mem_image_of_mem _ (hw hi),hsize.trans ?_⟩⟩
  apply Nat.cast_le.mpr
  exact card_le_card fun b hb => mem_filter.mpr ⟨hw hb,hkey b hb i hi⟩

lemma heavy_bound (H : Table) (j : ℕ) (hQ : 2 ≤ Q) (hf : (F.card:ℝ) ≤ 2*Q^50) :
    ((H.heavy F j Q).card:ℝ) ≤ Q^3 := by
  have h0 : 0 < Q := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos h0 48)
  calc
    _ = ∑ _ ∈ H.heavy F j Q, Q^48 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ H.heavy F j Q, ((cell F (H.key j) v).card:ℝ) :=
      sum_le_sum fun v hv => (mem_filter.mp hv).2
    _ ≤ (F.card:ℝ) := by
      unfold cell
      rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (card_filter_le _ _)
    _ ≤ 2*Q^50 := hf
    _ ≤ Q*Q^50 := by gcongr
    _ = Q^3*Q^48 := by ring

def serial (H : Table) (Δ : ℚ → Plane) (j : ℕ) (i : ℚ) :=
  (H.key j i,H.code Δ i (H.block j))

lemma serial_bound (hQ : 2 ≤ Q) (hf : (F.card:ℝ) ≤ 2*Q^50)
    (hc : H.Cheap Δ F d Q U) (hj : j < d) :
    (((H.pool F j Q).image (H.serial Δ j)).card:ℝ) ≤ Q^5 := by
  have h0 : 1 ≤ Q := by linarith
  have hs : (H.pool F j Q).image (H.serial Δ j) ⊆
      H.heavy F j Q ×ˢ (H.tokens Δ F j).powerset := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨hi,hkey⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨hkey,mem_powerset.mpr (H.code_sub Δ hi (Subset.refl _))⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  rw [card_product,Nat.cast_mul] at h
  apply h.trans
  have h' : 0 ≤ Q := by linarith
  apply (mul_le_mul (H.heavy_bound j hQ hf) (hc.full j hj) (by positivity)
    (by positivity)).trans
  rw [← pow_succ]
  exact pow_le_pow_right₀ h0 (by decide)

lemma covered (hQ : 2 ≤ Q) (hf : (F.card:ℝ) ≤ 2*Q^50)
    (hp : Positive F) (hfit : ∀ i ∈ F, Fit Δ i) (hv : H.Valid Δ F d t C c)
    (hc : H.Cheap Δ F d Q U) (hj : j < d) (hI : I ⊆ H.block j) :
    Covered F (H.pool F j Q) H.row I C Q := by
  let L := H.pool F j Q
  let f := H.serial Δ j
  refine ⟨(L.image f).image (cell L f),(Nat.cast_le.mpr card_image_le).trans
    (serial_bound hQ hf hc hj),?_,?_⟩
  · intro i hi
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_image_of_mem f hi),mem_filter.mpr ⟨hi,rfl⟩⟩
  · intro D hD
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hD
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv'
    have he' := (mem_filter.mp he).1
    refine ⟨(filter_subset _ _).trans (filter_subset _ _),e,he',?_⟩
    intro i hi l hl
    obtain ⟨hi,heq⟩ := mem_filter.mp hi
    have hi' := (mem_filter.mp hi).1
    have hk := Prod.mk.inj heq
    have hval (u : ℕ) (hu : u ∈ H.block j) : H.entry u i = H.entry u e :=
      equal_entry (hp i hi') (hfit i hi') (hp e he') (hfit e he') ((code_eq hk.2).2 u hu)
    exact ⟨hv.residual j hj i hi' e he' hk.1 hval l (hI hl),hval l (hI hl)⟩

end
end Erdos52.Sample.Table
end SourceLargePrefixes

/- Erdos52/BlockReadings.lean -/
section SourceBlockReadings
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! Enumerate thresholds by actual witness data. The cost of choosing
both the row set and every threshold is paid by a single sparse code. -/

def selections (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (j : ℕ) :=
  (codes (H.tokens Δ F j) (4*H.q)).filter fun A =>
    domain A ⊆ H.block j ∧ H.q ≤ (domain A).card

def make (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (j : ℕ) (Q : ℝ)
    (v : Finset Token × Bool) :=
  Sample.read Δ H.row (H.pool F j Q) (domain v.1) v.2 (threshold v.1 v.2)

def book (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (d : ℕ) (Q : ℝ) :=
  (range d).biUnion fun j =>
    ((H.selections Δ F j) ×ˢ (univ : Finset Bool)).image (H.make Δ F j Q)

lemma book_size (hc : H.Cheap Δ F d Q U) :
    ((H.book Δ F d Q).card:ℝ) ≤ d*(U*2) := by
  unfold book
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  conv_rhs => rw [← card_range d,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  have h := (Nat.cast_le (α := ℝ)).mpr (card_filter_le (codes (H.tokens Δ F j) (4*H.q))
    (fun A => domain A ⊆ H.block j ∧ H.q ≤ (domain A).card))
  have h' : ((H.selections Δ F j).card:ℝ) ≤ U := h.trans (hc.few j (mem_range.mp hj))
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_product,Nat.cast_mul,card_univ,Fintype.card_bool,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right h' (by norm_num)

lemma book_sampled (hQ : 2 ≤ (n:ℝ)^a) (hf : (F.card:ℝ) ≤ 2*((n:ℝ)^a)^50)
    (hp : Positive F) (hfit : ∀ i ∈ F, Fit Δ i) (hv : H.Valid Δ F d t C c)
    (hb : H.Budget d n B a β) (hc : H.Cheap Δ F d ((n:ℝ)^a) U) :
    ∀ r ∈ H.book Δ F d ((n:ℝ)^a), Sampled F Δ r n t a C c := by
  intro r hr
  obtain ⟨j,hj,hr⟩ := mem_biUnion.mp hr
  obtain ⟨⟨A,s⟩,h,rfl⟩ := mem_image.mp hr
  obtain ⟨hI,hq⟩ := (mem_filter.mp (mem_product.mp h).1).2
  have hj' := mem_range.mp hj
  exact ⟨H.row,domain A,_,s,threshold A s,
    (Nat.cast_le.mpr (card_le_card hI)).trans (hb.few j hj'),
    hv.tests j hj' _ hI hq,covered hQ hf hp hfit hv hc hj' hI,rfl⟩

def Splits (Δ : ℚ → Plane) (R : Finset (Test Plane ℚ)) (i b : ℚ) :=
  ∃ r ∈ R, i ∈ r.low ∧ Δ b ∈ r.ker

def gap (H : Table) (Δ : ℚ → Plane) (j : ℕ) (s : Bool) (i b : ℚ) :=
  (H.block j).filter fun l =>
    padicValRat (H.row l).p (witness Δ s i) + (H.row l).width ≤
      padicValRat (H.row l).p (witness Δ s b)

lemma split_gap (hj : j < d) (hi : i ∈ H.pool F j Q) (hb : b ∈ F) (s : Bool)
    (hg : H.q ≤ (H.gap Δ j s i b).card) : Splits Δ (H.book Δ F d Q) i b := by
  obtain ⟨I,hI,hsize⟩ := exists_subset_card_eq hg
  have hI' : I ⊆ H.block j := hI.trans (filter_subset _ _)
  let A := H.code Δ b I
  have hdom : domain A = I := H.code_domain Δ b I
  have hA : A ∈ H.selections Δ F j := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (H.code_sub Δ hb hI'),?_⟩,?_⟩
    · exact card_image_le.trans (by omega)
    · rw [hdom,hsize]
      exact ⟨hI',le_rfl⟩
  refine ⟨H.make Δ F j Q (A,s),mem_biUnion.mpr ⟨j,mem_range.mpr hj,
    mem_image_of_mem _ (mem_product.mpr ⟨hA,mem_univ s⟩)⟩,mem_filter.mpr ⟨hi,?_⟩,?_⟩
  · intro l hl
    have hl' : l ∈ I := hdom ▸ (show l ∈ domain A from hl)
    change _ ≤ threshold (H.code Δ b I) s l
    rw [H.code_threshold Δ b s hl']
    exact (mem_filter.mp (hI hl')).2
  · intro l hl
    have hl' : l ∈ I := hdom ▸ (show l ∈ domain A from hl)
    right
    change threshold (H.code Δ b I) s l ≤ _
    rw [H.code_threshold Δ b s hl']
    exact le_rfl

end
end Erdos52.Sample.Table
end SourceBlockReadings

/- Erdos52/NearCode.lean -/
section SourceNearCode
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! Two candidates with the same exceptions have the same next prefix.
This avoids having to choose nearest points in a moving grid. -/

def exceptional (H : Table) (Δ : ℚ → Plane) (j : ℕ) (i b : ℚ) :=
  (H.gap Δ j true i b ∪ H.gap Δ j true b i) ∪
  (H.gap Δ j false i b ∪ H.gap Δ j false b i)

def nearCode (H : Table) (Δ : ℚ → Plane) (j : ℕ) (b i : ℚ) :=
  H.code Δ i (H.exceptional Δ j i b)

lemma exception_sub : H.exceptional Δ j i b ⊆ H.block j :=
  union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (union_subset (filter_subset _ _) (filter_subset _ _))

def Miss (Δ : ℚ → Plane) (R : Finset (Test Plane ℚ)) (i b : ℚ) :=
  ¬Splits Δ R i b ∧ ¬Splits Δ R b i

lemma small_miss (hj : j < d) (hi : i ∈ H.pool F j Q) (hb : b ∈ H.pool F j Q)
    (h : Miss Δ (H.book Δ F d Q) i b) :
    H.nearCode Δ j b i ∈ codes (H.tokens Δ F j) (4*H.q) := by
  have h₁ (s : Bool) : (H.gap Δ j s i b).card < H.q :=
    lt_of_not_ge fun hq => h.1 (split_gap hj hi (mem_filter.mp hb).1 s hq)
  have h₂ (s : Bool) : (H.gap Δ j s b i).card < H.q :=
    lt_of_not_ge fun hq => h.2 (split_gap hj hb (mem_filter.mp hi).1 s hq)
  refine mem_filter.mpr ⟨mem_powerset.mpr (H.code_sub Δ (mem_filter.mp hi).1 exception_sub),?_⟩
  apply card_image_le.trans
  unfold exceptional
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans
  have := h₁ true
  have := h₁ false
  have := h₂ true
  have := h₂ false
  omega

lemma close_entry (hi : 0 < i) (hfi : Fit Δ i) (hb : 0 < b) (hfb : Fit Δ b)
    {l : ℕ} (hl : l ∈ H.block j) (hn : l ∉ H.exceptional Δ j i b) :
    |H.entry l i - H.entry l b| ≤ 2*((H.row l).width-1) := by
  simp only [exceptional,mem_union,gap,mem_filter,hl,true_and,not_or,not_le,
    witness,coord,ite_true,Bool.false_eq_true,ite_false] at hn
  rw [H.entry_diff hi hfi l,H.entry_diff hb hfb l,abs_le]
  omega

lemma near_agree {v : ℚ} (hp : Positive F) (hf : ∀ i ∈ F, Fit Δ i)
    (hi : i ∈ F) (hv : v ∈ F) (hb : b ∈ F)
    (h : H.nearCode Δ j b i = H.nearCode Δ j b v) : H.Agree j i v := by
  obtain ⟨he,he'⟩ := code_eq h
  intro l hl
  by_cases hx : l ∈ H.exceptional Δ j i b
  · rw [equal_entry (hp i hi) (hf i hi) (hp v hv) (hf v hv) (he' l hx),sub_self,abs_zero]
    have := width_pos (H.row l)
    omega
  · have hx' : l ∉ H.exceptional Δ j v b := he ▸ hx
    have h₁ := abs_le.mp (close_entry (hp i hi) (hf i hi) (hp b hb) (hf b hb) hl hx)
    have h₂ := abs_le.mp (close_entry (hp v hv) (hf v hv) (hp b hb) (hf b hb) hl hx')
    rw [abs_le]
    omega

end
end Erdos52.Sample.Table
end SourceNearCode

/- Erdos52/RichBlock.lean -/
section SourceRichBlock
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! If every block admitted a frequent next prefix, following those
prefixes would leave more than one label at the injective final key. -/

def Flat (H : Table) (W : Finset ℚ) (j : ℕ) (P : ℝ) :=
  ∀ v, P*((cell W (H.key (j+1)) v).card:ℝ) ≤ W.card

def Fixed (H : Table) (W : Finset ℚ) (j : ℕ) :=
  ∀ i ∈ W, ∀ b ∈ W, H.key j i = H.key j b

lemma rich_block (hv : H.Valid Δ F d t C c)
    (hQ : 2 ≤ Q) (hP : 1 ≤ P) (hpow : P^d ≤ Q) (he : E ⊆ F)
    (hsize : Q^49 ≤ (E.card:ℝ)) :
    ∃ j < d, ∃ W ⊆ E, Q^48 ≤ (W.card:ℝ) ∧ H.Fixed W j ∧ H.Flat W j P := by
  have hq : 0 < Q := by linarith
  have hp : 0 < P := by linarith
  by_contra h
  have follow (j : ℕ) (hj : j ≤ d) :
      ∃ W ⊆ E, Q^49 ≤ P^j*(W.card:ℝ) ∧ H.Fixed W j := by
    induction j with
    | zero =>
      exact ⟨E,Subset.refl _,by simpa using hsize,
        fun i hi b hb => hv.start i (he hi) b (he hb)⟩
    | succ j ih =>
      obtain ⟨W,hw,hs,hk⟩ := ih (by omega)
      have hw' : Q^48 ≤ (W.card:ℝ) := by
        apply le_of_mul_le_mul_left _ hq
        rw [← pow_succ']
        exact hs.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ hP (show j ≤ d by omega)).trans hpow) (by positivity))
      have hnf : ¬ H.Flat W j P := fun ht => h ⟨j,hj,W,hw,hw',hk,ht⟩
      unfold Flat at hnf
      obtain ⟨v,hv'⟩ := not_forall.mp hnf
      refine ⟨cell W (H.key (j+1)) v,(filter_subset _ _).trans hw,?_,?_⟩
      · rw [pow_succ P j,mul_assoc]
        exact hs.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hv') (by positivity))
      · intro i hi b hb
        exact (mem_filter.mp hi).2.trans (mem_filter.mp hb).2.symm
  obtain ⟨W,hw,hs,hk⟩ := follow d le_rfl
  have h1 : W.card ≤ 1 := card_le_one.mpr fun i hi b hb =>
    hv.finish (he (hw hi)) (he (hw hb)) (hk i hi b hb)
  have hlu : Q^49 ≤ Q := hs.trans (by
    simpa using mul_le_mul hpow (show (W.card:ℝ) ≤ 1 by exact_mod_cast h1)
      (Nat.cast_nonneg _) hq.le)
  have h2 := pow_lt_pow_right₀ (show 1 < Q by linarith) (show 1 < 49 by decide)
  rw [pow_one] at h2
  exact h2.not_ge hlu

end
end Erdos52.Sample.Table
end SourceRichBlock

/- Erdos52/PairCount.lean -/
section SourcePairCount
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! A sparse exception record and the initial prefix determine the
next prefix. A dispersion bound then controls all unseparated pairs. -/

variable {R : Finset (Test Plane ℚ)}

def misses (Δ : ℚ → Plane) (R : Finset (Test Plane ℚ)) (D : Finset ℚ) (b : ℚ) :=
  D.filter fun i => Miss Δ R i b

lemma flat_bound {α : Type} [DecidableEq α] {V : Finset ℚ}
    (hV : V ⊆ W) (f : ℚ → α) (S : Finset α) (hs : (S.card:ℝ) ≤ U)
    (hf : ∀ i ∈ V, f i ∈ S) (hP : 0 ≤ P) (hflat : H.Flat W j P)
    (hk : ∀ i ∈ V, ∀ v ∈ V, f i = f v → H.key (j+1) i = H.key (j+1) v) :
    P*(V.card:ℝ) ≤ U*W.card := by
  calc
    _ = ∑ u ∈ S, P*((cell V f u).card:ℝ) := by
      unfold cell
      rw [← mul_sum,← Nat.cast_sum,← card_eq_sum_card_fiberwise (s := V) (t := S) (f := f)
        (fun i hi => hf i hi)]
    _ ≤ ∑ _u ∈ S, (W.card:ℝ) := by
      apply sum_le_sum
      intro u _
      by_cases h : (cell V f u).Nonempty
      · obtain ⟨i,hi⟩ := h
        apply le_trans _ (hflat (H.key (j+1) i))
        apply mul_le_mul_of_nonneg_left _ hP
        apply Nat.cast_le.mpr
        apply card_le_card
        intro v hv
        obtain ⟨hv,he⟩ := mem_filter.mp hv
        obtain ⟨hi,he'⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hV hv,hk v hv i hi (he.trans he'.symm)⟩
      · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero]
        exact Nat.cast_nonneg _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)

lemma miss_count (hp : Positive F) (hf : ∀ i ∈ F, Fit Δ i) (hv : H.Valid Δ F d t C c)
    (hc : H.Cheap Δ F d Q U) (hj : j < d) (hw : W ⊆ F) (hs : Q^48 ≤ (W.card:ℝ))
    (hk : H.Fixed W j) (hflat : H.Flat W j P) (hP : 0 ≤ P) (hd : D ⊆ W) (hb : b ∈ D) :
    P*((misses Δ (H.book Δ F d Q) D b).card:ℝ) ≤ U*W.card := by
  have hl := in_pool hw hs hk
  refine flat_bound ((filter_subset _ _).trans hd) (H.nearCode Δ j b)
    _ (hc.few j hj) (fun i hi => small_miss hj (hl (hd (mem_filter.mp hi).1))
      (hl (hd hb)) (mem_filter.mp hi).2) hP hflat ?_
  intro i hi v hv' he
  have hi' := hd (mem_filter.mp hi).1
  have hv'' := hd (mem_filter.mp hv').1
  exact hv.step j hj i (hw hi') v (hw hv'') (hk i hi' v hv'')
    (near_agree hp hf (hw hi') (hw hv'') (hw (hd hb)) he)

def splitPairs (Δ : ℚ → Plane) (D : Finset ℚ) (r : Test Plane ℚ) :=
  ((D ∩ r.low) ×ˢ (high Δ D r)) ∪ ((high Δ D r) ×ˢ (D ∩ r.low))

lemma many_of_misses (h : ∀ b ∈ D, 2*((misses Δ R D b).card:ℝ) ≤ D.card) :
    ManyPairs Δ R D := by
  let A := R.biUnion (splitPairs Δ D)
  let B := D.biUnion fun b => (misses Δ R D b) ×ˢ ({b} : Finset ℚ)
  have hsub : D ×ˢ D ⊆ A ∪ B := by
    rintro ⟨i,b⟩ hmem
    obtain ⟨hi,hb⟩ := mem_product.mp hmem
    by_cases hs : Splits Δ R i b
    · obtain ⟨r,hr,hl,ht⟩ := hs
      exact mem_union_left _ (mem_biUnion.mpr ⟨r,hr,mem_union_left _
        (mem_product.mpr ⟨mem_inter.mpr ⟨hi,hl⟩,mem_filter.mpr ⟨hb,ht⟩⟩)⟩)
    by_cases hs' : Splits Δ R b i
    · obtain ⟨r,hr,hl,ht⟩ := hs'
      exact mem_union_left _ (mem_biUnion.mpr ⟨r,hr,mem_union_right _
        (mem_product.mpr ⟨mem_filter.mpr ⟨hi,ht⟩,mem_inter.mpr ⟨hb,hl⟩⟩)⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,hb,mem_product.mpr
      ⟨mem_filter.mpr ⟨hi,hs,hs'⟩,mem_singleton_self _⟩⟩)
  have hA : (A.card:ℝ) ≤ 2 * ∑ r ∈ R, separated Δ D r := by
    unfold A
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro r _
    unfold splitPairs separated
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    exact le_of_eq (by ring)
  have hB : 2*(B.card:ℝ) ≤ (D.card:ℝ)^2 := by
    unfold B
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le)
      (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [Nat.cast_sum,mul_sum,sq,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    rw [card_product,card_singleton,mul_one]
    exact h b hb
  have hi := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
  rw [card_product,Nat.cast_mul,Nat.cast_add] at hi
  unfold ManyPairs
  nlinarith [Nat.cast_nonneg (α := ℝ) A.card]

end
end Erdos52.Sample.Table
end SourcePairCount

/- Erdos52/SeparatedTable.lean -/
section SourceSeparatedTable
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! Each large subset admits a block with many separated pairs in every
subsequent restriction of relative density at least M^(-k). -/

lemma step_cost (hd : 1 ≤ d) (hm : 1 ≤ M) (hs : (M^(k+1))^d ≤ Q) :
    M^(k+1) ≤ Q := by
  have h : 1 ≤ M^(k+1) := one_le_pow₀ hm
  exact (by simpa using pow_le_pow_right₀ h hd : M^(k+1) ≤ (M^(k+1))^d).trans hs

theorem separated_table (hp : Positive F) (hf : ∀ i ∈ F, Fit Δ i)
    (hv : H.Valid Δ F d t C c) (hc : H.Cheap Δ F d Q U)
    (hd : 1 ≤ d) (hQ : 2 ≤ Q) (hm : 1 ≤ M) (hu : 2*U ≤ M)
    (hscale : (M^(k+1))^d ≤ Q) :
    SeparatedBlocks Δ F (H.book Δ F d Q) Q M k := by
  have hm' : 0 < M := by linarith
  have hq : 1 ≤ Q := by linarith
  have h0 : 0 < Q := by linarith
  intro E he hs
  obtain ⟨j,hj,W,hw,hsize,hkey,hflat⟩ :=
    rich_block hv hQ (one_le_pow₀ hm) hscale he hs
  refine ⟨W,W.card/M^k,hw,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ = M^(k+1)*Q^46 := by rw [pow_succ]; ring
      _ ≤ Q*Q^46 := mul_le_mul_of_nonneg_right (step_cost hd hm hscale) (by positivity)
      _ ≤ Q^48 := by rw [← pow_succ']; exact pow_le_pow_right₀ hq (by decide)
      _ ≤ _ := hsize
  · exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  intro D hD hbig
  have hbig' := (div_le_iff₀ (by positivity : 0 < M^k)).mp hbig
  apply many_of_misses
  intro b hb
  let X : ℝ := (misses Δ (H.book Δ F d Q) D b).card
  have h₁ : M^(k+1)*X ≤ U*W.card :=
    miss_count hp hf hv hc hj (hw.trans he) hsize hkey hflat (by positivity) hD hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < M^(k+1))
  calc
    _ = 2*(M^(k+1)*X) := by unfold X; ring
    _ ≤ 2*(U*W.card) := by linarith
    _ = 2*U*W.card := by ring
    _ ≤ M*W.card := mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ M*(D.card*M^k) := mul_le_mul_of_nonneg_left hbig' hm'.le
    _ = _ := by rw [pow_succ]; ring

lemma scale_ok (hd : 1 ≤ d) (hu : 16*(d:ℝ) ≤ U) :
    1 ≤ U^2 ∧ 8*(d*(U*2)) ≤ U^2 ∧ 2*U ≤ U^2 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hu' : 2 ≤ U := by linarith
  exact ⟨one_le_pow₀ (by linarith),by nlinarith,by nlinarith⟩

def Extracted (E : Finset ℚ) (Δ : ℚ → Plane) (n t k : ℕ) (a C c : ℝ) :=
  ∃ (F : Finset ℚ) (R : Finset (Test Plane ℚ)) (M : ℝ),
    F ⊆ E ∧ ((n:ℝ)^a)^50 ≤ (F.card:ℝ) ∧ 1 ≤ M ∧ 8*R.card ≤ M ∧
    M^k ≤ (n:ℝ)^a ∧ (∀ r ∈ R, Sampled F Δ r n t a C c) ∧
    SeparatedBlocks Δ F R ((n:ℝ)^a) M k

theorem extract (he : F ⊆ E) (hsize : ((n:ℝ)^a)^50 ≤ (F.card:ℝ))
    (hf : (F.card:ℝ) ≤ 2*((n:ℝ)^a)^50)
    (hp : Positive F) (hfit : ∀ i ∈ F, Fit Δ i) (hv : H.Valid Δ F d t C c)
    (hb : H.Budget d n B a β) (hc : H.Cheap Δ F d ((n:ℝ)^a) U)
    (hd : 1 ≤ d) (hQ : 2 ≤ (n:ℝ)^a) (hu : 16*(d:ℝ) ≤ U)
    (hscale : ((U^2)^(k+1))^d ≤ (n:ℝ)^a) : Extracted E Δ n t k a C c := by
  obtain ⟨hm,hs,hu'⟩ := scale_ok hd hu
  exact ⟨F,H.book Δ F d ((n:ℝ)^a),U^2,he,hsize,hm,
    (mul_le_mul_of_nonneg_left (book_size hc) (by norm_num)).trans hs,
    (pow_le_pow_right₀ hm (Nat.le_succ _)).trans (step_cost hd hm hscale),
    book_sampled hQ hf hp hfit hv hb hc,
    separated_table hp hfit hv hc hd hQ hm hu' hscale⟩

end
end Erdos52.Sample.Table
end SourceSeparatedTable

/- Erdos52/TableScales.lean -/
section SourceTableScales
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! The number of blocks is chosen after K. The threshold for transferring
tests is fixed before seeing the table or choosing a bounded alphabet. -/

lemma trim {x : ℝ} (hx : 1 ≤ x) (he : x ≤ (E.card:ℝ)) :
    ∃ F ⊆ E, x ≤ (F.card:ℝ) ∧ (F.card:ℝ) ≤ 2*x := by
  obtain ⟨F,hf,hs⟩ := exists_subset_card_eq (Nat.ceil_le.mpr he)
  refine ⟨F,hf,?_⟩
  rw [hs]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le.trans (by linarith)⟩

lemma limit_labels (hd : 1 ≤ d) (hn : 1 < (n:ℝ)) (ha : 0 < a)
    (hb : H.Budget d n B a β) (he : E ⊆ F)
    (hs : ((n:ℝ)^a)^60 ≤ (E.card:ℝ)) (hal : Alphabet F Δ n a B K) :
    ∃ W ⊆ E, ((n:ℝ)^a)^50 ≤ (W.card:ℝ) ∧ (W.card:ℝ) ≤ 2*((n:ℝ)^a)^50 ∧
      H.Limited Δ W d K := by
  let L := (H.indices d).toList.map fun l => (H.row l).p
  have hn0 : (0:ℝ) < n := by linarith
  have he' : E.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hs))
  have hp (p : ℕ) (h : p ∈ L) : Nat.Prime p := by
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
    exact (H.row l).prime
  obtain ⟨V,hV,hcost,hlim⟩ := hal E he he' L hp
    (by simpa only [L,List.length_map,length_toList] using hb.length hd)
  have hQ := (Real.one_lt_rpow hn ha).le
  have hv : ((n:ℝ)^a)^50 ≤ (V.card:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)^(3*a))
    apply le_trans _ (hs.trans hcost)
    rw [show (3:ℝ)*a = a*((3:ℕ):ℝ) by push_cast;ring,Real.rpow_mul_natCast hn0.le a 3,← pow_add]
    exact pow_le_pow_right₀ hQ (by decide)
  obtain ⟨W,hw,hs',hc⟩ := trim (one_le_pow₀ hQ) hv
  refine ⟨W,hw.trans hV,hs',hc,?_⟩
  intro l hl
  exact (card_le_card (image_mono _ hw)).trans
    (hlim (H.row l).p (List.mem_map.mpr ⟨l,mem_toList.mpr hl,rfl⟩))

lemma token_length (_ha : 0 < a) (hn : 1 < (n:ℝ)) (hd : 1 ≤ d)
    (hcost : (K:ℝ)*B ≤ a*d) (hb : H.Budget d n B a β)
    (hl : H.Limited Δ F d K) (hj : j < d) :
    ((H.tokens Δ F j).card:ℝ) ≤ a*Real.logb 2 n := by
  have hL := Real.logb_pos (by norm_num : (1:ℝ) < 2) hn
  have hh := Nat.cast_le (α := ℝ) |>.mpr (token_count hl hj)
  rw [Nat.cast_mul] at hh
  apply hh.trans
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ) < d)
  calc
    _ = (K:ℝ)*(d*(H.block j).card) := by ring
    _ ≤ (K:ℝ)*(B*Real.logb 2 n) := mul_le_mul_of_nonneg_left (hb.size j hj) (by positivity)
    _ = (K:ℝ)*B*Real.logb 2 n := by ring
    _ ≤ a*d*Real.logb 2 n := mul_le_mul_of_nonneg_right hcost hL.le
    _ = _ := by ring

lemma select_scales (ha : 0 < a) (hB : 0 < B) (hK : 2 ≤ K) (k : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N,
    1 < (n:ℝ) ∧ 2 ≤ (n:ℝ)^a ∧ ∃ U : ℝ, 16*d ≤ U ∧
      ((U^2)^(k+1))^d ≤ (n:ℝ)^a ∧
      ∀ (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ),
        H.Budget d n B a β → H.Limited Δ F d K → H.Cheap Δ F d ((n:ℝ)^a) U := by
  obtain ⟨d,h⟩ := exists_nat_gt ((K:ℝ)*B/a)
  have hd : 1 ≤ d := Nat.cast_pos.mp (lt_trans (by positivity) h)
  have hprice : (K:ℝ)*B ≤ a*d := by rw [mul_comm a];exact ((div_lt_iff₀ ha).mp h).le
  let r := 2*((k+1)*d)
  have hr : 0 < r := by unfold r;positivity
  let δ := a/(r:ℝ)
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨β,hβ,hc⟩ := cheap_codes (α := Token) ha hδ
  obtain ⟨N,hN⟩ := Parameters.eventually_large (by positivity : (0:ℝ) ≤ 16*d) hδ
  obtain ⟨M,hM⟩ := Parameters.eventually_large (by norm_num : (0:ℝ) ≤ 2) ha
  refine ⟨d,hd,β,hβ,N+M+2,?_⟩
  intro n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  refine ⟨hn',hM n (by omega),(n:ℝ)^δ,hN n (by omega),?_,?_⟩
  · rw [← pow_mul,← pow_mul,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
    change (n:ℝ)^(δ*r) ≤ (n:ℝ)^a
    rw [show δ*r = a by exact div_mul_cancel₀ _ (by positivity : (r:ℝ) ≠ 0)]
  · intro H Δ F hb hl
    have hlen := fun j hj => token_length ha hn' hd hprice hb hl (j := j) hj
    exact ⟨fun j hj => powerset_price _ hn' (hlen j hj),
      fun j hj => hc _ hn' _ (hlen j hj) _ hb.short⟩

end
end Erdos52.Sample.Table
end SourceTableScales

/- Erdos52/TableSampling.lean -/
section SourceTableSampling
/-! The only remaining sampling input here is a table with prefix
properties. It involves no valuation alphabet, threshold menu, separated
pairs, low fibers or estimates for signed sums. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Refine Congruence Sample Digits

def BlockSampling : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/100 →
    ∀ θ : ℝ, 0 < θ → θ ≤ a/1000 → ∀ J : ℕ, 1 ≤ J →
    ∃ B : ℝ, 0 < B ∧ ∀ d t : ℕ, 1 ≤ d → ∀ β : ℝ, 0 < β →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ Z E : Finset ℚ,
      Z.Nonempty → Positive Z → Z.card ≤ n^J →
      (n:ℝ)^(100*a) ≤ E.card → E.card ≤ n →
      (∀ i ∈ E, mulOverlap Z n θ i) → ∀ Δ : ℚ → Plane,
      ∃ (F : Finset ℚ) (H : Sample.Table), F ⊆ E ∧ ((n:ℝ)^a)^60 ≤ (F.card:ℝ) ∧
        H.Budget d n B a β ∧ H.Valid Δ F d t C c

theorem sampling_of_blocks (h : BlockSampling) : SamplingExtraction := by
  intro a ha ha' θ ht ht' J hJ k t _hk
  obtain ⟨B,hB,h⟩ := h a ha ha' θ ht ht' J hJ
  refine ⟨B,hB,?_⟩
  intro K hK
  obtain ⟨d,hd,β,hβ,M,hM⟩ := Sample.Table.select_scales ha hB hK k
  obtain ⟨C,c,hC,hc,N,hN⟩ := h d t hd β hβ
  refine ⟨C,c,hC,hc,M+N,?_⟩
  intro n hn Z E hz hp hsize he hmul Δ hfit hal
  obtain ⟨hn',hq,U,hu,hscale,hcheap⟩ := hM n (by omega)
  have hh : (n:ℝ)^(100*a) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn'.le (show 100*a ≤ 1 by linarith)
  obtain ⟨E',he',hs⟩ := exists_subset_card_eq (Nat.ceil_le.mpr he.le)
  have hcard : (n:ℝ)^(100*a) ≤ E'.card := by rw [hs]; exact Nat.le_ceil _
  have hcard' : E'.card ≤ n := by rw [hs]; exact Nat.ceil_le.mpr hh
  obtain ⟨V,H,hv,hbig,hb,hvalid⟩ :=
    hN n (by omega) Z E' hz hp hsize hcard hcard' (fun i hi => hmul i (he' hi)) Δ
  obtain ⟨F,hF,hlo,hhi,hl⟩ :=
    Sample.Table.limit_labels hd hn' ha hb (hv.trans he') hbig hal
  have hf := hF.trans (hv.trans he')
  exact Sample.Table.extract hf hlo hhi (fun i hi => (hmul i (hf hi)).1)
    (fun i hi => hfit i (hf hi)) (hvalid.restrict hF) hb (hcheap H Δ F hb hl) hd hq hu hscale

theorem integer_sum_product_of_blocks_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : BlockSampling) : IntegerSumProduct :=
  integer_sum_product_of_sampling_and_geometry gp hl (sampling_of_blocks hs)

end Erdos52
end SourceTableSampling

/- Erdos52/PolicyScales.lean -/
section SourcePolicyScales
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section


/-! A single penalty base works for every path of the stated length.
The choice is independent of the label set and the row moduli. -/

namespace Online
variable {a B β : ℝ} {t n m : ℕ}

lemma eventually_log (x : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, x ≤ Real.logb 2 n := by
  obtain ⟨N,h⟩ := exists_nat_ge ((2:ℝ)^x)
  refine ⟨N,fun n hn => ?_⟩
  have h' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity) (h.trans (Nat.cast_le.mpr hn))
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h'

lemma eventually_few (ha : 0 < a) (hb : 0 < B) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m:ℝ) ≤ B*Real.logb 2 n → (m:ℝ) ≤ (n:ℝ)^(a/4) := by
  let x := (2:ℝ)^((a/8)/B) - 1
  have hx : 0 < x := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))
  obtain ⟨N,hN⟩ := Parameters.eventually_large (inv_pos.mpr hx).le
    (by positivity : 0 < a/8)
  refine ⟨N+1,?_⟩
  intro n hn m hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have h₁ : (m:ℝ)*x ≤ (n:ℝ)^(a/8) := by
    apply le_trans _ (Digits.price_power (by positivity : 0 < a/8) hb hn' hm)
    have h := one_add_mul_le_pow (by linarith : -2 ≤ x) m
    rw [show 1+x = (2:ℝ)^((a/8)/B) by unfold x;ring] at h
    linarith
  calc
    _ = x⁻¹ * (m*x) := by field_simp
    _ ≤ (n:ℝ)^(a/8)*(n:ℝ)^(a/8) :=
      mul_le_mul (hN n (by omega)) h₁ (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn0,show a/8+a/8=a/4 by ring]

lemma penalty (hb : 0 < B) (hβ : 0 < β) (t : ℕ) :
    ∃ L : ℝ, 1 < L ∧ ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n ∧
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ β*Real.logb 2 n ∧
        ∀ m : ℕ, (m:ℝ) ≤ B*Real.logb 2 n → 2^m * (n:ℝ)^(t+3) < L^q := by
  let r := (B+(t:ℝ)+4)*2/β
  have hr : 0 < r := by unfold r;positivity
  obtain ⟨N,hN⟩ := eventually_log (2/β)
  refine ⟨(2:ℝ)^r,Real.one_lt_rpow (by norm_num) hr,N+2,?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  let w := Real.logb 2 n
  let q := ⌈β*w/2⌉₊
  have hw : 0 < w := Real.logb_pos (by norm_num) hn'
  have hw' : 2 ≤ w*β := (div_le_iff₀ hβ).mp (hN n (by omega))
  have hq : β*w/2 ≤ (q:ℝ) := Nat.le_ceil _
  refine ⟨hn2,q,Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hq),?_,?_⟩
  · have hq' : (q:ℝ) < β*w/2+1 := Nat.ceil_lt_add_one (by positivity)
    change (q:ℝ) ≤ β*w
    linarith
  intro m hm
  have hbase : (2:ℝ)^m ≤ (n:ℝ)^B := by
    simpa using price hn' (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2) (by norm_num) hm
  calc
    _ ≤ (n:ℝ)^B * (n:ℝ)^(t+3) := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = (n:ℝ)^(B+((t:ℝ)+3)) := by
      rw [Real.rpow_add hn0]
      norm_cast
    _ < (n:ℝ)^(B+(t:ℝ)+4) := Real.rpow_lt_rpow_of_exponent_lt hn' (by linarith)
    _ = (2:ℝ)^(r*(β*w/2)) := by
      rw [show r*(β*w/2) = Real.logb 2 n * (B+(t:ℝ)+4) by unfold r w;field_simp,
        Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb (by norm_num) (by norm_num) hn0]
    _ ≤ (2:ℝ)^(r*(q:ℝ)) := Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (mul_le_mul_of_nonneg_left hq hr.le)
    _ = _ := Real.rpow_mul_natCast (by norm_num) _ _

end Online

end
end Erdos52.Sample
end SourcePolicyScales

/- Erdos52/TraceBlocks.lean -/
section SourceTraceBlocks
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section


/-! Deterministic grouping of a sequence of elementary responses. The
last block may be short or empty, and the final key is still injective. -/

structure Trace where
  row : Rows
  key : ℕ → ℚ → ℕ
  len : ℕ

namespace Trace

variable {S : Trace} {F : Finset ℚ} {i b : ℚ} {C c a β B : ℝ} {j d n q t : ℕ}
    {Δ : ℚ → Plane}

def entry (S : Trace) (l : ℕ) (i : ℚ) := padicValRat (S.row l).p i

structure Regular (S : Trace) (F : Finset ℚ) (C : ℝ) : Prop where
  start : ∀ i ∈ F, ∀ b ∈ F, S.key 0 i = S.key 0 b
  finish : Set.InjOn (S.key S.len) (↑F : Set ℚ)
  step : ∀ l < S.len, ∀ i ∈ F, ∀ b ∈ F, S.key l i = S.key l b →
    |S.entry l i - S.entry l b| ≤ 4*((S.row l).width-1) → S.key (l+1) i = S.key (l+1) b
  control : ∀ l < S.len, ∀ i ∈ F, ∀ b ∈ F, S.key l i = S.key l b →
    Within (S.row l).P C b i

def depth (S : Trace) (d j : ℕ) := min S.len (j*(S.len/d+1))

def group (S : Trace) (d q : ℕ) : Table where
  row := S.row
  block j := Ico (S.depth d j) (S.depth d (j+1))
  key j := S.key (S.depth d j)
  q := q

lemma end_depth (S : Trace) (hd : 1 ≤ d) : S.depth d d = S.len := by
  unfold depth
  have := Nat.mod_add_div S.len d
  have := Nat.mod_lt S.len hd
  rw [Nat.mul_add,Nat.mul_one,min_eq_left (by omega)]

lemma sub (S : Trace) (d q j : ℕ) : (S.group d q).block j ⊆ range S.len := by
  intro l hl
  exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hl).2 (min_le_left _ _))

lemma length (S : Trace) (d q j : ℕ) :
    ((S.group d q).block j).card ≤ S.len/d+1 := by
  unfold group depth
  simp only [Nat.card_Ico,Nat.succ_mul]
  generalize S.len/d = m
  omega

lemma propagate (hv : S.Regular F C) (hi : i ∈ F) (hb : b ∈ F)
    (hk : S.key (S.depth d j) i = S.key (S.depth d j) b)
    (h : (S.group d q).Agree j i b) (l : ℕ)
    (h₁ : S.depth d j ≤ l) (h₂ : l ≤ S.depth d (j+1)) :
    S.key l i = S.key l b := by
  induction l, h₁ using Nat.le_induction with
  | base => exact hk
  | succ l h₁ ih =>
    have hl : l ∈ (S.group d q).block j := mem_Ico.mpr ⟨h₁,h₂⟩
    exact hv.step l (mem_range.mp (S.sub d q j hl)) i hi b hb (ih (by omega)) (h l hl)

theorem valid (hv : S.Regular F C) (hd : 1 ≤ d)
    (ht : ∀ I ⊆ range S.len, q ≤ I.card → Transfer Δ S.row F I t c) :
    (S.group d q).Valid Δ F d t C c := by
  constructor
  · simpa [group,depth] using hv.start
  · simpa only [group,S.end_depth hd] using hv.finish
  · intro j _ i hi b hb hk h
    apply propagate hv hi hb hk h _ _ le_rfl
    exact min_le_min_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · intro j _ i hi b hb hk h l hl
    have hag : (S.group d q).Agree j i b := by
      intro u hu
      rw [h u hu,sub_self,abs_zero]
      have := Table.width_pos ((S.group d q).row u)
      omega
    obtain ⟨hl₁,hl₂⟩ := mem_Ico.mp hl
    exact hv.control l (mem_range.mp (S.sub d q j hl)) i hi b hb
      (propagate hv hi hb hk hag l hl₁ hl₂.le)
  · exact fun j _ I hI hq => ht I (hI.trans (S.sub d q j)) hq

lemma budget (hm : (S.len:ℝ) ≤ B*Real.logb 2 n) (hd : (d:ℝ) ≤ Real.logb 2 n)
    (hs : (S.len:ℝ) ≤ (n:ℝ)^(a/4)) (hq : 0 < q) (hq' : (q:ℝ) ≤ β*Real.logb 2 n) :
    (S.group d q).Budget d n (B+1) a β := by
  refine ⟨hq,hq',?_,fun j _ => (Nat.cast_le.mpr (card_le_card (S.sub d q j))).trans
    (by rwa [card_range])⟩
  intro j _
  have h : d*((S.group d q).block j).card ≤ S.len+d := by
    apply (Nat.mul_le_mul_left _ (S.length d q j)).trans
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le S.len d) _
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_add] at h'
  linarith

end Trace

end
end Erdos52.Sample
end SourceTraceBlocks

/- Erdos52/RowSampling.lean -/
section SourceRowSampling
/-! A row-by-row sampling theorem suffices. It only mentions the
original popular ratios and a policy choosing a place after the current
widths have been set. No additive witnesses enter this statement. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Sample Congruence

def RowSampling : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/100 →
    ∀ θ : ℝ, 0 < θ → θ ≤ a/1000 → ∀ J : ℕ, 1 ≤ J →
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ Z E : Finset ℚ,
      Z.Nonempty → Positive Z → Z.card ≤ n^J →
      (n:ℝ)^(100*a) ≤ E.card → E.card ≤ n →
      (∀ i ∈ E, mulOverlap Z n θ i) → ∀ g : Policy,
      ∃ (F : Finset ℚ) (S : Sample.Trace), F ⊆ E ∧ ((n:ℝ)^a)^60 ≤ (F.card:ℝ) ∧
        (S.len:ℝ) ≤ B*Real.logb 2 n ∧ Follows g S.row S.len ∧ S.Regular F C

theorem blocks_of_rows (h : RowSampling) : BlockSampling := by
  intro a ha ha' θ ht ht' J hJ
  obtain ⟨B,C,hB,hC,N,hN⟩ := h a ha ha' θ ht ht' J hJ
  refine ⟨B+1,by positivity,?_⟩
  intro d t hd β hβ
  obtain ⟨L,hL,M,hM⟩ := Online.penalty hB hβ t
  obtain ⟨A,hA⟩ := Online.eventually_log d
  obtain ⟨D,hD⟩ := Online.eventually_few ha hB
  have hL' : 0 < L := by linarith
  refine ⟨C,L⁻¹,hC,by positivity,M+N+A+D,?_⟩
  intro n hn Z E hz hp hsize he he' hmul Δ
  obtain ⟨hn',q,hq,hq',hprice⟩ := hM n (by omega)
  let g := Online.choose (Online.tests E Δ t) hL'
  obtain ⟨F,S,hf,hs,hlen,hg,hv⟩ :=
    hN n (by omega) Z E hz hp hsize he he' hmul g
  refine ⟨F,S.group d q,hf,hs,
    Sample.Trace.budget hlen (hA n (by omega)) (hD n (by omega) _ hlen) hq hq',?_⟩
  apply Sample.Trace.valid hv hd
  intro I hI hq s e he b hb x hx
  exact Online.simultaneous hn' he' hL.le hL' hg (hprice _ hlen) hI hq
    s e (hf he) b (hf hb) x (fun j => hf (hx j))

theorem integer_sum_product_of_rows_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : RowSampling) : IntegerSumProduct :=
  integer_sum_product_of_blocks_and_geometry gp hl (blocks_of_rows hs)

end Erdos52
end SourceRowSampling

/- Erdos52/PrizePruning.lean -/
section SourcePrizePruning
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! At a split paid for by auxiliary information, one can choose one
answer per old key while preserving the discounted total prize. -/

abbrev Key := ℚ → ℕ

variable {F : Finset ℚ} {w : ℚ → ℝ} {u v : Key} {p : ℕ → ℕ → ℝ}

def consistent (F : Finset ℚ) (u v : Key) :=
  ∀ i ∈ F, ∀ j ∈ F, u i = u j → v i = v j

lemma one_answer (hn : ∀ i ∈ F, 0 ≤ w i)
    (hp : ∀ x y, 0 ≤ p x y)
    (hs : ∀ x, ∑ y ∈ F.image v, p x y ≤ 1) (x : ℕ) :
    ∃ y : ℕ, (∑ i ∈ F, if u i = x then w i * p x (v i) else 0) ≤
      ∑ i ∈ F, if u i = x ∧ v i = y then w i else 0 := by
  by_cases hf : F.Nonempty
  · let mass := fun y => ∑ i ∈ F, if u i = x ∧ v i = y then w i else 0
    obtain ⟨y,_,hy⟩ := (F.image v).exists_max_image mass (hf.image v)
    have hpos : 0 ≤ mass y := sum_nonneg fun i hi => by split <;> [exact hn i hi;exact le_rfl]
    refine ⟨y,?_⟩
    calc
      _ = ∑ z ∈ F.image v, mass z * p x z := by
        simp only [mass,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [sum_eq_single_of_mem (v i) (mem_image_of_mem _ hi)]
        · simp [ite_mul]
        · intro j _ hj
          simp [Ne.symm hj]
      _ ≤ ∑ z ∈ F.image v, mass y * p x z :=
        sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hy z hz) (hp x z)
      _ ≤ mass y := by rw [← mul_sum]; exact mul_le_of_le_one_right hpos (hs x)
  · exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp hf]⟩

theorem prune (u : Key) (hn : ∀ i ∈ F, 0 ≤ w i)
    (hp : ∀ x y, 0 ≤ p x y) (hs : ∀ x, ∑ y ∈ F.image v, p x y ≤ 1) :
    ∃ D ⊆ F, consistent D u v ∧ (∑ i ∈ F, w i * p (u i) (v i)) ≤ ∑ i ∈ D, w i := by
  choose a ha using one_answer (u := u) hn hp hs
  let D := F.filter fun i => v i = a (u i)
  refine ⟨D,filter_subset _ _,?_,?_⟩
  · intro i hi j hj he
    rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,he]
  · have h := sum_le_sum (s := F.image u) fun x _ => ha x
    rw [sum_comm,sum_comm (s := F.image u)] at h
    unfold D
    rw [sum_filter]
    apply le_trans _ (h.trans _)
    · apply sum_le_sum
      intro i hi
      rw [sum_eq_single_of_mem (u i) (mem_image_of_mem _ hi)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
    · apply sum_le_sum
      intro i hi
      rw [sum_eq_single_of_mem (u i) (mem_image_of_mem _ hi)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]

end Protocol
end
end Erdos52.Sample
end SourcePrizePruning

/- Erdos52/IncidenceState.lean -/
section SourceIncidenceState
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! The state space is a nonempty set of incidences, equipped with
the uniform measure. The second endpoint is Y = R * X. -/

abbrev Edge := ℚ × ℚ

def R (e : Edge) := e.1
def X (e : Edge) := e.2
def Y (e : Edge) := e.1 * e.2
def K (f : Key) (e : Edge) := f e.1

structure Cloud where
  edges : Finset Edge
  ne : edges.Nonempty
  pos : ∀ e ∈ edges, 0 < R e ∧ 0 < X e

namespace Cloud

variable (S : Cloud) {α : Type}

def μ := FinDist.uniform S.edges S.ne
def labels := S.edges.image R
def height := Real.logb 2 S.edges.card

lemma ent : entropy S.μ = S.height := entropy_uniform _ _

lemma positive {e : Edge} (he : e ∈ S.edges) : 0 < S.μ.w e := by
  have h : 0 < S.edges.card := card_pos.mpr S.ne
  simp [μ,FinDist.uniform,he,h]

lemma map_pos (f : Edge → α) {x : α} (hx : x ∈ (S.μ.map f).supp) :
    0 < (S.μ.map f).w x := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact sum_pos (fun u hu => S.positive (mem_filter.mp hu).1) ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩

lemma value_pos (f : Edge → α) {e : Edge} (he : e ∈ S.edges) :
    0 < (S.μ.map f).w (f e) := S.map_pos f (mem_image_of_mem f he)

def answer (f g : Key) (x y : ℕ) :=
  (S.μ.map (pair (K f) (K g))).w (x,y) / (S.μ.map (K f)).w x

lemma answer_pos (f g : Key) {i : ℚ} (hi : i ∈ S.labels) :
    0 < S.answer f g (f i) (g i) := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact div_pos (S.value_pos (pair (K f) (K g)) he) (S.value_pos (K f) he)

lemma answer_nn (f g : Key) (x y : ℕ) : 0 ≤ S.answer f g x y :=
  div_nonneg (FinDist.w_nonneg _ _) (FinDist.w_nonneg _ _)

lemma answer_bound (f g : Key) (x : ℕ) (V : Finset ℕ) :
    ∑ y ∈ V, S.answer f g x y ≤ 1 := by
  let ν := S.μ.map (pair (K f) (K g))
  have hle : (∑ y ∈ V, ν.w (x,y)) ≤ (S.μ.map (K f)).w x := by
    have hw : (S.μ.map (K f)).w x = (ν.map Prod.fst).w x :=
      (FinDist.map_comp_w S.μ (pair (K f) (K g)) Prod.fst x).symm
    rw [hw]
    let U := V.image (fun y => (x,y))
    have hi : Function.Injective (fun y : ℕ => (x,y)) := fun _ _ h => (Prod.mk.inj h).2
    have hup : (∑ y ∈ V, ν.w (x,y)) = ∑ z ∈ U, ν.w z :=
      (sum_image hi.injOn (f := ν.w)).symm
    rw [hup]
    change (∑ z ∈ U, ν.w z) ≤ ν.prob (fun z => z.1=x)
    rw [ν.prob_eq_sum_of_superset _ (subset_union_left (s₂ := U))]
    apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => ν.w_nonneg z)
    intro z hz
    simp only [mem_filter]
    refine ⟨mem_union_right _ hz,?_⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    rfl
  unfold answer
  rw [← sum_div]
  rcases (S.μ.map (K f)).w_nonneg x |>.eq_or_lt with h|h
  · rw [← h,div_zero];norm_num
  · exact (div_le_iff₀ h).mpr (by rw [one_mul];exact hle)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceIncidenceState

/- Erdos52/PrizeEntropy.lean -/
section SourcePrizeEntropy
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Retaining one auxiliary answer per key incurs its conditional
entropy in expected log weight. This identity is exact. -/

namespace Cloud
variable (S : Cloud) {w : ℚ → ℝ} {α : Type}

def value (w : ℚ → ℝ) := S.μ.expect (fun e => Real.logb 2 (w (R e)))
def reduce (u v : Key) (w : ℚ → ℝ) (i : ℚ) := w i * S.answer u v (u i) (v i)
def charge (u v : Key) := H S.μ (pair (K u) (K v)) - H S.μ (K u)

lemma log_mass (f : Edge → α) :
    S.μ.expect (fun e => Real.logb 2 ((S.μ.map f).w (f e))) = -H S.μ f := by
  rw [← FinDist.expect_map S.μ f (fun x => Real.logb 2 ((S.μ.map f).w x))]
  unfold H FinDist.expect entropy
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro x hx
  rw [negMulLog2_of_pos (S.map_pos f hx),neg_mul,neg_neg]

lemma value_reduce (hw : ∀ i ∈ S.labels, 0 < w i) (u v : Key) :
    S.value (S.reduce u v w) = S.value w - S.charge u v := by
  let f := K u
  let g := pair (K u) (K v)
  have he : S.value (S.reduce u v w) = S.value w +
      (S.μ.expect (fun e => Real.logb 2 ((S.μ.map g).w (g e))) -
       S.μ.expect (fun e => Real.logb 2 ((S.μ.map f).w (f e)))) := by
    unfold value
    rw [← expect_sub,← FinDist.expect_add]
    unfold FinDist.expect
    apply sum_congr rfl
    intro e he
    have hl : R e ∈ S.labels := mem_image_of_mem _ he
    change S.μ.w e * Real.logb 2 (S.reduce u v w (R e)) = _
    rw [reduce,Real.logb_mul (hw _ hl).ne' (S.answer_pos u v hl).ne']
    change _ = S.μ.w e * (Real.logb 2 (w (R e)) +
      (Real.logb 2 ((S.μ.map g).w (g e)) - Real.logb 2 ((S.μ.map f).w (f e))))
    rw [← Real.logb_div (S.value_pos g he).ne' (S.value_pos f he).ne']
    rfl
  rw [he,S.log_mass,S.log_mass]
  unfold f g charge
  ring

lemma labels_map : S.labels = (S.μ.map R).supp := by
  ext i
  simp only [labels,FinDist.map,μ,FinDist.uniform,mem_image]

lemma prize_bound (hw : ∀ i ∈ S.labels, 0 < w i) :
    H S.μ R + S.value w ≤ Real.logb 2 (∑ i ∈ S.labels, w i) := by
  let ν := S.μ.map R
  let z := ∑ i ∈ S.labels, w i
  have hz : 0 < z := sum_pos hw (S.ne.image R)
  have hw' : ∀ i ∈ ν.supp, 0 < w i := by rw [← S.labels_map];exact hw
  have h : ∑ i ∈ ν.supp, (w i/z) ≤ 1 := by
    rw [← sum_div]
    change (∑ i ∈ (S.μ.map R).supp, w i) / z ≤ 1
    rw [← S.labels_map]
    exact (div_self hz.ne').le
  have hg := gibbs_logb_le_zero (p := ν.w) (q := fun i => w i/z)
    (fun i _ => ν.w_nonneg i) (fun i hi => (div_pos (hw' i hi) hz).le) ν.sum_w h
    (fun i hi _ => div_pos (hw' i hi) hz)
  have he : (∑ i ∈ ν.supp, if ν.w i ≤ 0 then 0 else ν.w i * Real.logb 2
        (w i/z / ν.w i)) =
      ν.expect (fun i => Real.logb 2 (w i)) - ν.expect (fun _ => Real.logb 2 z) +
        entropy ν := by
    unfold FinDist.expect entropy
    rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' : 0 < ν.w i := S.map_pos R hi
    rw [ite_eq_right (not_le.mpr hi'),negMulLog2_of_pos hi',
      Real.logb_div (div_pos (hw' i hi) hz).ne' hi'.ne',Real.logb_div (hw' i hi).ne' hz.ne']
    ring
  rw [he,FinDist.expect_const] at hg
  unfold ν at hg
  rw [FinDist.expect_map] at hg
  change S.value w - Real.logb 2 z + H S.μ R ≤ 0 at hg
  unfold z at hg
  linarith

end Cloud

end Protocol
end
end Erdos52.Sample
end SourcePrizeEntropy

/- Erdos52/ProtocolPotential.lean -/
section SourceProtocolPotential
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! A potential for a deterministic branch of the sampling procedure.
The two marginal penalties pay for the endpoint correlation and the
conditional cost of auxiliary answers. -/

def potential (μ : FinDist Edge) (ε : ℝ) (f : Key) :=
  4*entropy μ - (3+ε)*(H μ X + H μ R) -
    H μ (pair Y (K f)) + (1+ε)*H μ (K f)

namespace Cloud

variable {S : Cloud} {ε : ℝ} {f : Key}

def score (S : Cloud) (ε : ℝ) (f : Key) (w : ℚ → ℝ) :=
  potential S.μ ε f + S.value w

def separates (S : Cloud) (f : Key) := Set.InjOn f (↑S.labels : Set ℚ)

lemma height_nn (S : Cloud) : 0 ≤ S.height := S.ent ▸ entropy_nonneg S.μ

lemma pair_id (h : S.separates f) : entropy S.μ ≤ H S.μ (pair Y (K f)) := by
  have hid : entropy S.μ = H S.μ id := entropy_congr (fun i => (S.μ.map_id_w i).symm)
  rw [hid]
  apply determined
  intro e he e' he' heq
  obtain ⟨hy,hk⟩ := Prod.mk.inj heq
  have hr : R e = R e' := h (mem_image_of_mem _ he) (mem_image_of_mem _ he') hk
  change R e * X e = R e' * X e' at hy
  rw [← hr] at hy
  exact Prod.ext hr (mul_left_cancel₀ (S.pos _ he).1.ne' hy)

lemma terminal (he : 0 ≤ ε) (h : S.separates f) : potential S.μ ε f ≤ H S.μ R := by
  have hp : H S.μ (K f) ≤ H S.μ R := project S.μ _ _ f (fun _ _ => rfl)
  have ht : entropy S.μ ≤ H S.μ R + H S.μ X := entropy_le_add_marginals _
  have hx : 0 ≤ H S.μ X := entropy_nonneg _
  unfold potential
  linarith [S.pair_id h,mul_le_mul_of_nonneg_left hp he,mul_nonneg he hx]

lemma bound_labels (S : Cloud) (u : Finset ℚ) (hu : S.labels ⊆ u) :
    H S.μ R ≤ Real.logb 2 u.card := by
  exact entropy_le_log2_card_of_subset _ (S.labels_map ▸ hu)

lemma zero_value (S : Cloud) : S.value (fun _ => 1) = 0 := by
  simp [value,FinDist.expect]

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceProtocolPotential

/- Erdos52/TraceSuffix.lean -/
section SourceTraceSuffix
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Combining one elementary action with a trace for the remaining
questions. The earlier key needs to determine the starting key only
on the labels retained after selecting auxiliary answers. -/

def after (g : Policy) (r : Row) : Policy := fun h => g (h ++ [r])

def prepend (r : Row) (u : Key) (S : Trace) : Trace where
  row i := Nat.casesOn (motive := fun _ => Row) i r S.row
  key i := Nat.casesOn (motive := fun _ => Key) i u S.key
  len := S.len + 1

def blank (u : Key) (g : Policy) : Trace where
  row := fun _ =>
    let P : Moduli := ⟨{2},by simp [Nat.prime_two],by simp,fun _ => 1,by simp⟩
    ⟨P,(g [] P).val,(g [] P).property⟩
  key _ := u
  len := 0

def close (r : Row) (i b : ℚ) :=
  |padicValRat r.p i - padicValRat r.p b| ≤ 4*(r.width-1)

structure Suffix (S : Trace) (g : Policy) (C : ℝ) (D : Finset ℚ) (u : Key) : Prop where
  follows : Follows g S.row S.len
  start : consistent D u (S.key 0)
  finish : Set.InjOn (S.key S.len) (↑D : Set ℚ)
  step : ∀ l < S.len, ∀ i ∈ D, ∀ b ∈ D, S.key l i = S.key l b →
    close (S.row l) i b → S.key (l+1) i = S.key (l+1) b
  control : ∀ l < S.len, ∀ i ∈ D, ∀ b ∈ D, S.key l i = S.key l b →
    Within (S.row l).P C b i

variable {S : Trace} {g : Policy} {C : ℝ} {D F : Finset ℚ} {u v : Key}

lemma blank_valid (g : Policy) (C : ℝ) (h : Set.InjOn u (↑D : Set ℚ)) :
    Suffix (blank u g) g C D u :=
  ⟨fun _ hl => False.elim (Nat.not_lt_zero _ hl),fun _ _ _ _ he => he,h,
   fun _ hl => False.elim (Nat.not_lt_zero _ hl),fun _ hl => False.elim (Nat.not_lt_zero _ hl)⟩

lemma Suffix.restrict (hs : Suffix S g C F v) (hd : D ⊆ F) (hu : consistent D u v) :
    Suffix S g C D u :=
  ⟨hs.follows,fun i hi b hb he => hs.start i (hd hi) b (hd hb) (hu i hi b hb he),
   fun _ hi _ hb => hs.finish (hd hi) (hd hb),
   fun l hl i hi b hb => hs.step l hl i (hd hi) b (hd hb),
   fun l hl i hi b hb => hs.control l hl i (hd hi) b (hd hb)⟩

lemma history_prepend (r : Row) (u : Key) (S : Trace) (i : ℕ) :
    history (prepend r u S).row (i+1) = history S.row i ++ [r] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [history,ih,history,List.cons_append];rfl

lemma Suffix.prepend_row {r : Row} (hs : Suffix S (after g r) C F v)
    (hp : r.p = (g [] r.P).val) (hd : D ⊆ F)
    (h : ∀ i ∈ D, ∀ b ∈ D, u i = u b → Within r.P C b i ∧ (close r i b → v i = v b)) :
    Suffix (prepend r u S) g C D u := by
  refine ⟨?_,fun _ _ _ _ he => he,fun _ hi _ hb => hs.finish (hd hi) (hd hb),?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact hp
    | succ i =>
      rw [history_prepend]
      exact hs.follows i (Nat.lt_of_succ_lt_succ hi)
  · intro l hl i hi b hb he hc
    cases l with
    | zero => exact hs.start i (hd hi) b (hd hb) ((h i hi b hb he).2 hc)
    | succ l => exact hs.step l (Nat.lt_of_succ_lt_succ hl) i (hd hi) b (hd hb) he hc
  · intro l hl i hi b hb he
    cases l with
    | zero => exact (h i hi b hb he).1
    | succ l => exact hs.control l (Nat.lt_of_succ_lt_succ hl) i (hd hi) b (hd hb) he

lemma Suffix.regular (hs : Suffix S g C D (fun _ => 0)) : S.Regular D C :=
  ⟨fun i hi b hb => hs.start i hi b hb rfl,hs.finish,hs.step,hs.control⟩

end Protocol
end
end Erdos52.Sample
end SourceTraceSuffix

/- Erdos52/LocalProtocol.lean -/
section SourceLocalProtocol
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! A local criterion for constructing a trace. A paid key v is frozen
within each old u class. An unpaid change of key must be justified by
one row, and every such row must decrease the log size by at least δ. -/

namespace Cloud
variable {S V : Cloud} {u v k : Key} {ε C δ : ℝ} {g g' : Policy}

def ties (S : Cloud) (u : Key) :=
  (S.edges ×ˢ S.edges).filter fun p => K u p.1 = K u p.2

def rank (S : Cloud) (u : Key) := S.edges.card^3 + (S.ties u).card

lemma rank_smaller (h : V.edges.card < S.edges.card) (u k : Key) :
    V.rank k < S.rank u := by
  have h1 : (V.ties k).card ≤ V.edges.card^2 := by
    unfold ties
    rw [sq,← card_product]
    exact card_filter_le _ _
  have h2 := Nat.pow_le_pow_left (show V.edges.card+1 ≤ S.edges.card from h) 3
  unfold rank
  nlinarith

inductive Action (S V : Cloud) (δ C : ℝ) (g : Policy) (u v k : Key) : Policy → Prop
  | aux (h : V.height ≤ S.height)
      (hk : ∀ i ∈ V.labels, ∀ b ∈ V.labels, u i = u b → v i = v b → k i = k b) :
      Action S V δ C g u v k g
  | row (r : Row) (hp : r.p = (g [] r.P).val) (h : V.height + δ ≤ S.height)
      (hk : ∀ i ∈ V.labels, ∀ b ∈ V.labels, u i = u b → v i = v b →
        Within r.P C b i ∧ (close r i b → k i = k b)) :
      Action S V δ C g u v k (after g r)

def Wins (S : Cloud) (δ C : ℝ) (g : Policy) (u : Key) (w : ℚ → ℝ) (goal : ℝ) :=
  ∃ (D : Finset ℚ) (T : Trace), D ⊆ S.labels ∧ Suffix T g C D u ∧
    δ*T.len ≤ S.height ∧ (2:ℝ)^goal ≤ ∑ i ∈ D, w i

lemma terminal_win {w : ℚ → ℝ} (he : 0 ≤ ε) (hw : ∀ i ∈ S.labels, 0 < w i)
    (h : S.separates u) : S.Wins δ C g u w (S.score ε u w) := by
  refine ⟨S.labels,blank u g,Subset.refl _,blank_valid g C h,?_,?_⟩
  · simpa [blank] using S.height_nn
  · have hsum : 0 < ∑ i ∈ S.labels, w i := sum_pos hw (S.ne.image R)
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hsum).mp
    exact (add_le_add_left (terminal he h) _).trans (S.prize_bound hw)

lemma pull_win {w : ℚ → ℝ} {goal : ℝ} (hv : V.labels ⊆ S.labels)
    (hw : ∀ i ∈ S.labels, 0 < w i) (ha : Action S V δ C g u v k g')
    (h : V.Wins δ C g' k (V.reduce u v w) goal) : S.Wins δ C g u w goal := by
  obtain ⟨F,T,hf,ht,hcost,hg⟩ := h
  obtain ⟨D,hd,hkey,hw'⟩ := prune u (fun i hi => (hw i (hv (hf hi))).le)
    (V.answer_nn u v) (fun x => V.answer_bound u v x (F.image v))
  have hd' := hd.trans hf
  have hw'' : (2:ℝ)^goal ≤ ∑ i ∈ D, w i := hg.trans hw'
  cases ha with
  | aux h hk =>
    exact ⟨D,T,hd'.trans hv,ht.restrict hd (fun i hi b hb he =>
      hk i (hd' hi) b (hd' hb) he (hkey i hi b hb he)),hcost.trans h,hw''⟩
  | row r hp h hk =>
    refine ⟨D,prepend r u T,hd'.trans hv,ht.prepend_row hp hd (fun i hi b hb he =>
      hk i (hd' hi) b (hd' hb) he (hkey i hi b hb he)),?_,hw''⟩
    simp only [prepend,Nat.cast_add,Nat.cast_one]
    linarith

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceLocalProtocol

/- Erdos52/ProtocolInduction.lean -/
section SourceProtocolInduction
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Strong induction with arbitrary positive prizes. Auxiliary
prescriptions and the selected label set are produced together. -/

namespace Cloud
variable {ε δ C : ℝ}

def Progress (S : Cloud) (ε δ C : ℝ) (u : Key) :=
  ∀ (w : ℚ → ℝ), (∀ i ∈ S.labels, 0 < w i) → ∀ g : Policy,
    ∃ (V : Cloud) (v k : Key) (g' : Policy), V.labels ⊆ S.labels ∧
      V.rank k < S.rank u ∧ Action S V δ C g u v k g' ∧
      S.score ε u w + V.charge u v ≤ V.score ε k w

def LocalStep (ε δ C : ℝ) :=
  ∀ (S : Cloud) (u : Key), ¬S.separates u → S.Progress ε δ C u

theorem win (hl : LocalStep ε δ C) (he : 0 ≤ ε)
    (S : Cloud) (u : Key) (w : ℚ → ℝ) (hw : ∀ i ∈ S.labels, 0 < w i) (g : Policy) :
    S.Wins δ C g u w (S.score ε u w) := by
  generalize hr : S.rank u = m
  induction m using Nat.strong_induction_on generalizing S u w g with
  | h m ih =>
    by_cases hd : S.separates u
    · exact terminal_win he hw hd
    obtain ⟨V,v,k,g',hv,hk,ha,hs⟩ := hl S u hd w hw g
    have hw' : ∀ i ∈ V.labels, 0 < V.reduce u v w i :=
      fun i hi => mul_pos (hw i (hv hi)) (V.answer_pos u v hi)
    have hh := ih (V.rank k) (hk.trans_eq hr) V k _ hw' g' rfl
    apply pull_win hv hw ha
    obtain ⟨D,T,hd',ht,hcost,hgain⟩ := hh
    refine ⟨D,T,hd',ht,hcost,le_trans ?_ hgain⟩
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold score at hs ⊢
    rw [V.value_reduce (fun i hi => hw i (hv hi))]
    linarith

theorem trace_of_local (hl : LocalStep ε δ C) (he : 0 ≤ ε) (S : Cloud) (g : Policy) :
    ∃ (D : Finset ℚ) (T : Trace), D ⊆ S.labels ∧
      (2:ℝ)^(potential S.μ ε (fun _ => 0)) ≤ (D.card:ℝ) ∧
      δ*T.len ≤ S.height ∧ Follows g T.row T.len ∧ T.Regular D C := by
  obtain ⟨D,T,hd,ht,hcost,hc⟩ :=
    win hl he S (fun _ => 0) (fun _ => 1) (fun _ _ => one_pos) g
  refine ⟨D,T,hd,?_,hcost,ht.follows,ht.regular⟩
  simpa only [score,S.zero_value,add_zero,sum_const,nsmul_eq_mul,mul_one] using hc

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceProtocolInduction

/- Erdos52/InitialCloud.lean -/
section SourceInitialCloud
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Use uniform incidences directly. Correlation losses are paid from
their number, with no choice of endpoint and no change of measure. -/

variable {E Z : Finset ℚ} {n J : ℕ} {a θ ε : ℝ}

def links (E Z : Finset ℚ) := (E ×ˢ Z).filter fun e => Y e ∈ Z

lemma link_size (h : ∀ i ∈ E, mulOverlap Z n θ i) :
    (E.card:ℝ)*((n:ℝ)^(-θ)*Z.card) ≤ ((links E Z).card:ℝ) := by
  have he : (links E Z).card = ∑ i ∈ E, ((links E Z).filter fun e => R e = i).card :=
    card_eq_sum_card_fiberwise (f := R) (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
  rw [he,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  have hm := h i hi
  apply hm.2.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun y => (i,y/i))
  · intro y hy
    obtain ⟨hz,hy'⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    change (i,i*x/i) ∈ (links E Z).filter (fun e => R e = i)
    rw [mul_div_cancel_left₀ _ hm.1.ne']
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hx⟩,hz⟩,rfl⟩
  · intro x hx y hy heq
    exact (div_left_inj' hm.1.ne').mp (Prod.mk.inj heq).2

lemma get_cloud (hn : 1 < (n:ℝ)) (hz : Z.Nonempty) (hp : Positive Z)
    (he : E.Nonempty) (h : ∀ i ∈ E, mulOverlap Z n θ i) :
    ∃ S : Cloud, S.labels ⊆ E ∧
      Real.logb 2 E.card + Real.logb 2 Z.card - θ*Real.logb 2 n ≤ S.height ∧
      S.height ≤ Real.logb 2 E.card + Real.logb 2 Z.card ∧
      H S.μ X ≤ Real.logb 2 Z.card ∧ H S.μ Y ≤ Real.logb 2 Z.card := by
  have hn0 : 0 < (n:ℝ) := by linarith
  have he' : 0 < (E.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr he)
  have hz' : 0 < (Z.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hz)
  have hlo := link_size h
  have h0 : 0 < (E.card:ℝ)*((n:ℝ)^(-θ)*Z.card) := by positivity
  let S : Cloud := ⟨links E Z,card_pos.mp (Nat.cast_pos.mp (h0.trans_le hlo)),by
    intro e hmem
    obtain ⟨hi,hx⟩ := mem_product.mp (mem_filter.mp hmem).1
    exact ⟨(h _ hi).1,hp _ hx⟩⟩
  refine ⟨S,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (mem_filter.mp he).1).1
  · have h₁ := Real.logb_le_logb_of_le (b := 2) (by norm_num) h0 hlo
    rw [Real.logb_mul he'.ne' (by positivity),Real.logb_mul (by positivity) hz'.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hn0] at h₁
    change _ ≤ Real.logb 2 (links E Z).card
    linarith
  · have hhi : (S.edges.card:ℝ) ≤ ((E ×ˢ Z).card:ℝ) :=
      Nat.cast_le.mpr (card_filter_le _ _)
    rw [card_product,Nat.cast_mul] at hhi
    rw [← Real.logb_mul he'.ne' hz'.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr S.ne)) hhi
  · apply entropy_le_log2_card_of_subset
    intro x hx
    simp only [FinDist.map,mem_image] at hx
    obtain ⟨e,he,rfl⟩ := hx
    exact (mem_product.mp (mem_filter.mp he).1).2
  · apply entropy_le_log2_card_of_subset
    intro y hy
    simp only [FinDist.map,mem_image] at hy
    obtain ⟨e,he,rfl⟩ := hy
    exact (mem_filter.mp he).2

lemma initial_potential (S : Cloud) (he : S.labels ⊆ E) (hε : 0 ≤ ε)
    (hlo : Real.logb 2 E.card + Real.logb 2 Z.card - θ*Real.logb 2 n ≤ S.height)
    (hx : H S.μ X ≤ Real.logb 2 Z.card) (hy : H S.μ Y ≤ Real.logb 2 Z.card) :
    Real.logb 2 E.card - ε*(Real.logb 2 Z.card + Real.logb 2 E.card) -
      4*θ*Real.logb 2 n ≤ potential S.μ ε (fun _ => 0) := by
  have hK : H S.μ (pair Y (K (fun _ => 0))) = H S.μ Y :=
    pair_recover _ _ _ (fun _ => 0) (fun _ _ => rfl)
  have hnn : 0 ≤ (1+ε)*H S.μ (K (fun _ => 0)) :=
    mul_nonneg (by positivity) (entropy_nonneg _)
  unfold potential
  rw [S.ent,hK]
  linarith [mul_le_mul_of_nonneg_left (add_le_add hx (S.bound_labels E he))
    (by positivity : 0 ≤ 3+ε)]

end Protocol
end
end Erdos52.Sample
end SourceInitialCloud

/- Erdos52/LocalSampling.lean -/
section SourceLocalSampling
/-! The local step has no asymptotic size parameters, support bound,
overlap hypotheses, auxiliary label count or predetermined tests. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Sample Sample.Protocol Congruence

def LocalSampling : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Cloud.LocalStep ε δ C

theorem rows_of_local (hs : LocalSampling) : RowSampling := by
  intro a ha ha' θ _ ht J _hJ
  let ε := a/((J:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) J]
  obtain ⟨δ,C,hδ,hC,hl⟩ := hs ε he he'
  refine ⟨((J:ℝ)+1)/δ,C,by positivity,hC,2,?_⟩
  intro n hn Z E hz hp hsize hlo hhi hmul g
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hne : E.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hlo))
  obtain ⟨S,hsub,hlow,hhigh,hx,hy⟩ := get_cloud hn' hz hp hne hmul
  have hlog := Real.logb_pos (by norm_num : (1:ℝ) < 2) hn'
  have heL := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlo
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn0] at heL
  have heU := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr (card_pos.mpr hne)) (Nat.cast_le.mpr hhi)
  have hzU := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr (card_pos.mpr hz)) (Nat.cast_le.mpr hsize)
  rw [Nat.cast_pow,Real.logb_pow] at hzU
  have hpot : a*60*Real.logb 2 n ≤ potential S.μ ε (fun _ => 0) := by
    apply le_trans _ (initial_potential S hsub he.le hlow hx hy)
    have hel : ε*((J:ℝ)*Real.logb 2 n+Real.logb 2 n) = a*Real.logb 2 n := by
      unfold ε
      field_simp
    linarith [mul_le_mul_of_nonneg_left (add_le_add hzU heU) he.le,
      mul_le_mul_of_nonneg_right ht hlog.le,mul_pos ha hlog]
  obtain ⟨F,T,hf,hs',ht',hg,hv⟩ := Cloud.trace_of_local hl he.le S g
  refine ⟨F,T,hf.trans hsub,?_,?_,hg,hv⟩
  · apply le_trans _ hs'
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hpot
    rw [show a*60*Real.logb 2 n = Real.logb 2 n * (a*((60:ℕ):ℝ)) by push_cast;ring,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb (by norm_num) (by norm_num) hn0,
      Real.rpow_mul_natCast hn0.le] at hr
    exact hr
  · apply le_of_mul_le_mul_left _ hδ
    rw [← mul_assoc,mul_div_cancel₀ _ hδ.ne']
    exact ht'.trans (hhigh.trans (by linarith))

theorem integer_sum_product_of_local_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : LocalSampling) : IntegerSumProduct :=
  integer_sum_product_of_rows_and_geometry gp hl (rows_of_local hs)

end Erdos52
end SourceLocalSampling

/- Erdos52/ObservationEntropy.lean -/
section SourceObservationEntropy
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Entropy bookkeeping for local moves. All quantities are functions
of observables on the same finite distribution. -/

variable {Ω A B D G : Type}

def uncertainty (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) :=
  H μ (pair X Y) - H μ Y

def information (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) :=
  H μ X - uncertainty μ X Y

def mirrors (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) :=
  ∀ e ∈ μ.supp, ∀ b ∈ μ.supp, X e = X b ↔ Y e = Y b

lemma same_H {μ : FinDist Ω} {f : Ω → A} {g : Ω → B} (h : mirrors μ f g) :
    H μ f = H μ g :=
  le_antisymm (determined μ _ _ fun i hi b hb => (h i hi b hb).mpr)
    (determined μ _ _ fun i hi b hb => (h i hi b hb).mp)

lemma flip_H (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) :
    H μ (pair f g) = H μ (pair g f) := by
  apply same_H
  intro i _ b _
  simp only [pair,Prod.mk.injEq,and_comm]

lemma uncertainty_nn (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) :
    0 ≤ uncertainty μ f g := by
  rw [uncertainty,flip_H]
  exact sub_nonneg.mpr (pair_left μ _ _)

lemma uncertainty_le (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) :
    uncertainty μ f g ≤ H μ f := by
  rw [uncertainty,← mean]
  exact mean_le _ _ _

lemma info_nn (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) :
    0 ≤ information μ f g := sub_nonneg.mpr (uncertainty_le μ f g)

lemma info_flip (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) :
    information μ f g = information μ g f := by
  unfold information uncertainty
  rw [flip_H μ f g]
  ring

lemma uncertainty_mono (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) (h : Ω → D)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, g i = g j → h i = h j) :
    uncertainty μ f g ≤ uncertainty μ f h := by
  obtain ⟨e,_⟩ := μ.supp_nonempty
  let u := fun b => if hh : ∃ i ∈ μ.supp, g i = b then h hh.choose else h e
  have he (i : Ω) (hi : i ∈ μ.supp) : u (g i) = h i := by
    have hh : ∃ j ∈ μ.supp, g j = g i := ⟨i,hi,rfl⟩
    rw [show u (g i) = h hh.choose by simp [u,hh]]
    exact hp _ hh.choose_spec.1 _ hi hh.choose_spec.2
  have ht := condEntropy_le_of_map_snd (μ.map (pair f g)) u
  simp only [condEntropy,entropy_map_comp] at ht
  change uncertainty μ f g ≤ uncertainty μ f (u ∘ g) at ht
  apply ht.trans_eq
  unfold uncertainty
  rw [congr_H μ (u ∘ g) h he,
    congr_H μ (pair f (u ∘ g)) (pair f h) (fun i hi => Prod.ext rfl (he i hi))]

lemma uncertain_zero (μ : FinDist Ω) (f : Ω → A) (g : Ω → B)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, g i = g j → f i = f j) :
    uncertainty μ f g = 0 := by
  apply le_antisymm _ (uncertainty_nn _ _ _)
  exact sub_nonpos.mpr (determined μ _ _ (fun i hi j hj he =>
    Prod.ext (hp i hi j hj he) he))

def refineKey [Encodable A] (u : Key) (f : ℚ → A) : Key :=
  fun r => Nat.pair (u r) (Encodable.encode (f r))

lemma refine_iff [Encodable A] (u : Key) (f : ℚ → A) (i b : ℚ) :
    refineKey u f i = refineKey u f b ↔ u i = u b ∧ f i = f b := by
  rw [refineKey,refineKey,Nat.pair_eq_pair,Encodable.encode_injective.eq_iff]

end Protocol
end
end Erdos52.Sample
end SourceObservationEntropy

/- Erdos52/CloudSlices.lean -/
section SourceCloudSlices
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Conditioning uniform edges on an observable gives a uniform
edge set. Endpoints of every resulting incidence remain positive. -/

lemma law_ext {Ω : Type} {μ ν : FinDist Ω} (hs : μ.supp = ν.supp) (hw : μ.w = ν.w) :
    μ = ν := by
  cases μ
  cases ν
  congr
lemma expect_given {Ω A : Type} (μ : FinDist Ω) (B : Ω → A) (f : Ω → ℝ)
    (hp : ∀ b ∈ (μ.map B).supp, 0 < (μ.map B).w b) :
    (μ.map B).expect (fun b => (given μ B b).expect f) = μ.expect f := by
  unfold FinDist.expect
  conv_rhs => rw [← sum_fiberwise_of_maps_to
    (fun i hi => show B i ∈ μ.supp.image B from mem_image_of_mem _ hi) _]
  apply sum_congr rfl
  intro b hb
  have hb' := hp b hb
  dsimp only
  rw [given,dite_eq_left hb',mul_sum]
  apply sum_congr rfl
  intro i hi
  have he := (mem_filter.mp hi).2
  dsimp only [FinDist.cond]
  rw [ite_eq_left he,← mul_assoc]
  exact congrArg (· * f i) (mul_div_cancel₀ _ hb'.ne')

namespace Cloud
variable {A : Type} (S : Cloud) (B : Edge → A)

def slice (b : A) : Cloud :=
  if h : (S.edges.filter fun e => B e = b).Nonempty then
    ⟨_,h,fun e he => S.pos e (mem_filter.mp he).1⟩
  else S

lemma slice_edges {b : A} (hb : b ∈ (S.μ.map B).supp) :
    (S.slice B b).edges = S.edges.filter (fun e => B e = b) := by
  have he : (S.edges.filter fun e => B e = b).Nonempty := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    exact ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
  rw [slice,dite_eq_left he]

lemma slice_sub {b : A} (hb : b ∈ (S.μ.map B).supp) :
    (S.slice B b).edges ⊆ S.edges := by rw [slice_edges S B hb]; exact filter_subset _ _

lemma slice_prob {b : A} (hb : b ∈ (S.μ.map B).supp) :
    (S.μ.map B).w b = ((S.slice B b).edges.card:ℝ) / S.edges.card := by
  rw [slice_edges S B hb,div_eq_mul_inv,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro e he
  exact ite_eq_left (mem_filter.mp he).1

lemma law_slice {b : A} (hb : b ∈ (S.μ.map B).supp) :
    (S.slice B b).μ = given S.μ B b := by
  have hp := S.map_pos B hb
  rw [given,dite_eq_left hp]
  have hn : (0:ℝ) < S.edges.card := Nat.cast_pos.mpr (card_pos.mpr S.ne)
  have hn' : (0:ℝ) < (S.slice B b).edges.card :=
    Nat.cast_pos.mpr (card_pos.mpr (S.slice B b).ne)
  have hh := S.slice_edges B hb
  have hq : S.μ.prob (fun e => B e = b) = ((S.slice B b).edges.card:ℝ) / S.edges.card :=
    S.slice_prob B hb
  have hw : (S.slice B b).μ.w = (S.μ.cond (fun e => B e = b) hp).w := by
    funext e
    dsimp only [FinDist.cond]
    rw [hq]
    conv_lhs => dsimp only [μ,FinDist.uniform]
    by_cases he : e ∈ (S.slice B b).edges
    · simp only [he,ite_true]
      rw [hh] at he
      obtain ⟨he,hbe⟩ := mem_filter.mp he
      rw [ite_eq_left hbe,show S.μ.w e = (S.edges.card:ℝ)⁻¹ by simp [μ,FinDist.uniform,he]]
      field_simp
    · simp only [he,ite_false]
      rw [hh] at he
      split
      · next heq =>
        have hnmem : e ∉ S.edges := fun h => he (mem_filter.mpr ⟨h,heq⟩)
        rw [S.μ.w_zero_of_not_mem _ hnmem,zero_div]
      · rfl
  exact law_ext hh hw

lemma average_value (w : ℚ → ℝ) :
    (S.μ.map B).expect (fun b => (S.slice B b).value w) = S.value w := by
  refine Eq.trans ?_ (expect_given S.μ B (fun e => Real.logb 2 (w (R e))) (fun _ h => S.map_pos B h))
  apply sum_congr rfl
  intro b hb
  dsimp only
  rw [value,S.law_slice B hb]

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceCloudSlices

/- Erdos52/EndpointGain.lean -/
section SourceEndpointGain
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Splitting on an arbitrary function of X. The lower bound keeps
twice the information with the label, including rare answers. -/

namespace Cloud

variable {A D : Type} (S : Cloud) (B : Edge → A)

lemma average_H (f : Edge → D) :
    (S.μ.map B).expect (fun b => H (S.slice B b).μ f) =
      H S.μ f - information S.μ B f := by
  rw [info_flip,information,sub_sub_cancel,uncertainty,← mean]
  apply sum_congr rfl
  intro b hb
  dsimp only
  rw [S.law_slice B hb]

lemma average_entropy :
    (S.μ.map B).expect (fun b => entropy (S.slice B b).μ) =
      entropy S.μ - H S.μ B := by
  have hid (V : Cloud) : entropy V.μ = H V.μ id :=
    entropy_congr fun i => (V.μ.map_id_w i).symm
  simp only [hid]
  rw [average_H,information,uncertain_zero S.μ B id (fun _ _ _ _ he => congrArg B he),sub_zero]

lemma average_X (h : ∀ e ∈ S.edges, ∀ e' ∈ S.edges, X e = X e' → B e = B e') :
    (S.μ.map B).expect (fun b => H (S.slice B b).μ X) = H S.μ X - H S.μ B := by
  rw [average_H,information,uncertain_zero _ _ _ h,sub_zero]

lemma label_info (u : Key) : information S.μ B (K u) ≤ information S.μ B R :=
  sub_le_sub_left (uncertainty_mono S.μ B R (K u)
    (fun _ _ _ _ he => congrArg u he)) _

lemma average_gain {ε : ℝ} (he : 0 ≤ ε) (u : Key) (w : ℚ → ℝ)
    (h : ∀ e ∈ S.edges, ∀ e' ∈ S.edges, X e = X e' → B e = B e') :
    S.score ε u w + (ε*H S.μ B + 2*information S.μ B R -
      uncertainty S.μ B (pair Y (K u))) ≤
      (S.μ.map B).expect (fun b => (S.slice B b).score ε u w) := by
  unfold score potential
  rw [FinDist.expect_add,S.average_value,FinDist.expect_add,expect_sub,expect_sub,
    FinDist.expect_const_mul,FinDist.expect_const_mul,FinDist.expect_const_mul,
    FinDist.expect_add,S.average_X B h,S.average_entropy,
    S.average_H B R,S.average_H B (pair Y (K u)),S.average_H B (K u)]
  have h1 := mul_le_mul_of_nonneg_left (S.label_info B u) (by positivity : 0 ≤ 1+ε)
  rw [show information S.μ B (pair Y (K u)) =
    H S.μ B - uncertainty S.μ B (pair Y (K u)) from rfl]
  linarith

lemma pick {y : ℝ} {f : A → ℝ} (h : y ≤ (S.μ.map B).expect f) :
    ∃ b ∈ (S.μ.map B).supp, y ≤ f b := by
  rw [← (S.μ.map B).expect_const y] at h
  obtain ⟨b,hb,hle⟩ := exists_le_of_sum_le (S.μ.map B).supp_nonempty h
  exact ⟨b,hb,le_of_mul_le_mul_left hle (S.map_pos B hb)⟩

lemma slice_smaller (h : ∃ i ∈ S.edges, ∃ j ∈ S.edges, B i ≠ B j)
    {b : A} (hb : b ∈ (S.μ.map B).supp) :
    (S.slice B b).edges.card < S.edges.card := by
  apply card_lt_card
  rw [ssubset_iff_of_subset (S.slice_sub B hb),slice_edges S B hb]
  obtain ⟨i,hi,j,hj,hne⟩ := h
  by_cases h' : B i = b
  · exact ⟨j,hj,fun h => hne (h'.trans (mem_filter.mp h).2.symm)⟩
  · exact ⟨i,hi,fun h => h' (mem_filter.mp h).2⟩

theorem endpoint {ε δ C : ℝ} (he : 0 ≤ ε) (u : Key)
    (h : ∀ i ∈ S.edges, ∀ j ∈ S.edges, X i = X j → B i = B j)
    (hn : ∃ i ∈ S.edges, ∃ j ∈ S.edges, B i ≠ B j)
    (hc : uncertainty S.μ B (pair Y (K u)) ≤ ε*H S.μ B + 2*information S.μ B R) :
    S.Progress ε δ C u := by
  intro w _ g
  have ha := S.average_gain B he u w h
  obtain ⟨b,hb,hb'⟩ := S.pick B ((le_add_of_nonneg_right (sub_nonneg.mpr hc)).trans ha)
  have hs := S.slice_smaller B hn hb
  have hcost : (S.slice B b).charge u u = 0 := by
    rw [charge,pair_recover _ (K u) (K u) id (fun _ _ => rfl),sub_self]
  refine ⟨S.slice B b,u,u,g,image_mono _ (S.slice_sub B hb),
    rank_smaller hs _ _,Action.aux ?_ (fun _ _ _ _ he _ => he),by simpa only [hcost,add_zero] using hb'⟩
  exact Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (card_pos.mpr (S.slice B b).ne)) (Nat.cast_le.mpr hs.le)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceEndpointGain

/- Erdos52/LabelQuestion.lean -/
section SourceLabelQuestion
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! An auxiliary question predicted from the second endpoint is a
profitable refinement. The rank falls even for a highly biased bit. -/

namespace Cloud
variable {S : Cloud} {ε δ C : ℝ} {u : Key} {A : Type} [Encodable A] {f : ℚ → A}

def distinguishes (S : Cloud) (u : Key) (f : ℚ → A) :=
  ∃ i ∈ S.labels, ∃ j ∈ S.labels, u i = u j ∧ f i ≠ f j

lemma rank_refine (h : S.distinguishes u f) : S.rank (refineKey u f) < S.rank u := by
  have hs : S.ties (refineKey u f) ⊆ S.ties u := by
    intro p hp
    obtain ⟨ht,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ht,((refine_iff u f _ _).mp hp).1⟩
  apply Nat.add_lt_add_left
  apply card_lt_card
  rw [ssubset_iff_of_subset hs]
  obtain ⟨i,hi,j,hj,he,hn⟩ := h
  obtain ⟨e,he',rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact ⟨(e,b),mem_filter.mpr ⟨mem_product.mpr ⟨he',hb⟩,he⟩,
    fun h => hn ((refine_iff u f _ _).mp (mem_filter.mp h).2).2⟩

lemma refine_gain (S : Cloud) (u : Key) (f : ℚ → A) :
    H S.μ (K (refineKey u f)) =
      H S.μ (pair (f ∘ R) (K u)) := by
  apply same_H
  intro e _ b _
  simp only [K,refine_iff,pair,Prod.mk.injEq,Function.comp_apply,R,and_comm]

lemma refine_cost (S : Cloud) (u : Key) (f : ℚ → A) :
    H S.μ (pair Y (K (refineKey u f))) =
      H S.μ (pair (f ∘ R) (pair Y (K u))) := by
  apply same_H
  intro e _ b _
  simp only [K,refine_iff,pair,Prod.mk.injEq,Function.comp_apply,R]
  tauto

lemma charge_refine (S : Cloud) (u : Key) (f : ℚ → A) :
    S.charge u (refineKey u f) = uncertainty S.μ (f ∘ R) (K u) := by
  unfold charge uncertainty
  congr 1
  apply same_H
  intro e _ b _
  simp only [K,refine_iff,pair,Prod.mk.injEq,Function.comp_apply,R]
  tauto

theorem auxiliary (h : S.distinguishes u f)
    (hp : uncertainty S.μ (f ∘ R) (pair Y (K u)) ≤ ε * uncertainty S.μ (f ∘ R) (K u)) :
    S.Progress ε δ C u := by
  intro w _ g
  refine ⟨S,refineKey u f,refineKey u f,g,Subset.refl _,rank_refine h,
    Action.aux le_rfl (fun _ _ _ _ _ h => h),?_⟩
  rw [charge_refine]
  unfold score potential uncertainty at *
  rw [refine_gain,refine_cost]
  linarith

lemma constant_endpoint (he : 0 ≤ ε) (h : ¬S.separates u)
    (hx : ∀ i ∈ S.edges, ∀ j ∈ S.edges, K u i = K u j → X i = X j) :
    S.Progress ε δ C u := by
  have hd : S.distinguishes u (id : ℚ → ℚ) := by
    by_contra h'
    apply h
    exact fun i hi j hj he => by_contra fun hij => h' ⟨i,hi,j,hj,he,hij⟩
  apply auxiliary hd
  apply le_trans _ (mul_nonneg he (uncertainty_nn _ _ _))
  apply le_of_eq
  apply uncertain_zero
  intro i hi j hj heq
  obtain ⟨hy,hk⟩ := Prod.mk.inj heq
  change R i * X i = R j * X j at hy
  rw [← hx i hi j hj hk] at hy
  exact mul_right_cancel₀ (S.pos _ hi).2.ne' hy

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceLabelQuestion

/- Erdos52/ChargeBounds.lean -/
section SourceChargeBounds
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! A refinement into exact answers may be paid, while the response
recorded in the trace is free. Conditional entropy bounds the charge
on average even if the new endpoint cell is fixed first. -/

namespace Cloud
variable {S : Cloud} {u v k : Key} {ε : ℝ} {A : Type}

lemma charge_eq (h : consistent S.labels v u) :
    S.charge u v = H S.μ (K v) - H S.μ (K u) := by
  unfold charge
  congr 1
  apply same_H
  intro i hi j hj
  simp only [pair,Prod.mk.injEq]
  exact ⟨And.right,fun he => ⟨h _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) he,he⟩⟩

lemma charge_as_uncertainty (S : Cloud) (u v : Key) :
    S.charge u v = uncertainty S.μ (K v) (K u) := by
  rw [charge,uncertainty,flip_H]

lemma more_info (h : consistent S.labels v u) :
    H S.μ (pair Y (K v)) - H S.μ (pair Y (K u)) =
      uncertainty S.μ (K v) (pair Y (K u)) := by
  unfold uncertainty
  congr 1
  apply same_H
  intro i hi j hj
  simp only [pair,Prod.mk.injEq]
  exact ⟨fun ⟨hy,hv⟩ => ⟨hv,hy,h _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) hv⟩,
    fun ⟨hv,hy,_⟩ => ⟨hy,hv⟩⟩

lemma answer_gain (h : consistent S.labels v u) (ε : ℝ) (w : ℚ → ℝ) :
    S.score ε v w - S.score ε u w =
    (1+ε)*S.charge u v - uncertainty S.μ (K v) (pair Y (K u)) := by
  rw [charge_eq h,← more_info h]
  unfold score potential
  ring

lemma free_gain (h : consistent S.labels k v) (he : 0 ≤ ε) (w : ℚ → ℝ) :
    S.score ε v w ≤ S.score ε k w := by
  have hm := uncertainty_mono S.μ (K k) (pair Y (K v)) (K v)
    (fun _ _ _ _ h => (Prod.mk.inj h).2)
  apply sub_nonneg.mp
  rw [answer_gain h,charge_as_uncertainty]
  linarith [mul_nonneg he (uncertainty_nn S.μ (K k) (K v))]

lemma average_charge (S : Cloud) (B : Edge → A) (u v : Key) :
    (S.μ.map B).expect (fun b => (S.slice B b).charge u v) ≤ S.charge u v := by
  simp only [charge]
  rw [expect_sub,average_H,average_H]
  have hm := uncertainty_mono S.μ B (pair (K u) (K v)) (K u)
    (fun _ _ _ _ h => (Prod.mk.inj h).1)
  unfold information
  linarith

def net (S : Cloud) (ε : ℝ) (u v k : Key) (B : Edge → A) :=
  ε*S.charge u v - uncertainty S.μ (K v) (pair Y (K u)) +
    (ε*H S.μ B + 2*information S.μ B R - uncertainty S.μ B (pair Y (K k)))

lemma average_net (hu : consistent S.labels v u) (hv : consistent S.labels k v)
    (he : 0 ≤ ε) (B : Edge → A) (hb : ∀ i ∈ S.edges, ∀ j ∈ S.edges, X i = X j → B i = B j)
    (w : ℚ → ℝ) : S.score ε u w + S.net ε u v k B ≤
      (S.μ.map B).expect (fun b => (S.slice B b).score ε k w - (S.slice B b).charge u v) := by
  rw [expect_sub]
  unfold net
  linarith [S.average_gain B he k w hb,S.average_charge B u v,
    answer_gain hu ε w,free_gain hv he w]

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceChargeBounds

/- Erdos52/GuardedRows.lean -/
section SourceGuardedRows
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! A row may be used only after a preliminary yes/no question.
The gain on the successful branch pays for the information cost of
that question on both branches. -/

namespace Cloud
variable {S V : Cloud} {u v k : Key} {δ C ε : ℝ} {r : Row}
    {w : ℚ → ℝ} {g : Policy} {A : Type} {B : Edge → A}

def Stuck (S : Cloud) (ε δ C : ℝ) (u : Key) (w : ℚ → ℝ) (g : Policy) :=
  ∀ (V : Cloud) (v k : Key) (g' : Policy), V.labels ⊆ S.labels →
    V.rank k < S.rank u → Action S V δ C g u v k g' →
    V.score ε k w - V.charge u v < S.score ε u w

lemma progress_of_no_stuck
    (h : ∀ w : ℚ → ℝ, (∀ i ∈ S.labels, 0 < w i) → ∀ g, ¬ S.Stuck ε δ C u w g) :
    S.Progress ε δ C u := by
  intro w hw g
  have he := h w hw g
  unfold Stuck at he
  push Not at he
  obtain ⟨V,v,k,g',hl,hr,ha,hg⟩ := he
  exact ⟨V,v,k,g',hl,hr,ha,le_sub_iff_add_le.mp hg⟩

lemma smaller_of_drop (hd : 0 < δ) (hh : V.height + δ ≤ S.height) :
    V.edges.card < S.edges.card := by
  by_contra! h
  have h' : S.height ≤ V.height := Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (card_pos.mpr S.ne)) (Nat.cast_le.mpr h)
  linarith

structure Eligible (V : Cloud) (δ C : ℝ) (u v k : Key) (r : Row) (B : Edge → A) : Prop where
  paid : consistent V.labels v u
  response : consistent V.labels k v
  depends : ∀ i ∈ V.edges, ∀ j ∈ V.edges, X i = X j → B i = B j
  drops : ∀ b ∈ (V.μ.map B).supp, (V.slice B b).height + δ ≤ V.height
  geometry : ∀ i ∈ V.labels, ∀ j ∈ V.labels, v i = v j →
    Within r.P C j i ∧ (close r i j → k i = k j)

lemma height_le (h : V.edges ⊆ S.edges) : V.height ≤ S.height :=
  Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr V.ne))
    (Nat.cast_le.mpr (card_le_card h))

lemma row_fails (hs : S.Stuck ε δ C u w g) (he : 0 ≤ ε) (hd : 0 < δ)
    (hv : V.edges ⊆ S.edges) (hr : r.p = (g [] r.P).val) (h : V.Eligible δ C u v k r B) :
    V.score ε u w + V.net ε u v k B < S.score ε u w := by
  obtain ⟨b,hb,hb'⟩ := V.pick B (average_net h.paid h.response he B h.depends w)
  have hle := (h.drops b hb).trans (height_le hv)
  have hsub : (V.slice B b).labels ⊆ V.labels := image_mono _ (V.slice_sub B hb)
  exact hb'.trans_lt (hs _ v k _ (hsub.trans (image_mono _ hv))
    (rank_smaller (smaller_of_drop hd hle) u k)
    (Action.row r hr hle (fun i hi j hj _ => h.geometry i (hsub hi) j (hsub hj))))

lemma free_fails (hs : S.Stuck ε δ C u w g) (h : V.edges ⊆ S.edges)
    (hne : V.edges.card < S.edges.card) : V.score ε u w < S.score ε u w := by
  have hz : V.charge u u = 0 := by
    rw [charge,pair_recover V.μ (K u) (K u) id (fun _ _ => rfl),sub_self]
  simpa only [hz,sub_zero] using hs V u u g (image_mono _ h) (rank_smaller hne _ _)
    (Action.aux (height_le h) (fun _ _ _ _ h _ => h))

lemma lost_guard (hs : S.Stuck ε δ C u w g) (he : 0 ≤ ε)
    (G : Edge → Bool) (hg : ∀ i ∈ S.edges, ∀ j ∈ S.edges, X i = X j → G i = G j)
    (hb : true ∈ (S.μ.map G).supp) :
    (S.μ.map G).w true * (S.score ε u w - (S.slice G true).score ε u w) ≤ H S.μ G := by
  let f := fun b => S.score ε u w - (S.slice G b).score ε u w
  have h : (S.μ.map G).expect f ≤ H S.μ G := by
    unfold f
    rw [expect_sub,FinDist.expect_const]
    linarith [S.average_gain G he u w hg,uncertainty_le S.μ G (pair Y (K u)),
      info_nn S.μ G R,mul_nonneg he (show 0 ≤ H S.μ G from entropy_nonneg _)]
  apply le_trans _ h
  apply single_le_sum (f := fun b => (S.μ.map G).w b * f b) _ hb
  intro b hb'
  apply mul_nonneg ((S.μ.map G).w_nonneg b)
  apply sub_nonneg.mpr
  by_cases hn : ∃ i ∈ S.edges, ∃ j ∈ S.edges, G i ≠ G j
  · exact (free_fails hs (S.slice_sub G hb') (S.slice_smaller G hn hb')).le
  · have heq : S.slice G b = S := by
      have hx := S.slice_edges G hb'
      simp only [FinDist.map,mem_image] at hb'
      obtain ⟨e,he,rfl⟩ := hb'
      have hh : (S.slice G (G e)).edges = S.edges := by
        rw [hx]
        simp only [filter_eq_self]
        exact fun i hi => by_contra fun h => hn ⟨i,hi,e,he,h⟩
      exact (by
        generalize S.slice G (G e) = V at hh ⊢
        cases S
        cases V
        congr)
    exact le_of_eq (congrArg (fun V : Cloud => V.score ε u w) heq)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceGuardedRows

/- Erdos52/StableQuestions.lean -/
section SourceStableQuestions
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Only states where every single bit is sufficiently hard to predict
need the construction of a new row. The resulting sufficient condition
contains no prize, recursive call or sampling policy. -/

namespace Cloud
variable {S : Cloud} {u : Key} {ε δ C : ℝ}

structure Stable (S : Cloud) (ε : ℝ) (u : Key) : Prop where
  label : ∀ f : ℚ → Bool,
    ε*uncertainty S.μ (f ∘ R) (K u) ≤ uncertainty S.μ (f ∘ R) (pair Y (K u))
  endpoint : ∀ b : ℚ → Bool, ε*H S.μ (b ∘ X) + 2*information S.μ (b ∘ X) R ≤
    uncertainty S.μ (b ∘ X) (pair Y (K u))

lemma stable_of_no_progress (he : 0 ≤ ε) (h : ¬S.Progress ε δ C u) :
    S.Stable ε u := by
  constructor
  · intro f
    by_cases hd : S.distinguishes u f
    · exact le_of_not_gt (fun hp => h (auxiliary hd hp.le))
    · have hz : uncertainty S.μ (f ∘ R) (K u) = 0 := by
        apply uncertain_zero
        intro i hi j hj he
        exact by_contra (fun hn => hd ⟨_,mem_image_of_mem _ hi,_,mem_image_of_mem _ hj,he,hn⟩)
      rw [hz,mul_zero]
      exact uncertainty_nn _ _ _
  · intro b
    let B := b ∘ X
    by_cases hn : ∃ i ∈ S.edges, ∃ j ∈ S.edges, B i ≠ B j
    · exact le_of_not_gt (fun hp => h (S.endpoint B he u
        (fun _ _ _ _ he => congrArg b he) hn hp.le))
    · have hc (i : Edge) (hi : i ∈ S.edges) (j : Edge) (hj : j ∈ S.edges) :
          b (X i) = b (X j) := by_contra fun h => hn ⟨i,hi,j,hj,h⟩
      obtain ⟨e,he₀⟩ := S.ne
      have hz : H S.μ (b ∘ X) ≤ 0 := by
        have hs : (S.μ.map (b ∘ X)).supp ⊆ {b (X e)} := by
          intro x hx
          simp only [FinDist.map,mem_image] at hx
          obtain ⟨i,hi,rfl⟩ := hx
          exact mem_singleton.mpr (hc _ hi _ he₀)
        simpa only [H,card_singleton,Nat.cast_one,Real.logb_one] using
          entropy_le_log2_card_of_subset _ hs
      unfold information
      linarith [mul_nonpos_of_nonneg_of_nonpos he hz,uncertainty_nn S.μ (b ∘ X) R,
        uncertainty_nn S.μ (b ∘ X) (pair Y (K u))]

def GoodRow (S : Cloud) (ε δ C : ℝ) (u : Key) :=
  ∃ (P : Moduli) (G : Edge → Bool),
    (∀ i ∈ S.edges, ∀ j ∈ S.edges, X i = X j → G i = G j) ∧
    true ∈ (S.μ.map G).supp ∧ ∀ p, ∀ hp : p ∈ P.places,
    ∃ (v k : Key) (B : Edge → ℕ),
      (S.slice G true).Eligible δ C u v k ⟨P,p,hp⟩ B ∧
      H S.μ G ≤ (S.μ.map G).w true * (S.slice G true).net ε u v k B

theorem progress_of_row (he : 0 ≤ ε) (hd : 0 < δ) (h : S.GoodRow ε δ C u) :
    S.Progress ε δ C u := by
  obtain ⟨P,G,hg,hb,ht⟩ := h
  apply progress_of_no_stuck
  intro w _ g hs
  let z := g [] P
  obtain ⟨v,k,B,hv,hn⟩ := ht z.val z.property
  have hbad := row_fails hs he hd (S.slice_sub G hb) rfl hv
  have hsmall := lost_guard hs he G hg hb
  have hgt := mul_lt_mul_of_pos_left
    (show (S.slice G true).net ε u v k B <
       S.score ε u w - (S.slice G true).score ε u w by linarith)
    (S.map_pos G hb)
  linarith

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceStableQuestions

/- Erdos52/StableSampling.lean -/
section SourceStableSampling
/-! A sufficient purely local requirement. The two bit inequalities
refer to actual finite laws on rational incidences. -/

namespace Erdos52
open Sample.Protocol Congruence

def StableSampling : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (S : Cloud) (u : Key), S.Stable ε u →
    (∃ i ∈ S.edges, ∃ j ∈ S.edges, K u i = K u j ∧ X i ≠ X j) →
    S.GoodRow ε δ C u

theorem local_of_stable (hs : StableSampling) : LocalSampling := by
  intro ε he he'
  obtain ⟨δ,C,hd,hC,h⟩ := hs ε he he'
  refine ⟨δ,C,hd,hC,?_⟩
  intro S u hu
  by_contra hn
  have hst := Cloud.stable_of_no_progress he.le hn
  have hx : ∃ i ∈ S.edges, ∃ j ∈ S.edges, K u i = K u j ∧ X i ≠ X j := by
    by_contra! hh
    exact hn (Cloud.constant_endpoint he.le hu hh)
  exact hn (Cloud.progress_of_row he.le hd (h S u hst hx))

theorem integer_sum_product_of_stable_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : StableSampling) : IntegerSumProduct :=
  integer_sum_product_of_local_and_geometry gp hl (local_of_stable hs)

end Erdos52
end SourceStableSampling

/- Erdos52/BooleanMetrics.lean -/
section SourceBooleanMetrics
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Finite mixtures of cuts. Xor of two independently chosen bits makes
their disagreement probabilities compose by a bilinear formula. -/

abbrev Dist (A : Type) := A → A → ℝ

def cut (f : A → Bool) : Dist A := fun i j => if f i = f j then 0 else 1

def blend (s : ℝ) (d e : Dist A) : Dist A :=
  fun i j => s*d i j + (1-s)*e i j

inductive Mixture : Dist A → Prop
  | pure (f : A → Bool) : Mixture (cut f)
  | mix {s : ℝ} {d e : Dist A} : 0 ≤ s → s ≤ 1 → Mixture d → Mixture e →
      Mixture (blend s d e)

def compose (d e : Dist A) : Dist A :=
  fun i j => d i j + e i j - 2*d i j*e i j

lemma pure_compose (f g : A → Bool) :
    compose (cut f) (cut g) = cut (fun i => xor (f i) (g i)) := by
  funext i j
  have h (a b c d : Bool) :
      (if a=b then (0:ℝ) else 1) + (if c=d then 0 else 1) -
        2*(if a=b then 0 else 1)*(if c=d then 0 else 1) =
        (if xor a c = xor b d then 0 else 1) := by
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num
  exact h (f i) (f j) (g i) (g j)

lemma Mixture.with_pure {d : Dist A} (hd : Mixture d) (g : A → Bool) :
    Mixture (compose d (cut g)) := by
  induction hd with
  | pure f => rw [pure_compose];exact .pure _
  | @mix s d e hs hs' _ _ ih ih' =>
    rw [show compose (blend s d e) (cut g) =
        blend s (compose d (cut g)) (compose e (cut g)) by
      funext i j
      unfold compose blend
      ring]
    exact .mix hs hs' ih ih'

lemma Mixture.add {d e : Dist A} (hd : Mixture d) (he : Mixture e) :
    Mixture (compose d e) := by
  induction he with
  | pure g => exact hd.with_pure g
  | @mix s e f hs hs' _ _ ih ih' =>
    rw [show compose d (blend s e f) =
        blend s (compose d e) (compose d f) by
      funext i j
      unfold compose blend
      ring]
    exact .mix hs hs' ih ih'

def squash (x : ℝ) := (1-Real.exp (-x))/2
def soften (d : Dist A) : Dist A := fun i j => squash (d i j)

lemma squash_zero : squash 0 = 0 := by simp [squash]
lemma squash_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ squash x := by
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  unfold squash
  linarith

lemma squash_half (x : ℝ) : squash x ≤ 1/2 := by
  unfold squash
  linarith [Real.exp_pos (-x)]

lemma squash_upper (x : ℝ) : squash x ≤ x/2 := by
  unfold squash
  linarith [Real.add_one_le_exp (-x)]

lemma squash_far {x : ℝ} (hx : 1 ≤ x) : 1/4 ≤ squash x := by
  have he : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  unfold squash
  rw [Real.exp_neg]
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) he
  rw [one_div] at hi
  linarith

lemma soften_add {d e : Dist A} (hd : Mixture (soften d)) (he : Mixture (soften e)) :
    Mixture (soften (fun i j => d i j + e i j)) := by
  rw [show soften (fun i j => d i j + e i j) = compose (soften d) (soften e) by
    funext i j
    unfold soften squash compose
    rw [neg_add,Real.exp_add]
    ring]
  exact hd.add he

lemma mix_zero : Mixture (fun _ _ : A => (0:ℝ)) := by
  have he : (fun _ _ : A => (0:ℝ)) = cut (fun _ => true) := by funext i j;simp [cut]
  rw [he]
  exact .pure _

lemma single {w : ℝ} (hw : 0 ≤ w) (f : A → Bool) :
    Mixture (soften (fun i j => w*cut f i j)) := by
  have he : soften (fun i j => w*cut f i j) =
      blend (squash w) (cut f) (fun _ _ => 0) := by
    funext i j
    by_cases h : f i = f j <;> simp [soften,blend,cut,h,squash_zero]
  rw [he]
  exact .mix (squash_nn hw) (by linarith [squash_half w]) (.pure _) mix_zero

lemma soften_sum (S : Finset B) (d : B → Dist A)
    (h : ∀ b ∈ S, Mixture (soften (d b))) :
    Mixture (soften (fun i j => ∑ b ∈ S, d b i j)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show soften (fun i j => ∑ b ∈ (∅ : Finset B), d b i j) = fun _ _ => 0 by
      funext i j;simp [soften,squash_zero]]
    exact mix_zero
  | @insert b S hb ih =>
    simp only [sum_insert hb]
    exact soften_add (h b (mem_insert_self _ _)) (ih (fun x hx => h x (mem_insert_of_mem hx)))

end
end Erdos52.Sample.Protocol.Bits
end SourceBooleanMetrics

/- Erdos52/WeightedCuts.lean -/
section SourceWeightedCuts
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Realize a weighted integral distance on any finite set of points.
There are no bounded-dimension or bounded-exponent requirements. -/

def Realized (d : Dist A) :=
  ∀ S : Finset A, S.Nonempty → ∃ e : Dist A, Mixture (soften e) ∧
    ∀ i ∈ S, ∀ j ∈ S, e i j = d i j

def thresholdBit (f : A → ℤ) (z : ℤ) (i : A) : Bool := decide (f i ≤ z)

lemma count_thresholds {f : A → ℤ} {a b : ℤ} {i j : A}
    (hi : a ≤ f i) (hj : f j ≤ b) (h : f i ≤ f j) :
    (∑ z ∈ Ico a b, cut (thresholdBit f z) i j) = |(f i:ℝ)-f j| := by
  have he (z : ℤ) : cut (thresholdBit f z) i j =
      if z ∈ Ico (f i) (f j) then (1:ℝ) else 0 := by
    by_cases h1 : f i ≤ z
    · by_cases h2 : f j ≤ z
      · simp [cut,thresholdBit,h1,h2,not_lt.mpr h2]
      · simp [cut,thresholdBit,h1,h2,lt_of_not_ge h2]
    · have h2 := not_le.mpr ((lt_of_not_ge h1).trans_le h)
      simp [cut,thresholdBit,h1,h2]
  simp only [he]
  have hsub : (Ico a b).filter (fun z => z ∈ Ico (f i) (f j)) = Ico (f i) (f j) := by
    ext z
    simp only [mem_filter,mem_Ico]
    omega
  rw [← sum_filter,hsub,sum_const,nsmul_eq_mul,mul_one,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (Int.cast_le.mpr h))]
  exact_mod_cast Int.card_Ico_of_le _ _ h

theorem integer_distance (f : A → ℤ) {w : ℝ} (hw : 0 ≤ w) :
    Realized (fun i j => w * |(f i:ℝ)-f j|) := by
  intro S hs
  obtain ⟨i,_,hi⟩ := S.exists_min_image f hs
  obtain ⟨j,_,hj⟩ := S.exists_max_image f hs
  let I := Ico (f i) (f j)
  refine ⟨_,soften_sum I (fun z x y => w*cut (thresholdBit f z) x y)
    (fun _ _ => single hw _),?_⟩
  intro x hx y hy
  rw [← mul_sum]
  dsimp only
  rcases le_total (f x) (f y) with h|h
  · rw [count_thresholds (hi x hx) (hj y hy) h]
  · rw [abs_sub_comm,← count_thresholds (hi y hy) (hj x hx) h]
    apply congrArg (w * ·)
    apply sum_congr rfl
    intro z _
    simp only [cut,eq_comm]

lemma sum_distance (I : Finset B) (d : B → Dist A)
    (h : ∀ b ∈ I, Realized (d b)) :
    Realized (fun i j => ∑ b ∈ I, d b i j) := by
  intro S hs
  choose! e he h' using fun b hb => h b hb S hs
  exact ⟨_,soften_sum I e he,fun i hi j hj =>
    sum_congr rfl fun b hb => h' b hb i hi j hj⟩

theorem weighted_distance (I : Finset B) (f : B → A → ℤ) (w : B → ℝ)
    (hw : ∀ b ∈ I, 0 ≤ w b) :
    Realized (fun i j => ∑ b ∈ I, w b * |(f b i:ℝ)-f b j|) :=
  sum_distance I (fun b i j => w b * |(f b i:ℝ)-f b j|) (fun b hb => integer_distance _ (hw b hb))

end
end Erdos52.Sample.Protocol.Bits
end SourceWeightedCuts

/- Erdos52/BitPrediction.lean -/
section SourceBitPrediction
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Prediction of a bit by another bit. The affine entropy majorant
can be averaged over cuts before choosing the scale x. -/

lemma affine_bound {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 < x) :
    binEntropy p ≤ 2*x - Real.logb 2 x * p := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,binEntropy_zero,mul_zero,sub_zero]
    positivity
  apply (binEntropy_le_mul_log2_e_div h hp').trans
  rw [one_div,Real.logb_inv,logb_two_eq,logb_two_eq]
  have hh := Real.log_le_sub_one_of_pos (div_pos hx h)
  rw [Real.log_div hx.ne' h.ne'] at hh
  have hh' := mul_le_mul_of_nonneg_left hh h.le
  rw [mul_sub p (x/p),mul_div_cancel₀ _ h.ne'] at hh'
  apply le_of_mul_le_mul_right _ log2_pos
  field_simp
  nlinarith [mul_lt_mul_of_pos_right log_two_gt_half hx]

lemma predict (μ : FinDist D) (b a : D → Bool) (z : D → B)
    (h : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → a i = a j) :
    uncertainty μ b z ≤ H μ (fun i => xor (b i) (a i)) := by
  apply le_trans _ (uncertainty_le μ (fun i => xor (b i) (a i)) z)
  apply le_of_eq
  unfold uncertainty
  congr 1
  apply same_H
  intro i hi j hj
  simp only [pair,Prod.mk.injEq]
  have hc (x y u : Bool) : xor x u = xor y u ↔ x = y := by decide +revert
  constructor
  · rintro ⟨he,hz⟩
    exact ⟨by rw [he,h i hi j hj hz],hz⟩
  · rintro ⟨he,hz⟩
    rw [h i hi j hj hz] at he
    exact ⟨(hc _ _ _).mp he,hz⟩

lemma cut_error (μ : FinDist D) (f : A → Bool) (b a : D → A) :
    (μ.map (fun i => xor (f (b i)) (f (a i)))).w true =
      μ.expect (fun i => cut f (b i) (a i)) := by
  simp only [FinDist.expect,FinDist.map,sum_filter]
  apply sum_congr rfl
  intro i _
  have he (x y : Bool) : (if xor x y = true then μ.w i else 0) =
      μ.w i * (if x = y then 0 else 1) := by cases x <;> cases y <;> simp
  exact he _ _

lemma prediction_cost (μ : FinDist D) (f : A → Bool) (b a : D → A) (z : D → B)
    (h : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → a i = a j)
    {x : ℝ} (hx : 0 < x) :
    uncertainty μ (f ∘ b) z ≤ 2*x - Real.logb 2 x * μ.expect (fun i => cut f (b i) (a i)) := by
  apply (predict μ (f ∘ b) (f ∘ a) z (fun i hi j hj he => congrArg f (h i hi j hj he))).trans
  rw [H,Rare.bit,← cut_error]
  exact affine_bound (FinDist.w_nonneg _ _) (FinDist.w_le_one _ _) hx

lemma cut_mean (μ : FinDist D) (b : D → Bool) :
    μ.expect (fun i => μ.expect (fun j => cut b i j)) ≤ H μ b := by
  let ν := μ.map b
  have hf : 0 ≤ ν.w false := ν.w_nonneg _
  have ht : 0 ≤ ν.w true := ν.w_nonneg _
  have hp := ν.sum_w_of_superset (subset_univ _)
  simp only [Fintype.sum_bool] at hp
  have he : μ.expect (fun i => μ.expect (fun j => cut b i j)) =
      ν.expect (fun x => ν.expect (fun y => if x = y then 0 else 1)) := by
    unfold ν cut
    simp only [FinDist.expect_map]
  rw [he,H,Rare.bit]
  have hsum (g : Bool → ℝ) : ν.expect g = ν.w true * g true + ν.w false * g false := by
    unfold FinDist.expect
    rw [← Fintype.sum_bool (fun x => ν.w x*g x)]
    exact sum_subset (subset_univ _) (fun x _ h => by rw [ν.w_zero_of_not_mem _ h,zero_mul])
  simp only [hsum,ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,mul_zero,
    mul_one,zero_add,add_zero]
  change _ ≤ binEntropy (ν.w true)
  rcases le_total (ν.w true) (1/2) with h|h
  · nlinarith [two_mul_le_binEntropy ht h]
  · rw [← binEntropy_symm (ν.w true)]
    have hh : 1 - ν.w true = ν.w false := by linarith
    rw [hh]
    nlinarith [two_mul_le_binEntropy hf (by linarith)]

end
end Erdos52.Sample.Protocol.Bits
end SourceBitPrediction

/- Erdos52/BitSpread.lean -/
section SourceBitSpread
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Extend the bit inequality to a bound on weighted distance between
conditionally independent copies. Only a finite mixture is used. -/

def spread (μ : FinDist D) (u : D → B) (b : D → A) (d : Dist A) :=
  (μ.map u).expect fun t =>
    let ν := given μ u t
    ν.expect fun i => ν.expect fun j => d (b i) (b j)

def error (μ : FinDist D) (b a : D → A) (d : Dist A) :=
  μ.expect fun i => d (b i) (a i)

variable {G : Type} {μ : FinDist D} {u : D → B} {z : D → G} {b a : D → A} {x ε : ℝ}

def Rigid (μ : FinDist D) (u : D → B) (b : D → A) (z : D → G) (ε : ℝ) :=
  ∀ f : A → Bool, ε*uncertainty μ (f ∘ b) u ≤ uncertainty μ (f ∘ b) z

lemma spread_bit (μ : FinDist D) (u : D → B) (b : D → A) (f : A → Bool) :
    spread μ u b (cut f) ≤ uncertainty μ (f ∘ b) u := by
  rw [uncertainty,← mean]
  exact FinDist.expect_mono _ fun t _ => cut_mean (given μ u t) (f ∘ b)

lemma affine_expect (ν : FinDist D) (s : ℝ) (f g : D → ℝ) :
    ν.expect (fun i => s*f i + (1-s)*g i) = s*ν.expect f + (1-s)*ν.expect g := by
  rw [FinDist.expect_add,FinDist.expect_const_mul,FinDist.expect_const_mul]

lemma spread_blend (μ : FinDist D) (u : D → B) (b : D → A)
    (s : ℝ) (d e : Dist A) :
    spread μ u b (blend s d e) = s*spread μ u b d + (1-s)*spread μ u b e := by
  unfold spread blend
  simp only [FinDist.expect_add,FinDist.expect_const_mul]

lemma weighted_prediction (h : Rigid μ u b z ε) (he : 0 ≤ ε)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → a i = a j)
    (hx : 0 < x) {d : Dist A} (hd : Mixture d) :
    ε * spread μ u b d ≤ 2*x - Real.logb 2 x * error μ b a d := by
  induction hd with
  | pure f =>
    exact (mul_le_mul_of_nonneg_left (spread_bit μ u b f) he).trans
      ((h f).trans (prediction_cost μ f b a z hp hx))
  | @mix s d e hs hs' _ _ ih ih' =>
    rw [spread_blend,show error μ b a (blend s d e) =
      s*error μ b a d + (1-s)*error μ b a e from affine_expect μ s
        (fun i => d (b i) (a i)) (fun i => e (b i) (a i))]
    linarith [mul_le_mul_of_nonneg_left ih hs,
      mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hs')]

lemma in_supp {t : B} {i : D} (hi : i ∈ (given μ u t).supp) : i ∈ μ.supp := by
  unfold given at hi
  split at hi
  · exact (mem_filter.mp hi).1
  · exact hi

theorem prediction (h : Rigid μ u b z ε) (he : 0 ≤ ε)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → a i = a j)
    (hx : 0 < x) {d : Dist A} (hd : Realized d) :
    ε * spread μ u b (soften d) ≤ 2*x - Real.logb 2 x * error μ b a (soften d) := by
  let S := μ.supp.image b ∪ μ.supp.image a
  have h1 (i : D) (hi : i ∈ μ.supp) : b i ∈ S := mem_union_left _ (mem_image_of_mem b hi)
  have h2 (i : D) (hi : i ∈ μ.supp) : a i ∈ S := mem_union_right _ (mem_image_of_mem a hi)
  obtain ⟨e,hd',heq⟩ := hd S ((μ.supp_nonempty.image b).mono subset_union_left)
  have hs : spread μ u b (soften d) = spread μ u b (soften e) := by
    apply sum_congr rfl
    intro t _
    apply congrArg (_ * ·)
    apply sum_congr rfl
    intro i hi
    apply congrArg (_ * ·)
    apply sum_congr rfl
    intro j hj
    dsimp only [soften]
    rw [heq _ (h1 i (in_supp hi)) _ (h1 j (in_supp hj))]
  have ha : error μ b a (soften d) = error μ b a (soften e) := by
    apply sum_congr rfl
    intro i hi
    dsimp only [soften]
    rw [heq _ (h1 i hi) _ (h2 i hi)]
  rw [hs,ha]
  exact weighted_prediction h he hp hx hd'

end
end Erdos52.Sample.Protocol.Bits
end SourceBitSpread

/- Erdos52/BitCenter.lean -/
section SourceBitCenter
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! A deterministic center per response class. The predictor may be
measurable with respect to the combined data of the key and Y. -/

variable {G : Type} {μ : FinDist D} {u : D → B} {z : D → G}
    {b a : D → A} {x ε : ℝ} {d : Dist A}

lemma exchange (ν : FinDist D) (f : D → D → ℝ) :
    ν.expect (fun i => ν.expect fun j => f i j) =
      ν.expect (fun j => ν.expect fun i => f i j) := by
  simp only [FinDist.expect,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma center_one (ν : FinDist D) (b : D → A) (d : Dist A) :
    ∃ c : A, ν.expect (fun i => d (b i) c) ≤
      ν.expect (fun i => ν.expect fun j => d (b i) (b j)) := by
  obtain ⟨j,_,hj⟩ := ν.supp.exists_min_image
    (fun j => ν.expect (fun i => d (b i) (b j))) ν.supp_nonempty
  refine ⟨b j,?_⟩
  rw [exchange ν (fun i j => d (b i) (b j)),← ν.expect_const (ν.expect (fun i => d (b i) (b j)))]
  exact ν.expect_mono hj

lemma center (b : D → A) (d : Dist A) (hp : ∀ t ∈ (μ.map u).supp, 0 < (μ.map u).w t) :
    ∃ c : B → A, error μ b (c ∘ u) d ≤ spread μ u b d := by
  choose c hc using fun t => center_one (given μ u t) b d
  refine ⟨c,?_⟩
  rw [error,← expect_given μ u (fun i => d (b i) ((c ∘ u) i)) hp]
  apply FinDist.expect_mono
  intro t ht
  apply le_trans _ (hc t)
  apply FinDist.expect_mono
  intro i hi
  rw [Function.comp_apply,(given_mem μ u (hp t ht)).mp hi |>.2]

def far (μ : FinDist D) (b a : D → A) (d : Dist A) :=
  μ.prob fun i => 1 ≤ d (b i) (a i)

lemma far_bound (hn : ∀ i j, 0 ≤ d i j) :
    far μ b a d ≤ 4 * error μ b a (soften d) := by
  unfold far error FinDist.expect FinDist.prob
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro i _
  have hi := μ.w_nonneg i
  split
  · next hh =>
    unfold soften
    linarith [mul_le_mul_of_nonneg_left (squash_far hh) hi]
  · exact mul_nonneg (by norm_num) (mul_nonneg hi (squash_nn (hn _ _)))

lemma error_bound :
    error μ b a (soften d) ≤ (1/2)*μ.expect (fun i => min 1 (d (b i) (a i))) := by
  rw [← FinDist.expect_const_mul]
  apply FinDist.expect_mono
  intro i _
  dsimp only [soften]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
  apply le_min <;> linarith [squash_half (d (b i) (a i)),squash_upper (d (b i) (a i))]

theorem concentration (h : Rigid μ u b z ε) (he : 0 ≤ ε)
    (hu : ∀ t ∈ (μ.map u).supp, 0 < (μ.map u).w t)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → a i = a j)
    (hx : 0 < x) (hx' : x ≤ 1) (hd : Realized d) (hn : ∀ i j, 0 ≤ d i j) :
    ∃ c : B → A, ε * far μ b (c ∘ u) d ≤ 8*x -
      2 * Real.logb 2 x * μ.expect (fun i => min 1 (d (b i) (a i))) := by
  obtain ⟨c,hc⟩ := center b (soften d) hu
  refine ⟨c,?_⟩
  have hl : Real.logb 2 x ≤ 0 := by
    simpa only [Real.logb_one] using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx hx'
  have hf : far μ b (c ∘ u) d ≤ 4 * spread μ u b (soften d) :=
    far_bound hn |>.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  linarith [mul_le_mul_of_nonneg_left hf he,prediction h he hp hx hd,
    mul_le_mul_of_nonpos_left (error_bound (μ := μ) (b := b) (a := a) (d := d)) hl]

end
end Erdos52.Sample.Protocol.Bits
end SourceBitCenter

/- Erdos52/RareSignals.lean -/
section SourceRareSignals
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Information paid by a rare overlap. Keeping both possible signals
allows an elementary four-cell argument, without conditional divisions. -/

open Erdos52.Rare

lemma self_info {x : ℝ} (h : 0 ≤ x) :
    negMulLog2 x = -x*Real.logb 2 x := by
  rcases h.eq_or_lt with h|h
  · rw [← h,negMulLog2_zero];ring
  · exact negMulLog2_of_pos h

lemma leftover {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    negMulLog2 y ≤ negMulLog2 (y+z) + z * Real.logb 2 (y+z) + 2*z := by
  rw [self_info (add_nonneg hy hz)]
  linarith [one_cell hy hz]

lemma cell_info {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (h : x+y+z+w = 1) :
    -z*Real.logb 2 (y+z) - 4*(x+z) ≤
      binEntropy (x+z) + binEntropy (y+z) -
        (negMulLog2 x + negMulLog2 y + negMulLog2 z + negMulLog2 w) := by
  have hs : Real.logb 2 (w+x) ≤ 0 := by
    rcases (add_nonneg hw hx).eq_or_lt with h'|h'
    · simp [← h']
    · simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        h' (show w+x ≤ 1 by linarith)
  rw [show binEntropy (y+z) = negMulLog2 (y+z) + negMulLog2 (w+x) by
    rw [binEntropy,show 1-(y+z)=w+x by linarith]]
  linarith [merge hx hz (by linarith),leftover hy hz,leftover hw hx,
    mul_nonpos_of_nonneg_of_nonpos hx hs]

lemma law_info (μ : FinDist (Bool × Bool)) :
    -μ.w (true,true)*Real.logb 2 ((μ.map Prod.snd).w true) -
      4*(μ.map Prod.fst).w true ≤
      entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd) - entropy μ := by
  have h := μ.sum_w_of_superset (subset_univ _)
  simp [Fintype.sum_prod_type] at h
  have h1 : (μ.map Prod.fst).w true = μ.w (true,false)+μ.w (true,true) := by
    rw [bit_true];simp [Fintype.sum_prod_type,add_comm]
  have h2 : (μ.map Prod.snd).w true = μ.w (false,true)+μ.w (true,true) := by
    rw [bit_true];simp [Fintype.sum_prod_type,add_comm]
  rw [bit,bit,h1,h2,entropy_eq_sum_of_superset μ (subset_univ _)]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  have ht := cell_info (μ.w_nonneg (true,false)) (μ.w_nonneg (false,true))
    (μ.w_nonneg (true,true)) (μ.w_nonneg (false,false)) (by linarith)
  linarith

def freq (μ : FinDist D) (b : D → Bool) := (μ.map b).w true
def overlap (μ : FinDist D) (b v : D → Bool) := (μ.map (pair b v)).w (true,true)

lemma overlap_eq (μ : FinDist D) (b v : D → Bool) :
    overlap μ b v = μ.prob (fun i => b i = true ∧ v i = true) := by
  change μ.prob (fun i => pair b v i = (true,true)) = _
  simp only [pair,Prod.mk.injEq]

lemma overlap_info (μ : FinDist D) (b v : D → Bool) :
    -overlap μ b v * Real.logb 2 (freq μ v) - 4*freq μ b ≤ information μ b v := by
  have h := law_info (μ.map (pair b v))
  rw [FinDist.map_comp_w,FinDist.map_comp_w,entropy_map_comp,entropy_map_comp] at h
  change -overlap μ b v * Real.logb 2 (freq μ v) - 4*freq μ b ≤
    H μ b + H μ v - H μ (pair b v) at h
  unfold information uncertainty
  linarith

lemma overlap_scale {L : ℝ} (μ : FinDist D) (b v : D → Bool)
    (hv : freq μ v ≤ (2:ℝ)^(-L)) : overlap μ b v * L - 4*freq μ b ≤ information μ b v := by
  apply le_trans _ (overlap_info μ b v)
  have h0 : 0 ≤ overlap μ b v := FinDist.w_nonneg _ _
  rcases (show 0 ≤ freq μ v from FinDist.w_nonneg _ _).eq_or_lt with h|h
  · have hz : overlap μ b v ≤ freq μ v := by
      rw [overlap_eq]
      exact prob_mono μ (fun _ _ h => h.2)
    rw [show overlap μ b v = 0 by linarith]
    simp
  · have h1 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) h hv
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    linarith [mul_le_mul_of_nonneg_left h1 h0]

end
end Erdos52.Sample.Protocol.Bits
end SourceRareSignals

/- Erdos52/TwoSignals.lean -/
section SourceTwoSignals
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! A rare endpoint event cannot be covered by two sufficiently rare
signals, one measurable on the label and the other on Y and the key. -/

lemma information_le {μ : FinDist D} {f : D → Bool} {u : D → A} {v : D → B}
    (h : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, u i = u j → v i = v j) :
    information μ f v ≤ information μ f u :=
  sub_le_sub_left (uncertainty_mono μ f u v h) _

lemma cover_overlap {μ : FinDist D} {b v w : D → Bool}
    (h : ∀ i ∈ μ.supp, b i = true → v i = true ∨ w i = true) :
    freq μ b ≤ overlap μ b v + overlap μ b w := by
  rw [overlap_eq,overlap_eq]
  apply le_trans _ (prob_or μ _ _)
  exact prob_mono μ fun i hi hb => (h i hi hb).imp (fun hv => ⟨hb,hv⟩) (fun hw => ⟨hb,hw⟩)

lemma at_power {μ : FinDist D} {b v : D → Bool} {α : ℝ}
    (hq : 0 < freq μ b) (h : freq μ v ≤ (freq μ b)^α) :
    overlap μ b v * (α * (-Real.logb 2 (freq μ b))) - 4*freq μ b ≤ information μ b v := by
  apply overlap_scale
  rw [show -(α * -Real.logb 2 (freq μ b)) = Real.logb 2 (freq μ b)*α by ring,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb (by norm_num) (by norm_num) hq]
  exact h

lemma noncover {μ : FinDist D} {b v w : D → Bool} {ε : ℝ} {r : D → A} {z : D → B}
    (he : 0 < ε) (he' : ε ≤ 1)
    (hs : ε * H μ b + 2*information μ b r ≤ uncertainty μ b z)
    (hq : 0 < freq μ b) (ht : 40 ≤ ε*(-Real.logb 2 (freq μ b)))
    (hv : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, r i = r j → v i = v j)
    (hw : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → w i = w j)
    (hv' : freq μ v ≤ (freq μ b)^(1-ε/2)) (hw' : freq μ w ≤ (freq μ b)^(1-ε/2))
    (hcov : ∀ i ∈ μ.supp, b i = true → v i = true ∨ w i = true) : False := by
  let q := freq μ b
  let L := -Real.logb 2 q
  have hq' : q ≤ 1 := FinDist.w_le_one _ _
  have hL : 0 ≤ L := by
    unfold L
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hq hq'
    simpa only [Real.logb_one,neg_nonneg] using h
  have hH : H μ b ≤ q*L+2*q := by
    rw [H,Rare.bit]
    change binEntropy q ≤ _
    rw [binEntropy,negMulLog2_of_pos hq]
    unfold L
    linarith [Rare.large_cell hq.le hq']
  have hI : information μ b v + information μ b w ≤ (1-ε)*H μ b := by
    have hz : information μ b z = H μ b - uncertainty μ b z := rfl
    linarith [information_le (f := b) hv,information_le (f := b) hw,info_nn μ b r]
  have ht' : 40 ≤ ε*L := ht
  have hmain : q * ((1-ε/2)*L) - 8*q ≤ (1-ε)*(q*L+2*q) := by
    have h1 := at_power hq hv'
    have h2 := at_power hq hw'
    have h3 := mul_le_mul_of_nonneg_right (cover_overlap hcov)
      (mul_nonneg (show 0 ≤ 1-ε/2 by linarith) hL)
    have hh := hI.trans (mul_le_mul_of_nonneg_left hH (by linarith))
    unfold L q at hh h3 ⊢
    linarith
  have hq0 : 0 < q := hq
  linarith [mul_le_mul_of_nonneg_right ht' hq0.le,mul_pos he hq0]

end
end Erdos52.Sample.Protocol.Bits
end SourceTwoSignals

/- Erdos52/SignalScale.lean -/
section SourceSignalScale
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Choose one smallness threshold for all coordinates. The loss in
the exponent of q absorbs the log factor in binary prediction. -/

def power (ε : ℝ) := 1 - ε/4

lemma power_pos {ε : ℝ} (he : ε ≤ 1) : 0 < power ε := by unfold power;linarith

lemma log_power {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    -Real.logb 2 q * q^s ≤ 2/s := by
  have h := Real.log_le_rpow_div (inv_nonneg.mpr hq.le) hs
  rw [Real.log_inv,Real.inv_rpow hq.le] at h
  have hh := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hq.le s)
  rw [div_mul_eq_mul_div,inv_mul_cancel₀ (by positivity : q^s ≠ 0)] at hh
  rw [logb_two_eq,neg_div',div_mul_eq_mul_div,div_le_iff₀ log2_pos]
  apply hh.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [log_two_gt_half]) hs.le

lemma choose_rare {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ q : ℝ, 0 < q → q ≤ κ →
      40 ≤ ε*(-Real.logb 2 q) ∧
      (8+ε-2*Real.logb 2 (q^(power ε))) * q^(power ε) ≤ ε*q^(1-ε/2) := by
  let s := ε/8
  have hs : 0 < s := by unfold s; positivity
  let K := 9+4/s
  have hK : 0 < K := by unfold K; positivity
  let κ := min (1/2) (min ((2:ℝ)^(-(40/ε))) ((ε/K)^s⁻¹))
  refine ⟨κ,by unfold κ;positivity,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  intro q hq h
  obtain ⟨hq',hq₁,hq₂⟩ := le_min_iff.mp h |>.imp_right le_min_iff.mp
  have hq0 : q ≤ 1 := by linarith
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hq hq₁
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hl
  constructor
  · rw [← div_le_iff₀' he]
    linarith
  have hu := Real.rpow_le_rpow hq.le hq₂ hs.le
  rw [Real.rpow_inv_rpow (by positivity) hs.ne'] at hu
  have hu' := Real.rpow_le_one hq.le hq0 hs.le
  have hlog : Real.logb 2 q ≤ 0 := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hq hq0
  have hprice : (8+ε-2*Real.logb 2 (q^(power ε))) * q^s ≤ K := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos hq]
    have hp : power ε ≤ 1 := by unfold power;linarith
    have h1 := mul_le_mul_of_nonpos_right hp hlog
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hq.le s)
    unfold K
    rw [show (4:ℝ)/s = 2*(2/s) by ring]
    linarith [log_power hq hs,mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg hq.le s)]
  conv_lhs =>
    rhs
    rw [show power ε = s+s+(1-ε/2) by unfold power s;ring,
      Real.rpow_add hq,Real.rpow_add hq]
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hprice (by positivity)).trans
    ((le_div_iff₀' hK).mp hu)) (by positivity)

end
end Erdos52.Sample.Protocol.Bits
end SourceSignalScale

/- Erdos52/ExceptionalDistance.lean -/
section SourceExceptionalDistance
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! An exceptional noise event is detectable from either the label or
the second endpoint. For sufficiently small mass its entropy cannot be
consistent with the two stability inequalities. -/

variable {G : Type} {μ : FinDist D} {u : D → B} {z : D → G} {r : D → ℚ}
    {b a : D → A} {ε : ℝ} {d : Dist A}

def flag (d : Dist A) (a c : D → A) (t : ℝ) (i : D) :=
  decide (t ≤ d (a i) (c i))

lemma freq_flag (μ : FinDist D) (d : Dist A) (a c : D → A) (t : ℝ) :
    freq μ (flag d a c t) = μ.prob (fun i => t ≤ d (a i) (c i)) := by
  change μ.prob (fun i => flag d a c t i = true) = _
  simp only [flag,decide_eq_true_eq]

lemma mark_cost (μ : FinDist D) (a b : D → A) (hn : ∀ i j, 0 ≤ d i j) :
    μ.prob (fun i => 1 ≤ d (b i) (a i)) ≤ μ.expect (fun i => min 1 (d (b i) (a i))) := by
  rw [prob_sum]
  apply sum_le_sum
  intro i _
  dsimp only
  split
  · next hh => rw [min_eq_left hh,mul_one]
  · exact mul_nonneg (μ.w_nonneg i) (le_min zero_le_one (hn _ _))

lemma no_exception (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
    ∀ (μ : FinDist D) (u : D → B) (z : D → G) (r : D → ℚ)
      (b a : D → A) (d : Dist A) (p : D → Bool),
      Rigid μ u b z ε →
      (∀ t ∈ (μ.map u).supp, 0 < (μ.map u).w t) →
      (∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → u i = u j ∧ a i = a j) →
      (∀ i ∈ μ.supp, ∀ j ∈ μ.supp, r i = r j → u i = u j ∧ b i = b j) →
      Realized d → (∀ i j, 0 ≤ d i j) → (∀ i j k, d i j ≤ d i k + d j k) →
      (∀ i j k, d i j ≤ d k i + d k j) →
      (∀ i ∈ μ.supp, p i = true → 4 ≤ d (b i) (a i)) →
      ε*H μ p + 2*information μ p r ≤ uncertainty μ p z →
      0 < freq μ p → freq μ p ≤ κ →
      (freq μ p)^(power ε) < μ.expect (fun i => min 1 (d (b i) (a i))) := by
  obtain ⟨κ,hκ,hκ',hscale⟩ := choose_rare he he'
  refine ⟨κ,hκ,hκ',?_⟩
  intro μ u z r b a d p h hu hz hr hd hn ht ht' hp hs hq hq'
  obtain ⟨hL,hsmall⟩ := hscale _ hq hq'
  let x := (freq μ p)^power ε
  have hx : 0 < x := Real.rpow_pos_of_pos hq _
  have hx' : x ≤ 1 := Real.rpow_le_one hq.le (hq'.trans hκ'.le) (power_pos he').le
  have hlog : Real.logb 2 x ≤ 0 := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx hx'
  by_contra! hm
  obtain ⟨c,hc⟩ := concentration h he.le hu
    (fun i hi j hj h => (hz i hi j hj h).2) hx hx' hd hn
  let v := flag d b (c ∘ u) 1
  let w := flag d a (c ∘ u) 2
  have hv : freq μ v = far μ b (c ∘ u) d := freq_flag _ _ _ _ _
  have hw : freq μ w ≤ freq μ v + x := by
    unfold w v
    rw [freq_flag,freq_flag]
    apply le_trans _ (add_le_add le_rfl ((mark_cost μ a b hn).trans hm))
    apply le_trans _ (prob_or μ _ _)
    apply prob_mono
    intro i _ hi
    dsimp only [Function.comp_apply] at hi ⊢
    by_cases h' : 1 ≤ d (b i) (c (u i))
    · exact Or.inl h'
    · right
      have hsym : d (a i) (c (u i)) ≤ d (b i) (a i) + d (b i) (c (u i)) := by
        exact ht' (a i) (c (u i)) (b i)
      linarith
  have hv' : freq μ v + x ≤ (freq μ p)^(1-ε/2) := by
    apply le_of_mul_le_mul_left _ he
    rw [hv]
    change (8 + ε - 2 * Real.logb 2 x)*x ≤ _ at hsmall
    linarith [mul_le_mul_of_nonpos_left hm hlog]
  apply noncover he he' hs hq hL (v := v) (w := w) _ _
    ((le_add_of_nonneg_right hx.le).trans hv') (hw.trans hv')
  · intro i hi hpi
    simp only [v,w,flag,Function.comp_apply,decide_eq_true_eq]
    have := ht (b i) (a i) (c (u i))
    have := hp i hi hpi
    by_cases hv : 1 ≤ d (b i) (c (u i))
    · exact Or.inl hv
    · right;linarith
  · intro i hi j hj he
    obtain ⟨hu',hb⟩ := hr i hi j hj he
    simp only [v,flag,Function.comp_apply,hb,hu']
  · intro i hi j hj he
    obtain ⟨hu',ha⟩ := hz i hi j hj he
    simp only [w,flag,Function.comp_apply,ha,hu']

end
end Erdos52.Sample.Protocol.Bits
end SourceExceptionalDistance

/- Erdos52/TailBudget.lean -/
section SourceTailBudget
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! A finite weak-moment estimate by removing a point of least size.
The probability ties at an atom are harmless. No integration or
dyadic discretization is needed. -/

variable {τ x z m a : ℝ} {μ : FinDist A} {f : A → ℝ}

lemma remove_atom (ht : 0 < τ) (ht' : τ ≤ 1) (hx : 0 < x) (hz : 0 ≤ z) (hz' : z ≤ x)
    (_ha : 0 ≤ a) (hm : 0 ≤ m) (hf : a*x^(1-τ) ≤ m) :
    τ * (z*a) ≤ m*(x^τ - (x-z)^τ) := by
  have hr : ((x-z)/x)^τ ≤ 1 + τ*(-z/x) := by
    have hh : -1 ≤ -z/x := (le_div_iff₀ hx).mpr (by linarith)
    rw [show (x-z)/x = 1 + -z/x by field_simp;ring]
    exact rpow_one_add_le_one_add_mul_self hh ht.le ht'
  rw [Real.div_rpow (by linarith) hx.le] at hr
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hx τ)).mp hr
  have h' : τ * (z/x)*x^τ ≤ x^τ - (x-z)^τ := by
    rw [neg_div] at h
    linarith
  calc
    _ = (a*x^(1-τ))*(τ*(z/x)*x^τ) := by
      rw [Real.rpow_sub hx,Real.rpow_one]
      have hh := Real.rpow_pos_of_pos hx τ
      field_simp
    _ ≤ _ := mul_le_mul hf h' (by positivity) hm

lemma weak_sum (ht : 0 < τ) (ht' : τ ≤ 1) (hm : 0 ≤ m)
    (hpos : ∀ i ∈ μ.supp, 0 < μ.w i)
    (T : Finset A) (hT : T ⊆ μ.supp) (hf : ∀ i ∈ T, 0 ≤ f i)
    (hb : ∀ i ∈ T, f i * (μ.prob fun j => f i ≤ f j)^(1-τ) ≤ m) :
    τ * (∑ i ∈ T, μ.w i * f i) ≤ m*(∑ i ∈ T, μ.w i)^τ := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hn : T.Nonempty
    · obtain ⟨i,hi,hmin⟩ := T.exists_min_image f hn
      have hw := hpos i (hT hi)
      have ht0 := sum_pos (s := T) (f := μ.w) (fun j hj => hpos j (hT hj)) hn
      have hle : μ.w i ≤ ∑ j ∈ T, μ.w j :=
        single_le_sum (f := μ.w) (fun j _ => μ.w_nonneg j) hi
      have he : (∑ j ∈ T, μ.w j) ≤ μ.prob (fun j => f i ≤ f j) :=
        sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨hT hj,hmin j hj⟩)
          (fun j _ _ => μ.w_nonneg j)
      have hb' := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht0.le he (sub_nonneg.mpr ht')) (hf i hi)).trans (hb i hi)
      have hstep := remove_atom ht ht' ht0 hw.le hle (hf i hi) hm hb'
      have hs : T.erase i ⊆ T := erase_subset _ _
      have hh := ih (T.erase i) (erase_ssubset hi) (hs.trans hT) (fun j hj => hf j (hs hj))
        (fun j hj => hb j (hs hj))
      rw [sum_erase_eq_sub hi,sum_erase_eq_sub hi] at hh
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,sum_empty,Real.zero_rpow ht.ne']
      simp

lemma absorb_tail (ht : 0 < τ) (ht' : τ ≤ 1) {κ d : ℝ} (hd : 0 ≤ d)
    (hk : 8*κ^τ ≤ τ) (hpos : ∀ i ∈ μ.supp, 0 < μ.w i) (hf : ∀ i ∈ μ.supp, 0 ≤ f i)
    (he : μ.prob (fun i => d < f i) ≤ κ)
    (hb : ∀ a : ℝ, d < a → 0 < μ.prob (fun i => a ≤ f i) →
      μ.prob (fun i => a ≤ f i) ≤ κ →
      a * (μ.prob fun i => a ≤ f i)^(1-τ) ≤ 4*μ.expect f) :
    μ.expect f ≤ 2*d := by
  let T := μ.supp.filter (fun i => d < f i)
  have hm : 0 ≤ μ.expect f := sum_nonneg fun i hi => mul_nonneg (μ.w_nonneg i) (hf i hi)
  have ht0 : 0 ≤ ∑ i ∈ T, μ.w i := sum_nonneg fun i _ => μ.w_nonneg i
  have hw := weak_sum ht ht' (by positivity : 0 ≤ 4*μ.expect f) hpos T
    (filter_subset _ _) (fun i hi => hf i (mem_filter.mp hi).1) (by
      intro i hi
      obtain ⟨hi,hdi⟩ := mem_filter.mp hi
      apply hb (f i) hdi
      · apply lt_of_lt_of_le (hpos i hi)
        exact single_le_sum (f := μ.w) (fun j _ => μ.w_nonneg j) (mem_filter.mpr ⟨hi,le_rfl⟩)
      · exact (prob_mono μ fun j _ hij => hdi.trans_le hij).trans he)
  have hκ := Real.rpow_le_rpow ht0 he ht.le
  have hh := hw.trans (mul_le_mul_of_nonneg_left hκ (by positivity))
  have hx : μ.expect f ≤ d + ∑ i ∈ T, μ.w i*f i := by
    unfold T
    rw [sum_filter]
    conv_rhs => lhs;rw [← μ.expect_const d]
    unfold FinDist.expect
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : d < f i
    · rw [ite_eq_left hi]
      exact le_add_of_nonneg_left (mul_nonneg (μ.w_nonneg i) hd)
    · rw [ite_eq_right hi,add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hi) (μ.w_nonneg i)
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_left hx ht.le,mul_le_mul_of_nonneg_left hk hm]

end
end Erdos52.Sample.Protocol.Bits
end SourceTailBudget

/- Erdos52/StableTails.lean -/
section SourceStableTails
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! If no bit pays for itself then every coordinate has a uniform
first-moment bound at its high-mass interval scale. This includes
degenerate intervals of width zero. -/

open Bits

def deviation (p : ℕ) (c : ℤ) (x : ℚ) := |(valVec x p:ℝ) - (c:ℝ)|

def Tight (κ : ℝ) (S : Cloud) :=
  ∀ (p : ℕ) (c : ℤ) (d : ℝ), 0 ≤ d →
    S.μ.prob (fun e => d < deviation p c (X e)) ≤ κ →
      S.μ.expect (deviation p c ∘ X) ≤ 2*d

lemma scalar_triangle (w : ℝ) (hw : 0 ≤ w) (i j k : ℤ) :
    w*|(i:ℝ)-j| ≤ w*|(i:ℝ)-k| + w*|(j:ℝ)-k| := by
  rw [← mul_add,abs_sub_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hw

theorem stable_tails {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ (S : Cloud) (u : Key), S.Stable ε u → Tight κ S := by
  obtain ⟨κ,hκ,hκ',hne⟩ := no_exception (D := Edge) (A := ℤ) (G := ℚ × ℕ) (B := ℕ) he he'
  let τ := ε/4
  have ht : 0 < τ := by unfold τ;positivity
  have ht' : τ ≤ 1 := by unfold τ;linarith
  let κ' := min κ ((τ/8)^τ⁻¹)
  have hk : 8*κ'^τ ≤ τ := by
    have hh := Real.rpow_le_rpow (by unfold κ';positivity : 0 ≤ κ')
      (show κ' ≤ (τ/8)^τ⁻¹ from min_le_right _ _) ht.le
    rw [Real.rpow_inv_rpow (by positivity) ht.ne'] at hh
    linarith
  refine ⟨κ',by unfold κ';positivity,lt_of_le_of_lt (min_le_left _ _) hκ',?_⟩
  intro S u hs p c d hd htail
  apply absorb_tail ht ht' hd hk (fun _ h => S.positive h)
    (fun e _ => abs_nonneg _) htail
  intro a ha hq hq'
  have ha' : 0 < a := hd.trans_lt ha
  let b := fun e => valVec (R e) p
  let v := fun e => valVec (Y e) p - c
  let w := 4/a
  have hw : 0 < w := by unfold w;positivity
  let D : Bits.Dist ℤ := fun i j => w*|(i:ℝ)-j|
  let test : ℚ → Bool := fun x => decide (a ≤ deviation p c x)
  have hf : freq S.μ (test ∘ X) =
      S.μ.prob (fun e => a ≤ (deviation p c ∘ X) e) := by
    change S.μ.prob (fun e => test (X e) = true) = _
    simp only [test,decide_eq_true_eq,Function.comp_apply]
  have ht₁ : Rigid S.μ (K u) b (pair Y (K u)) ε :=
    fun f => hs.label (fun i => f (valVec i p))
  have hd' : Realized D := integer_distance id hw.le
  have heq (e : Edge) (hmem : e ∈ S.μ.supp) :
      D (b e) (v e) = w*deviation p c (X e) := by
    have hy : valVec (Y e) = valVec (R e) + valVec (X e) :=
      valVec_mul (S.pos _ hmem).1.ne' (S.pos _ hmem).2.ne'
    dsimp only [D,b,v,deviation]
    rw [hy,Finsupp.add_apply,Int.cast_sub,Int.cast_add,abs_sub_comm]
    congr 2
    ring
  have hh := hne S.μ (K u) (pair Y (K u)) R b v D (test ∘ X) ht₁
    (fun _ h => S.map_pos _ h)
    (fun _ _ _ _ he => ⟨(Prod.mk.inj he).2,congrArg (fun x => valVec x p - c) (Prod.mk.inj he).1⟩)
    (fun _ _ _ _ he => ⟨congrArg u he,congrArg (fun x => valVec x p) he⟩)
    hd' (fun _ _ => mul_nonneg hw.le (abs_nonneg _)) (scalar_triangle w hw.le)
    (fun i j k => by
      dsimp only [D]
      rw [abs_sub_comm (k:ℝ) i,abs_sub_comm (k:ℝ) j]
      exact scalar_triangle w hw.le i j k)
    (fun e he h => by
      rw [heq e he]
      have ha'' : a ≤ deviation p c (X e) := of_decide_eq_true h
      exact (show 4 = w*a from (div_mul_cancel₀ _ ha'.ne').symm).le.trans
        (mul_le_mul_of_nonneg_left ha'' hw.le))
    (hs.endpoint test) (hf.symm ▸ hq) (by rw [hf]; exact hq'.trans (min_le_left _ _))
  rw [hf] at hh
  have hbound : S.μ.expect (fun e => min 1 (D (b e) (v e))) ≤
      w*S.μ.expect (deviation p c ∘ X) := by
    rw [← FinDist.expect_const_mul]
    exact S.μ.expect_mono fun e h => (min_le_right _ _).trans_eq (heq e h)
  have hl := mul_le_mul_of_nonneg_left (hh.le.trans hbound) ha'.le
  rw [← mul_assoc,show a*w = 4 by unfold w;field_simp] at hl
  exact hl

end Protocol
end
end Erdos52.Sample
end SourceStableTails

/- Erdos52/CoordinateRadius.lean -/
section SourceCoordinateRadius
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! A minimal integer radius has two roles. Tightness bounds the mean
deviation, and any cell of smaller span has mass at most 1 − κ. -/

namespace Cloud
variable {S : Cloud} {κ : ℝ} {p d : ℕ} {c : ℤ}

def fits (S : Cloud) (κ : ℝ) (p d : ℕ) :=
  ∃ c : ℤ, S.μ.prob (fun e => (d:ℝ) < deviation p c (X e)) ≤ κ

def diffuse (S : Cloud) (κ : ℝ) (p d : ℕ) :=
  ∀ c : ℤ, S.μ.prob (fun e => deviation p c (X e) < d) ≤ 1-κ

lemma fits_some (S : Cloud) (hk : 0 ≤ κ) (p : ℕ) : ∃ d, S.fits κ p d := by
  obtain ⟨e,_,he⟩ := S.edges.exists_max_image (fun i => deviation p 0 (X i)) S.ne
  obtain ⟨m,hm⟩ := exists_nat_ge (deviation p 0 (X e))
  refine ⟨m,0,?_⟩
  rw [prob_sum]
  apply le_trans _ hk
  exact sum_nonpos fun i hi => by rw [ite_eq_right (not_lt.mpr ((he i hi).trans hm))]

lemma deviation_lt_iff (hd : 0 < d) (p : ℕ) (c : ℤ) (x : ℚ) :
    deviation p c x < d ↔ deviation p c x ≤ ((d-1:ℕ):ℝ) := by
  have h : deviation p c x = (|valVec x p - c| : ℤ) := by
    simp only [deviation,Int.cast_abs,Int.cast_sub]
  rw [h]
  have hn : (|valVec x p - c| : ℤ) < (d:ℤ) ↔
      (|valVec x p - c| : ℤ) ≤ ((d-1:ℕ):ℤ) := by omega
  exact_mod_cast hn

lemma radius_data (hk : 0 < κ) (h : Tight κ S) (p : ℕ) :
    ∃ (d : ℕ) (c : ℤ), S.μ.expect (deviation p c ∘ X) ≤ 2*d ∧
      (0 < d → S.diffuse κ p d) := by
  let hh := S.fits_some hk.le p
  let d := Nat.find hh
  obtain ⟨c,hc⟩ := Nat.find_spec hh
  refine ⟨d,c,h p c d (by positivity) hc,?_⟩
  intro hd z
  have hf : ¬ S.fits κ p (d-1) := Nat.find_min hh (show d-1 < d by omega)
  have hb : κ < S.μ.prob (fun e => ((d-1:ℕ):ℝ) < deviation p z (X e)) :=
    lt_of_not_ge fun h' => hf ⟨z,h'⟩
  have hp := S.μ.prob_add_prob_not (fun e => ((d-1:ℕ):ℝ) < deviation p z (X e))
  have he : (fun e => deviation p z (X e) < (d:ℝ)) =
      (fun e => ¬ ((d-1:ℕ):ℝ) < deviation p z (X e)) := by
    funext e
    exact propext ((deviation_lt_iff hd p z _).trans not_lt.symm)
  rw [he]
  linarith

lemma fixed_zero (h : S.μ.expect (deviation p c ∘ X) ≤ 0) {e : Edge}
    (he : e ∈ S.edges) : valVec (X e) p = c := by
  have hm : S.μ.w e * deviation p c (X e) ≤ S.μ.expect (deviation p c ∘ X) :=
    single_le_sum (f := fun i => S.μ.w i * deviation p c (X i))
      (fun i _ => mul_nonneg (S.μ.w_nonneg i) (abs_nonneg _)) he
  have hd : deviation p c (X e) ≤ 0 := nonpos_of_mul_nonpos_right (hm.trans h) (S.positive he)
  have hh := sub_eq_zero.mp (abs_nonpos_iff.mp hd)
  exact_mod_cast hh

def support (S : Cloud) := S.edges.biUnion fun e => (valVec (X e)).support

lemma support_prime (S : Cloud) (p : ℕ) (hp : p ∈ S.support) : p.Prime := by
  obtain ⟨e,_,h⟩ := mem_biUnion.mp hp
  have hh := Finsupp.mem_support_iff.mp h
  by_contra hn
  exact hh (by simp [valVec_apply,hn])

lemma off_support (S : Cloud) {p : ℕ} (hp : p ∉ S.support)
    {e : Edge} (he : e ∈ S.edges) : valVec (X e) p = 0 := by
  by_contra h
  exact hp (mem_biUnion.mpr ⟨e,he,Finsupp.mem_support_iff.mpr h⟩)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceCoordinateRadius

/- Erdos52/EndpointScale.lean -/
section SourceEndpointScale
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! The support, log-weighted widths and a common center extracted
from tightness. A single first moment pays for all coordinates. -/

namespace Cloud

def distance (P : Moduli) (c : ℕ → ℤ) (x : ℚ) :=
  ∑ p ∈ P.places, deviation p (c p) x * Real.logb 2 p

structure Scale (S : Cloud) (κ : ℝ) (P : Moduli) (c : ℕ → ℤ) : Prop where
  off : ∀ p ∉ P.places, ∀ e ∈ S.edges, valVec (X e) p = c p
  wild : ∀ p ∈ P.places, S.diffuse κ p (P.digits p)
  moment : S.μ.expect (distance P c ∘ X) ≤ 2*P.total

variable {S : Cloud} {κ : ℝ} {P : Moduli} {c : ℕ → ℤ}

lemma distance_nn (P : Moduli) (c : ℕ → ℤ) (x : ℚ) : 0 ≤ distance P c x :=
  sum_nonneg fun p hp => mul_nonneg (abs_nonneg _)
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast (P.prime _ hp).one_lt.le))

lemma moment_sum (S : Cloud) (P : Moduli) (c : ℕ → ℤ)
    (h : ∀ p ∈ P.places, S.μ.expect (deviation p (c p) ∘ X) ≤ 2*P.digits p) :
    S.μ.expect (distance P c ∘ X) ≤ 2*P.total := by
  unfold FinDist.expect Moduli.total
  simp only [Function.comp_apply,distance,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ p by exact_mod_cast (P.prime _ hp).one_lt.le)
  have hh := mul_le_mul_of_nonneg_right (h p hp) hl
  unfold FinDist.expect at hh
  simp only [Moduli.wt,← mul_assoc,← sum_mul]
  exact hh

theorem scale_of_tight (hk : 0 < κ) (h : Tight κ S)
    (hx : ∃ i ∈ S.edges, ∃ j ∈ S.edges, X i ≠ X j) :
    ∃ (P : Moduli) (c : ℕ → ℤ), S.Scale κ P c := by
  choose d c hm hd using radius_data hk h
  let places := S.support.filter fun p => 0 < d p
  let a := fun p => if p ∈ S.support then c p else 0
  have hoff (p : ℕ) (hp : p ∉ places) (e : Edge) (he : e ∈ S.edges) :
      valVec (X e) p = a p := by
    by_cases h' : p ∈ S.support
    · have hz : d p = 0 := Nat.eq_zero_of_not_pos fun hpos => hp (mem_filter.mpr ⟨h',hpos⟩)
      rw [show a p = c p from ite_eq_left h']
      exact fixed_zero ((hm p).trans_eq (by rw [hz,Nat.cast_zero,mul_zero])) he
    · rw [show a p = 0 from ite_eq_right h']
      exact S.off_support h' he
  have hne : places.Nonempty := by
    by_contra he
    obtain ⟨i,hi,j,hj,hij⟩ := hx
    apply hij
    apply eq_of_valVec_eq_pos (S.pos _ hi).2 (S.pos _ hj).2
    ext p
    have hp : p ∉ places := fun h' => he ⟨_,h'⟩
    exact (hoff _ hp i hi).trans (hoff _ hp j hj).symm
  let P : Moduli := ⟨places,fun p hp => S.support_prime p (mem_filter.mp hp).1,
    hne,d,fun _ hp => (mem_filter.mp hp).2⟩
  refine ⟨P,a,hoff,fun p hp => hd p (P.positive p hp),moment_sum S P a ?_⟩
  intro p hp
  rw [show a p = c p from ite_eq_left (mem_filter.mp hp).1]
  exact hm p

lemma guard_bound (h : S.Scale κ P c) {K₁ : ℝ} (hk : 0 < K₁) :
    S.μ.prob (fun e => K₁*P.total < distance P c (X e)) ≤ 2/K₁ := by
  have hp := P.total_pos
  have hm := h.moment
  rw [le_div_iff₀ hk]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  apply le_trans _ hm
  rw [prob_sum,sum_mul]
  apply sum_le_sum
  intro e _
  dsimp only [Function.comp_apply]
  split
  · next hi => exact mul_le_mul_of_nonneg_left hi.le (S.μ.w_nonneg _)
  · rw [zero_mul]; exact mul_nonneg (S.μ.w_nonneg _) (distance_nn P c _)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceEndpointScale

/- Erdos52/GuardScale.lean -/
section SourceGuardScale
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Restrict to a single high-probability branch before reading the
coordinate. The conditional law retains a fixed fraction of the
original anti-concentration at each place. -/

namespace Cloud

structure BoundedNoise (S : Cloud) (κ L : ℝ) (P : Moduli) (c : ℕ → ℤ) : Prop where
  off : ∀ p ∉ P.places, ∀ e ∈ S.edges, valVec (X e) p = c p
  wild : ∀ p ∈ P.places, S.diffuse κ p (P.digits p)
  radius : ∀ e ∈ S.edges, distance P c (X e) ≤ L*P.total

variable {S : Cloud} {P : Moduli} {κ L : ℝ} {c : ℕ → ℤ} {G : Edge → Bool}

def guard (L : ℝ) (P : Moduli) (c : ℕ → ℤ) (e : Edge) :=
  decide (distance P c (X e) ≤ L*P.total)

lemma guard_law (h : S.Scale κ P c) (hl : 0 < L) :
    (S.μ.map (guard L P c)).w false ≤ 2/L := by
  change S.μ.prob (fun e => guard L P c e = false) ≤ _
  simp only [guard,decide_eq_false_iff_not,not_le]
  exact guard_bound h hl

lemma guard_sum (S : Cloud) (G : Edge → Bool) :
    (S.μ.map G).w true + (S.μ.map G).w false = 1 := by
  have := (S.μ.map G).sum_w_of_superset (subset_univ _)
  simpa only [Fintype.sum_bool] using this

lemma guard_entropy (S : Cloud) (G : Edge → Bool) {η : ℝ} (hη : 0 < η)
    (hp : (S.μ.map G).w false ≤ (η/3)^2) : H S.μ G ≤ η := by
  have he := S.guard_sum G
  rw [H,Rare.bit,← binEntropy_symm,show 1-(S.μ.map G).w true =
    (S.μ.map G).w false by linarith]
  have hx := (S.μ.map G).w_nonneg false
  have hm := binEntropy_le_three_sqrt hx ((S.μ.map G).w_le_one false)
  have hq := Real.sqrt_le_sqrt (le_trans (by
    exact mul_le_of_le_one_right hx (sub_le_self _ hx)) hp)
  rw [Real.sqrt_sq (by positivity)] at hq
  linarith

lemma restrict_prob (S : Cloud) (G : Edge → Bool) (hg : true ∈ (S.μ.map G).supp)
    (A : Edge → Prop) :
    (S.μ.map G).w true * (S.slice G true).μ.prob A ≤ S.μ.prob A := by
  rw [law_slice S G hg,given,dite_eq_left (S.map_pos G hg)]
  unfold FinDist.prob
  rw [mul_sum]
  have hsub : ((S.μ.cond (fun i => G i = true) (S.map_pos G hg)).supp.filter A) ⊆
      S.μ.supp.filter A := by
    intro i hi
    simp only [FinDist.cond,mem_filter] at hi ⊢
    exact ⟨hi.1.1,hi.2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := S.μ.w) hsub (fun i _ _ => S.μ.w_nonneg i))
  apply sum_le_sum
  intro i hi
  simp only [FinDist.cond,mem_filter] at hi
  dsimp only [FinDist.cond]
  rw [ite_eq_left hi.1.2]
  exact (mul_div_cancel₀ _ (S.map_pos G hg).ne').le

lemma guard_noise (h : S.Scale κ P c) (hk : κ < 1)
    (hp : (S.μ.map (guard L P c)).w false ≤ κ/2) :
    true ∈ (S.μ.map (guard L P c)).supp ∧ (1/2:ℝ) ≤ (S.μ.map (guard L P c)).w true ∧
      (S.slice (guard L P c) true).BoundedNoise (κ/2) L P c := by
  let G := guard L P c
  have h₁ := S.guard_sum (guard L P c)
  have h₂ : 1/2 ≤ (S.μ.map G).w true := by unfold G;linarith
  have hg : true ∈ (S.μ.map G).supp := by
    by_contra hn
    linarith [(S.μ.map G).w_zero_of_not_mem true hn]
  refine ⟨hg,h₂,fun p h₀ e he => h.off p h₀ e (S.slice_sub G hg he),?_,?_⟩
  · intro p h₀ z
    have hw := h.wild p h₀ z
    apply le_of_mul_le_mul_left _ (show 0 < (S.μ.map G).w true by linarith)
    apply (S.restrict_prob G hg _).trans
    apply hw.trans
    have hh : 1-κ/2 ≤ (S.μ.map G).w true := by unfold G;linarith
    nlinarith [sq_nonneg κ]
  · intro e he
    rw [S.slice_edges _ hg] at he
    simp only [mem_filter] at he
    exact of_decide_eq_true he.2

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceGuardScale

/- Erdos52/BoundedSampling.lean -/
section SourceBoundedSampling
/-! The remaining row problem on a uniformly bounded noise cloud.
The exceptional coordinates, repeated choices and extraction have
already been accounted for in the implication below. -/

open Finset
open scoped BigOperators Classical
namespace Erdos52
open Sample Sample.Protocol Congruence Erdos52.Split

def BoundedSampling : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ κ : ℝ, 0 < κ → κ < 1 →
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ L : ℝ, 1 ≤ L → ∃ C : ℝ, 0 < C ∧
      ∀ (S : Cloud) (u : Key) (P : Moduli) (c : ℕ → ℤ), S.BoundedNoise κ L P c →
      ∃ P' : Moduli, ∀ p, ∀ hp : p ∈ P'.places, ∃ (v k : Key) (B : Edge → ℕ),
        S.Eligible δ C u v k ⟨P',p,hp⟩ B ∧ η ≤ S.net ε u v k B

lemma guard_price {κ η : ℝ} (hk : 0 < κ) (hη : 0 < η) :
    ∃ L : ℝ, 1 ≤ L ∧ 2/L ≤ κ/2 ∧ 2/L ≤ (η/2/3)^2 := by
  let L := max 1 (max (2/(κ/2)) (2/(η/2/3)^2))
  have hl : 1 ≤ L := le_max_left _ _
  have hl' : 0 < L := by linarith
  obtain ⟨h,h'⟩ := max_le_iff.mp (show max (2/(κ/2)) (2/(η/2/3)^2) ≤ L from le_max_right _ _)
  refine ⟨L,hl,(div_le_iff₀ hl').mpr ?_,(div_le_iff₀ hl').mpr ?_⟩
  · rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp h
  · rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp h'

theorem stable_of_bounded (hb : BoundedSampling) : StableSampling := by
  intro ε he he'
  obtain ⟨κ,hκ,hκ',h⟩ := stable_tails he he'
  obtain ⟨δ,η,hδ,hη,hq⟩ := hb ε he he' (κ/2) (by positivity) (by linarith)
  obtain ⟨L,hL,hL₁,hL₂⟩ := guard_price hκ hη
  obtain ⟨C,hC,hrow⟩ := hq L hL
  refine ⟨δ,C,hδ,hC,?_⟩
  intro S u hs hx
  obtain ⟨i,hi,j,hj,_,hx⟩ := hx
  obtain ⟨P,c,hp⟩ := Cloud.scale_of_tight hκ (h S u hs) ⟨i,hi,j,hj,hx⟩
  let G := Cloud.guard L P c
  have hcost : (S.μ.map G).w false ≤ 2/L := Cloud.guard_law hp (by linarith)
  obtain ⟨hg,hg',hgood⟩ := Cloud.guard_noise hp hκ' (hcost.trans hL₁)
  have hH := S.guard_entropy G (by positivity : 0 < η/2) (hcost.trans hL₂)
  obtain ⟨P',hP'⟩ := hrow _ u P c hgood
  refine ⟨P',G,fun _ _ _ _ he => congrArg
    (fun x => decide (Cloud.distance P c x ≤ L*P.total)) he,hg,?_⟩
  intro p hp
  obtain ⟨v,k,B,ht,hnet⟩ := hP' p hp
  refine ⟨v,k,B,ht,hH.trans ?_⟩
  exact (by rw [show η/2 = (1/2)*η by ring]
            exact mul_le_mul hg' hnet hη.le (by linarith))

theorem integer_sum_product_of_bounded_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : BoundedSampling) : IntegerSumProduct :=
  integer_sum_product_of_stable_and_geometry gp hl (stable_of_bounded hs)

end Erdos52
end SourceBoundedSampling

/- Erdos52/ConditionedCost.lean -/
section SourceConditionedCost
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Combining a key with different subkeys on different fibers.
The entropy costs are averaged with the exact probabilities of the
parent key. Both equalities apply to arbitrary finite observables. -/

lemma uncertain_mean {Ω A B D : Type} (μ : FinDist Ω)
    (a : Ω → A) (b : Ω → B) (d : Ω → D) :
    (μ.map d).expect (fun t => uncertainty (given μ d t) a b) =
      uncertainty μ a (pair b d) := by
  simp only [uncertainty,expect_sub,mean]
  have h : H μ (pair (pair a b) d) = H μ (pair a (pair b d)) := by
    apply same_H
    intro _ _ _ _
    simp only [pair,Prod.mk.injEq,and_assoc]
  rw [h]
  ring

def combine {A : Type} [Encodable A] (f : ℚ → A) (g : A → Key) : Key :=
  fun i => Nat.pair (Encodable.encode (f i)) (g (f i) i)

lemma combine_eq {A : Type} [Encodable A] {f : ℚ → A} {g : A → Key} {i j : ℚ} :
    combine f g i = combine f g j ↔ f i = f j ∧ g (f i) i = g (f j) j := by
  rw [combine,combine,Nat.pair_eq_pair,Encodable.encode_injective.eq_iff]

namespace Cloud
variable {A : Type} [Encodable A] (S : Cloud) (f : ℚ → A) (g : A → Key)

def loss (S : Cloud) (ε : ℝ) (f : ℚ → A) :=
  uncertainty S.μ (f ∘ R) Y - ε * H S.μ (f ∘ R)

def fee (S : Cloud) (ε : ℝ) (u v : Key) :=
  uncertainty S.μ (K v) (pair Y (K u)) - ε * S.charge u v

lemma on_cell {x : A} (hx : x ∈ (S.μ.map (f ∘ R)).supp) :
    mirrors (given S.μ (f ∘ R) x) (K (combine f g)) (K (g x)) := by
  intro i hi j hj
  have hi' : f (R i) = x := ((given_mem S.μ _ (S.map_pos _ hx)).mp hi).2
  have hj' : f (R j) = x := ((given_mem S.μ _ (S.map_pos _ hx)).mp hj).2
  change combine f g (R i) = combine f g (R j) ↔ g x (R i) = g x (R j)
  rw [combine_eq,hi',hj',and_iff_right rfl]

lemma mean_loss (ε : ℝ) :
    (S.μ.map (f ∘ R)).expect (fun x => (S.slice (f ∘ R) x).loss ε (g x)) =
    uncertainty S.μ (K (combine f g)) (pair Y (f ∘ R)) -
      ε*uncertainty S.μ (K (combine f g)) (f ∘ R) := by
  have he : uncertainty S.μ (K (combine f g)) (f ∘ R) =
      (S.μ.map (f ∘ R)).expect (fun x => H (given S.μ (f ∘ R) x) (K (combine f g))) :=
    (mean _ _ _).symm
  rw [← uncertain_mean,he,
    ← FinDist.expect_const_mul,← expect_sub]
  apply sum_congr rfl
  intro x hx
  dsimp only [loss]
  rw [S.law_slice _ hx]
  have hm := S.on_cell f g hx
  have h1 := same_H hm
  have h2 : H (given S.μ (f ∘ R) x) (pair (K (combine f g)) Y) =
      H (given S.μ (f ∘ R) x) (pair (K (g x)) Y) := by
    apply same_H
    intro i hi j hj
    simp only [pair,Prod.mk.injEq,hm i hi j hj]
  unfold uncertainty
  rw [h1,h2]
  rfl

lemma merge_loss (ε : ℝ) :
    S.loss ε (combine f g) = S.loss ε f +
      (S.μ.map (f ∘ R)).expect (fun x => (S.slice (f ∘ R) x).loss ε (g x)) := by
  rw [mean_loss]
  have h1 : H S.μ (pair (K (combine f g)) (f ∘ R)) = H S.μ (K (combine f g)) := by
    apply same_H
    intro i _ j _
    simp only [pair,Prod.mk.injEq]
    exact ⟨And.left,fun h => ⟨h,(combine_eq.mp h).1⟩⟩
  have h2 : H S.μ (pair (K (combine f g)) (pair Y (f ∘ R))) =
      H S.μ (pair (K (combine f g)) Y) := by
    apply same_H
    intro i _ j _
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(combine_eq.mp h.1).1⟩⟩
  unfold loss uncertainty
  rw [h1,h2,flip_H S.μ Y (f ∘ R)]
  change H S.μ (pair (K (combine f g)) Y) - H S.μ Y -
    ε * H S.μ (K (combine f g)) = _
  ring

lemma fee_mean (u : Key) (g : ℕ → Key) (ε : ℝ) :
    S.fee ε u (combine u g) =
      (S.μ.map (K u)).expect (fun x => (S.slice (K u) x).loss ε (g x)) := by
  rw [fee,charge_as_uncertainty]
  exact (S.mean_loss u g ε).symm

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceConditionedCost

/- Erdos52/ClusterJoin.lean -/
section SourceClusterJoin
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Finite partition recursion. The relation records the geometric
guarantee required within a label class. -/
namespace Cloud

variable {A : Type} {S V : Cloud} {ε τ : ℝ}
  {rel : ℚ → ℚ → Prop}

def fine (S : Cloud) (rel : ℚ → ℚ → Prop) (v : Key) :=
  ∀ i ∈ S.labels, ∀ j ∈ S.labels, v i = v j → rel i j

def cluster (S : Cloud) (rel : ℚ → ℚ → Prop) (ε τ : ℝ) :=
  ∃ v : Key, S.fine rel v ∧ S.loss ε v ≤ τ

lemma constant_H {f : Edge → A}
    (h : ∀ i ∈ S.edges, ∀ j ∈ S.edges, f i = f j) : H S.μ f = 0 := by
  obtain ⟨i,hi⟩ := S.ne
  have hs : (S.μ.map f).supp ⊆ {f i} := by
    intro y hy
    simp only [FinDist.map,mem_image] at hy
    obtain ⟨j,hj,rfl⟩ := hy
    exact mem_singleton.mpr (h j hj i hi)
  apply le_antisymm _ (entropy_nonneg _)
  simpa only [H,card_singleton,Nat.cast_one,Real.logb_one] using
    entropy_le_log2_card_of_subset _ hs

lemma trivial_cluster (h : ∀ i ∈ S.labels, ∀ j ∈ S.labels, rel i j)
    (ht : 0 ≤ τ) : S.cluster rel ε τ := by
  let f : Key := fun _ => 0
  refine ⟨f,fun i hi j hj _ => h i hi j hj,?_⟩
  have h0 : H S.μ (f ∘ R) = 0 := constant_H (fun _ _ _ _ => rfl)
  rw [loss,h0,mul_zero,sub_zero]
  exact (uncertainty_le _ _ _).trans (h0.le.trans ht)

lemma slice_label (f : ℚ → A) {x : A} (hx : x ∈ (S.μ.map (f ∘ R)).supp)
    {i : ℚ} (hi : i ∈ S.labels) (he : f i = x) : i ∈ (S.slice (f ∘ R) x).labels := by
  unfold labels
  rw [slice_edges _ _ hx]
  obtain ⟨e,he',rfl⟩ := mem_image.mp hi
  exact mem_image_of_mem _ (mem_filter.mpr ⟨he',he⟩)

lemma label_of_slice (f : ℚ → A) {x : A} (hx : x ∈ (S.μ.map (f ∘ R)).supp)
    {i : ℚ} (hi : i ∈ (S.slice (f ∘ R) x).labels) : i ∈ S.labels ∧ f i = x := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  rw [slice_edges _ _ hx] at he
  obtain ⟨he,h⟩ := mem_filter.mp he
  exact ⟨mem_image_of_mem _ he,h⟩

variable [Encodable A]

lemma combined_fine (f : ℚ → A) (g : A → Key)
    (h : ∀ x ∈ (S.μ.map (f ∘ R)).supp, (S.slice (f ∘ R) x).fine rel (g x)) :
    S.fine rel (combine f g) := by
  intro i hi j hj he
  have hx : f i ∈ (S.μ.map (f ∘ R)).supp := by
    obtain ⟨e,hmem,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ hmem
  obtain ⟨he₁,he₂⟩ := combine_eq.mp he
  rw [← he₁] at he₂
  exact h _ hx i (slice_label _ hx hi rfl) j (slice_label _ hx hj he₁.symm) he₂

lemma cluster_step (f : ℚ → A) (r : A → ℝ)
    (h : ∀ x ∈ (S.μ.map (f ∘ R)).supp, (S.slice (f ∘ R) x).cluster rel ε (r x))
    (hcost : S.loss ε f + (S.μ.map (f ∘ R)).expect r ≤ τ) : S.cluster rel ε τ := by
  unfold cluster at h
  choose! g hg h' using h
  refine ⟨combine f g,combined_fine f g hg,?_⟩
  rw [merge_loss]
  exact le_trans (add_le_add le_rfl (FinDist.expect_mono _ h')) hcost

lemma cluster_refine (u : Key)
    (h : ∀ V : Cloud, V.edges ⊆ S.edges → V.cluster rel ε τ) :
    ∃ v : Key, consistent S.labels v u ∧ S.fine rel v ∧ S.fee ε u v ≤ τ := by
  have h' (x : ℕ) (hx : x ∈ (S.μ.map (K u)).supp) :=
    h _ (S.slice_sub (K u) hx)
  unfold cluster at h'
  choose! g hg hcost using h'
  refine ⟨combine u g,fun _ _ _ _ he => (combine_eq.mp he).1,combined_fine u g hg,?_⟩
  rw [fee_mean,← (S.μ.map (K u)).expect_const τ]
  exact FinDist.expect_mono _ hcost

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceClusterJoin

/- Erdos52/ClusterRecursion.lean -/
section SourceClusterRecursion
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Split on a predictable bit if possible. Otherwise peel off a
single small-diameter class. The recursive cost of the complement is
discounted by its probability. -/

namespace Cloud
open Bits

variable {S : Cloud} {ε τ : ℝ} {rel : ℚ → ℚ → Prop}

def Core (S : Cloud) (rel : ℚ → ℚ → Prop) (τ : ℝ) :=
  ∃ f : ℚ → Bool, freq S.μ (f ∘ R) ≤ 1/2 ∧ H S.μ (f ∘ R) ≤ τ/2 ∧
    ∀ i ∈ S.labels, ∀ j ∈ S.labels, f i = false → f j = false → rel i j

lemma cheap_split {f : ℚ → Bool} (h : S.loss ε f < 0) :
    ∃ e ∈ S.edges, ∃ b ∈ S.edges, (f ∘ R) e ≠ (f ∘ R) b := by
  by_contra! hn
  have he := constant_H (S := S) (f := f ∘ R) hn
  rw [loss,he,mul_zero,sub_zero] at h
  exact h.not_ge (uncertainty_nn _ _ _)

lemma less_on_true {f : Edge → Bool} (hf : freq S.μ f ≤ 1/2)
    (ht : true ∈ (S.μ.map f).supp) :
    (S.slice f true).edges.card < S.edges.card := by
  unfold freq at hf
  rw [S.slice_prob f ht] at hf
  have hn : (0:ℝ) < S.edges.card := Nat.cast_pos.mpr (card_pos.mpr S.ne)
  have hx := (div_le_iff₀ hn).mp hf
  exact Nat.cast_lt (α := ℝ) |>.mp (by linarith)

theorem cluster_rec (he : 0 ≤ ε) (ht : 0 ≤ τ)
    (hcore : ∀ V : Cloud, V.edges ⊆ S.edges → (∀ f : ℚ → Bool, 0 ≤ V.loss ε f) →
      V.Core rel τ) : S.cluster rel ε τ := by
  suffices h : ∀ n : ℕ, ∀ V : Cloud, V.edges.card = n → V.edges ⊆ S.edges →
      V.cluster rel ε τ from h _ S rfl (Subset.refl _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hsize hv
    by_cases hh : ∀ f : ℚ → Bool, 0 ≤ V.loss ε f
    · obtain ⟨f,hf,hent,hgood⟩ := hcore V hv hh
      apply cluster_step f (fun x => if x then τ else 0)
      · intro x hx
        cases x with
        | false =>
          apply trivial_cluster _ le_rfl
          intro i hi j hj
          obtain ⟨hi',hfi⟩ := label_of_slice f hx hi
          obtain ⟨hj',hfj⟩ := label_of_slice f hx hj
          exact hgood i hi' j hj' hfi hfj
        | true =>
          exact ih _ ((less_on_true hf hx).trans_eq hsize) _ rfl ((V.slice_sub _ hx).trans hv)
      · let ν := V.μ.map (f ∘ R)
        have havg : ν.expect (fun x => if x then τ else 0) = ν.w true * τ := by
          by_cases hm : true ∈ ν.supp
          · unfold FinDist.expect
            rw [sum_eq_single_of_mem true hm]
            · simp
            · intro b _ hb
              cases b
              · simp
              · exact (hb rfl).elim
          · rw [ν.w_zero_of_not_mem true hm,zero_mul]
            apply sum_eq_zero
            intro b hb
            cases b
            · simp
            · exact (hm hb).elim
        change V.loss ε f + ν.expect _ ≤ τ
        rw [havg]
        have hs : ν.w true ≤ 1/2 := hf
        have hc : V.loss ε f ≤ τ/2 :=
          (sub_le_self _ (mul_nonneg he (entropy_nonneg _))).trans ((uncertainty_le _ _ _).trans hent)
        linarith [mul_le_mul_of_nonneg_right hs ht]
    · obtain ⟨f,hf⟩ := not_forall.mp hh
      have hn := cheap_split (lt_of_not_ge hf)
      apply cluster_step f (fun _ => τ)
      · intro x hx
        exact ih _ ((V.slice_smaller _ hn hx).trans_eq hsize) _ rfl ((V.slice_sub _ hx).trans hv)
      · rw [FinDist.expect_const]
        exact add_le_of_nonpos_left (lt_of_not_ge hf).le

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceClusterRecursion

/- Erdos52/MetricClusters.lean -/
section SourceMetricClusters
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! An observation of a label with small metric error gives a partition
into classes of diameter less than two. Its conditional entropy charge
is at most a prescribed constant plus ε times the answer entropy. -/

open Bits
namespace Cloud

variable {A : Type} {S : Cloud} {ε τ ρ : ℝ}

lemma concentration_price (he : 0 < ε) (ht : 0 < τ) :
    ∃ x ρ β : ℝ, 0 < x ∧ x ≤ 1 ∧ 0 < ρ ∧ β ≤ 1/2 ∧ β ≤ (τ/2/3)^2 ∧
      8*x - 2*Real.logb 2 x * ρ ≤ ε*β := by
  let β := min (1/2) ((τ/2/3)^2)
  have hb : 0 < β := by unfold β;positivity
  let x := min (1/2) (ε*β/16)
  have hx : 0 < x := by unfold x;positivity
  have hx' : x ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hl : Real.logb 2 x ≤ 0 := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx hx'
  let ρ := (ε*β/2)/(1-2*Real.logb 2 x)
  have hd : 0 < 1-2*Real.logb 2 x := by linarith
  have hr : 0 < ρ := div_pos (by positivity) hd
  have hh : ρ*(1-2*Real.logb 2 x) = ε*β/2 := div_mul_cancel₀ _ hd.ne'
  refine ⟨x,ρ,β,hx,hx',hr,min_le_left _ _,min_le_right _ _,?_⟩
  linarith [show x ≤ ε*β/16 from min_le_right _ _]

lemma small_true {f : Edge → Bool} (ht : 0 < τ)
    (hm : freq S.μ f ≤ (τ/2/3)^2) : H S.μ f ≤ τ/2 := by
  unfold freq at hm
  have hh := (S.μ.map f).w_nonneg true
  have h := binEntropy_le_three_sqrt hh ((S.μ.map f).w_le_one true)
  have hq := Real.sqrt_le_sqrt ((mul_le_of_le_one_right hh (sub_le_self _ hh)).trans hm)
  rw [Real.sqrt_sq (by positivity)] at hq
  rw [H,Rare.bit]
  linarith

def closeClass (b : ℚ → A) (d : Bits.Dist A) (i j : ℚ) := d (b i) (b j) < 2

theorem metric_cluster (he : 0 < ε) (ht : 0 < τ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (S : Cloud) (u : Key) (b y : ℚ → A) (d : Bits.Dist A),
      Realized d → (∀ i j, 0 ≤ d i j) → (∀ i j k, d i j ≤ d i k + d j k) →
      (∀ e ∈ S.edges, d (b (R e)) (y (Y e)) ≤ ρ) →
      ∃ v : Key, consistent S.labels v u ∧ S.fine (closeClass b d) v ∧ S.fee ε u v ≤ τ := by
  obtain ⟨x,ρ,β,hx,hx',hρ,hβ,hβ',hpr⟩ := concentration_price he ht
  refine ⟨ρ,hρ,?_⟩
  intro S u b y d hd hn htri hdist
  apply cluster_refine
  intro U hU
  apply cluster_rec he.le ht.le
  intro V hV hv
  let a : Edge → Unit := fun _ => ()
  have hrig : Rigid V.μ a (b ∘ R) Y ε := by
    intro f
    have h := hv (f ∘ b)
    exact (mul_le_mul_of_nonneg_left (uncertainty_le _ _ _) he.le).trans (sub_nonneg.mp h)
  obtain ⟨c,hc⟩ := concentration hrig he.le (fun _ h => V.map_pos a h)
    (a := y ∘ Y) (fun _ _ _ _ he => congrArg y he) hx hx' hd hn
  have hnear : V.μ.expect (fun i => min 1 (d ((b ∘ R) i) ((y ∘ Y) i))) ≤ ρ := by
    apply le_trans _ (V.μ.expect_const ρ).le
    exact V.μ.expect_mono fun i hi => (min_le_right _ _).trans (hdist i (hU (hV hi)))
  have hl : Real.logb 2 x ≤ 0 := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx hx'
  let f : ℚ → Bool := fun i => decide (1 ≤ d (b i) (c ()))
  have hf : freq V.μ (f ∘ R) ≤ β := by
    change freq V.μ (flag d (b ∘ R) (c ∘ a) 1) ≤ β
    rw [freq_flag]
    apply le_of_mul_le_mul_left _ he
    apply hc.trans
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonpos_left hnear (by linarith :
      2*Real.logb 2 x ≤ 0)) _) hpr
  refine ⟨f,hf.trans hβ,small_true ht (hf.trans hβ'),?_⟩
  intro i _ j _ hi hj
  simp only [f,decide_eq_false_iff_not,not_le] at hi hj
  unfold closeClass
  linarith [htri (b i) (b j) (c ())]

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceMetricClusters

/- Erdos52/ScaleMetric.lean -/
section SourceScaleMetric
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! On the active places the metric uses log weights divided by M.
At any other relevant place one unit of disagreement already costs two.
This gives exact support agreement in a class of diameter below two. -/
open Bits
namespace Cloud

abbrev Series := ℕ → ℤ
def powers (x : ℚ) : Series := fun p => valVec x p
def predictPowers (c : Series) (y : ℚ) : Series := powers y - c

def places (S : Cloud) (P : Moduli) :=
  P.places ∪ S.labels.biUnion (fun i => (valVec i).support)

def penalty (P : Moduli) (M : ℝ) (p : ℕ) :=
  if p ∈ P.places then Real.logb 2 p / M else 2

def metric (S : Cloud) (P : Moduli) (M : ℝ) : Bits.Dist Series :=
  fun x y => ∑ p ∈ S.places P, penalty P M p * |(x p : ℝ) - y p|

variable {S : Cloud} {P : Moduli} {M κ L : ℝ} {c : Series}

lemma penalty_nn (P : Moduli) (hM : 0 < M) (p : ℕ) : 0 ≤ penalty P M p := by
  unfold penalty
  split
  · next hp =>
    exact div_nonneg (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast (P.prime _ hp).one_lt.le)) hM.le
  · norm_num

lemma metric_nn (hM : 0 < M) (x y : Series) : 0 ≤ S.metric P M x y :=
  sum_nonneg fun p _ => mul_nonneg (penalty_nn _ hM p) (abs_nonneg _)

lemma metric_tri (hM : 0 < M) (x y z : Series) :
    S.metric P M x y ≤ S.metric P M x z + S.metric P M y z := by
  unfold metric
  rw [← sum_add_distrib]
  exact sum_le_sum fun p _ => scalar_triangle _ (penalty_nn P hM p) _ _ _

lemma realized_metric (S : Cloud) (P : Moduli) (hM : 0 < M) : Realized (S.metric P M) :=
  weighted_distance (A := Series) (B := ℕ) (S.places P) (fun p (x : Series) => x p) (penalty P M) (fun p _ => penalty_nn P hM p)

lemma metric_active (P : Moduli) (M : ℝ) (x y : Series) :
    (∑ p ∈ P.places, penalty P M p * |(x p:ℝ)-y p|) =
      (∑ p ∈ P.places, |(x p:ℝ)-y p| * Real.logb 2 p) / M := by
  rw [sum_div]
  apply sum_congr rfl
  intro p hp
  rw [penalty,ite_eq_left hp]
  ring

lemma metric_approx (h : S.BoundedNoise κ L P c) (M : ℝ) (e : Edge) (he : e ∈ S.edges) :
    S.metric P M (powers (R e)) (predictPowers c (Y e)) = distance P c (X e) / M := by
  have hv (p : ℕ) : (powers (R e) p:ℝ) - predictPowers c (Y e) p =
      (c p:ℝ) - valVec (X e) p := by
    have hy : valVec (Y e) = valVec (R e) + valVec (X e) :=
      valVec_mul (S.pos _ he).1.ne' (S.pos _ he).2.ne'
    simp only [predictPowers,powers,Pi.sub_apply,hy,Finsupp.add_apply,Int.cast_sub,Int.cast_add]
    ring
  unfold metric
  rw [← sum_subset (show P.places ⊆ S.places P from subset_union_left) (by
    intro p _ hp
    rw [hv,h.off p hp e he,sub_self,abs_zero,mul_zero]),metric_active]
  unfold distance
  apply congrArg (· / M)
  apply sum_congr rfl
  intro p _
  rw [hv,abs_sub_comm,deviation]

lemma metric_off (hM : 0 < M) {i j : ℚ} (hi : i ∈ S.labels) (hj : j ∈ S.labels)
    (hm : S.metric P M (powers i) (powers j) < 2)
    (p : ℕ) (hp : p ∉ P.places) : valVec i p = valVec j p := by
  by_contra h
  have hm' : p ∈ S.places P := by
    apply mem_union_right
    by_cases he : valVec i p = 0
    · exact mem_biUnion.mpr ⟨j,hj,Finsupp.mem_support_iff.mpr (fun hz => h (he.trans hz.symm))⟩
    · exact mem_biUnion.mpr ⟨i,hi,Finsupp.mem_support_iff.mpr he⟩
  have hle : penalty P M p * |(powers i p:ℝ)-powers j p| ≤ S.metric P M (powers i) (powers j) :=
    single_le_sum (f := fun p => penalty P M p * |(powers i p:ℝ)-powers j p|)
      (fun p _ => mul_nonneg (penalty_nn _ hM _) (abs_nonneg _)) hm'
  rw [penalty,ite_eq_right hp] at hle
  have hh : 1 ≤ |(powers i p:ℝ)-powers j p| := by
    have hh : (1:ℤ) ≤ |valVec i p - valVec j p| := by
      have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
      exact Int.add_one_le_of_lt hpos
    unfold powers
    exact_mod_cast hh
  linarith

lemma label_positive (S : Cloud) {i : ℚ} (hi : i ∈ S.labels) : 0 < i := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact (S.pos _ he).1

lemma metric_within (hM : 0 < M) {i j : ℚ} (hi : i ∈ S.labels) (hj : j ∈ S.labels)
    (hm : S.metric P M (powers i) (powers j) < 2) :
    Within P (2*M/P.total) j i := by
  have hval := valVec_div (S.label_positive hi).ne' (S.label_positive hj).ne'
  refine ⟨fun p hp => ?_,?_⟩
  · rw [hval,Finsupp.sub_apply,metric_off hM hi hj hm _ hp,sub_self]
  · rw [div_mul_cancel₀ _ P.total_pos.ne']
    have hs := sum_le_sum_of_subset_of_nonneg
      (f := fun p => penalty P M p * |(powers i p:ℝ)-powers j p|)
      (show P.places ⊆ S.places P from subset_union_left)
      (fun p _ _ => mul_nonneg (penalty_nn _ hM _) (abs_nonneg _))
    have hh := hs.trans hm.le
    rw [metric_active] at hh
    simpa only [Moduli.size,hval,Finsupp.sub_apply,Int.cast_sub,powers] using (div_le_iff₀ hM).mp hh

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceScaleMetric

/- Erdos52/WithinClusters.lean -/
section SourceWithinClusters
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Uniform classification by height and support at a bounded-noise
state. Both the diameter and the information charge are independent
of the support size and of the multiplicities of the labels. -/

namespace Cloud
variable {ε τ L : ℝ}

theorem within_clusters (he : 0 < ε) (ht : 0 < τ) (hl : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Cloud) (u : Key) (κ : ℝ) (P : Moduli) (c : ℕ → ℤ), S.BoundedNoise κ L P c →
      ∃ v : Key, consistent S.labels v u ∧
        S.fine (fun i j => Within P C j i) v ∧ S.fee ε u v ≤ τ := by
  obtain ⟨ρ,hρ,h⟩ := metric_cluster (A := Series) he ht
  refine ⟨2*L/ρ,by positivity,?_⟩
  intro S u κ P c hs
  let M := L*P.total/ρ
  have hp := P.total_pos
  have hM : 0 < M := by unfold M;positivity
  have hb (e : Edge) (he : e ∈ S.edges) :
      S.metric P M (powers (R e)) (predictPowers c (Y e)) ≤ ρ := by
    rw [metric_approx hs M e he,div_le_iff₀ hM]
    exact (hs.radius e he).trans_eq (mul_div_cancel₀ _ hρ.ne').symm
  obtain ⟨v,hv,hf,hcost⟩ := h S u powers (predictPowers c) (S.metric P M)
    (S.realized_metric P hM) (metric_nn hM) (metric_tri hM) hb
  refine ⟨v,hv,?_,hcost⟩
  intro i hi j hj he
  rw [show 2*L/ρ = 2*M/P.total by unfold M;field_simp]
  exact metric_within hM hi hj (hf i hi j hj he)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceWithinClusters

/- Erdos52/IntegerGrid.lean -/
section SourceIntegerGrid
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Grid
open Erdos52.Split
noncomputable section


/-! An integer grid of period w*h. Mark only the initial subinterval
of width w. Equal marks and distance at most w force equal cells.
The mark works on negative integers as well. -/

variable {w h s t i j : ℤ}

def index (w h s i : ℤ) := (i - w*s) / (w*h)
def rem (w h s i : ℤ) := (i - w*s) % (w*h)
def mark (w h s i : ℤ) := decide (rem w h s i < w)

lemma data (hw : 0 < w) (hh : 2 ≤ h) (s i : ℤ) :
    0 ≤ rem w h s i ∧ rem w h s i < w*h ∧
    w*h*index w h s i + rem w h s i = i - w*s := by
  have hp : 0 < w*h := mul_pos hw (by omega)
  exact ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp,Int.mul_ediv_add_emod _ _⟩

lemma span (hw : 0 < w) (hh : 2 ≤ h) (he : index w h s i = index w h s j) :
    |i-j| < w*h := by
  obtain ⟨hi,hi',hi''⟩ := data hw hh s i
  obtain ⟨hj,hj',hj''⟩ := data hw hh s j
  rw [he] at hi''
  rw [abs_lt]
  omega

lemma separated (hw : 0 < w) (hh : 2 ≤ h)
    (he : mark w h s i = mark w h s j) (hij : index w h s i < index w h s j) :
    w < j-i := by
  obtain ⟨hi,hi',hi''⟩ := data hw hh s i
  obtain ⟨hj,hj',hj''⟩ := data hw hh s j
  have hp : 0 < w*h := mul_pos hw (by omega)
  have hstep := mul_le_mul_of_nonneg_left (show index w h s i + 1 ≤ index w h s j by omega) hp.le
  rw [mul_add,mul_one] at hstep
  have h2 := mul_le_mul_of_nonneg_left hh hw.le
  by_cases hsmall : rem w h s j < w
  · have h' : rem w h s i < w := of_decide_eq_true (he.trans (decide_eq_true hsmall))
    omega
  · omega

lemma same (hw : 0 < w) (hh : 2 ≤ h) (he : mark w h s i = mark w h s j)
    (hd : |i-j| ≤ w) : index w h s i = index w h s j := by
  rw [abs_le] at hd
  rcases lt_trichotomy (index w h s i) (index w h s j) with h|h|h
  · have := separated hw hh he h
    omega
  · exact h
  · have := separated hw hh he.symm h
    omega

lemma disjoint (hw : 0 < w) (hh : 2 ≤ h) (hs : 0 ≤ s) (ht : t < h) (hst : s < t)
    (hi : mark w h s i = true) (hj : mark w h t i = true) : False := by
  have hs' : rem w h s i < w := of_decide_eq_true hi
  have ht' : rem w h t i < w := of_decide_eq_true hj
  obtain ⟨h1,_,h2⟩ := data hw hh s i
  obtain ⟨h3,_,h4⟩ := data hw hh t i
  have hp : 0 < w*h := mul_pos hw (by omega)
  have hlow := mul_le_mul_of_nonneg_left (show s+1 ≤ t by omega) hw.le
  have hhigh := mul_le_mul_of_nonneg_left (show t+1 ≤ s+h by omega) hw.le
  rw [mul_add,mul_one] at hlow
  rw [mul_add,mul_add,mul_one] at hhigh
  rcases le_or_gt (index w h s i) (index w h t i) with hle|hgt
  · have := mul_le_mul_of_nonneg_left hle hp.le
    omega
  · have hstep := mul_le_mul_of_nonneg_left
      (show index w h t i + 1 ≤ index w h s i by omega) hp.le
    rw [mul_add,mul_one] at hstep
    omega

end
end Erdos52.Sample.Protocol.Grid
end SourceIntegerGrid

/- Erdos52/GridOffsets.lean -/
section SourceGridOffsets
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Grid
open Erdos52.Split
noncomputable section


/-! The marked intervals for one input have disjoint offsets. Averaging
in a finite law finds a grid with a cheap mark bit. -/

variable {w : ℤ} {h : ℕ} {τ : ℝ}

lemma mark_count (hw : 0 < w) (hh : 2 ≤ h) (i : ℤ) :
    ((range h).filter (fun s : ℕ => mark w h s i = true)).card ≤ 1 := by
  apply card_le_one.mpr
  intro s hs t ht
  obtain ⟨hs,h₁⟩ := mem_filter.mp hs
  obtain ⟨ht,h₂⟩ := mem_filter.mp ht
  have hs' := mem_range.mp hs
  have ht' := mem_range.mp ht
  rcases lt_trichotomy s t with hst|he|hst
  · exact (disjoint hw (by omega) (by omega) (by omega) (by omega) h₁ h₂).elim
  · exact he
  · exact (disjoint hw (by omega) (by omega) (by omega) (by omega) h₂ h₁).elim

lemma price (ht : 0 < τ) :
    ∃ h : ℕ, 2 ≤ h ∧ 1 ≤ (h:ℝ)*(τ/2/3)^2 := by
  obtain ⟨n,hn⟩ := exists_nat_ge (1/(τ/2/3)^2)
  refine ⟨n+2,by omega,?_⟩
  exact (div_le_iff₀ (by positivity)).mp (hn.trans (Nat.cast_le.mpr (by omega)))

lemma offset (S : Cloud) (f : Edge → ℤ) (hw : 0 < w) (hh : 2 ≤ h)
    (ht : 0 < τ) (hprice : 1 ≤ (h:ℝ)*(τ/2/3)^2) :
    ∃ s : ℤ, H S.μ (fun i => mark w h s (f i)) ≤ τ/2 := by
  let cost := fun s : ℕ => Bits.freq S.μ (fun i => mark w h s (f i))
  have hm : (∑ s ∈ range h, cost s) ≤ 1 := by
    have hcost (s : ℕ) : cost s = ∑ i ∈ S.μ.supp,
        if mark w h s (f i) = true then S.μ.w i else 0 := by
      change S.μ.prob (fun i => mark w h s (f i) = true) = _
      rw [prob_sum]
      apply sum_congr rfl
      intro i _
      by_cases hq : mark w h s (f i) = true <;> simp [hq]
    simp_rw [hcost]
    rw [sum_comm,← S.μ.sum_w]
    apply sum_le_sum
    intro i _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (S.μ.w_nonneg _) (by exact_mod_cast mark_count hw hh (f i))
  have ha : (∑ s ∈ range h, cost s) ≤ ∑ _s ∈ range h, (τ/2/3)^2 := by
    rw [sum_const,nsmul_eq_mul,card_range]
    exact hm.trans hprice
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) ha
  exact ⟨s,Cloud.small_true ht hs⟩

lemma smaller {i j : ℤ} {d : ℕ} (hd : |i-j| < (d:ℤ)) :
    |(i:ℝ) - (j:ℝ)| < (d:ℝ) := by exact_mod_cast hd

lemma diff_bound {a b c d : ℤ} (h : a + b = c + d) : |a-c| = |b-d| := by
  rw [show a-c = d-b by omega,abs_sub_comm]

def precision (h d : ℕ) := (d/(h*h))/4+1

lemma precision_close (h d : ℕ) :
    4*((precision h d:ℤ)-1) ≤ (d/(h*h):ℕ) := by
  unfold precision
  omega

lemma precision_cost (hh : 2 ≤ h) (d : ℕ) : d ≤ (4*h*h) * precision h d := by
  have hh' : 0 < h*h := Nat.mul_pos (by omega) (by omega)
  have h1 := Nat.lt_div_mul_add (a := d) hh'
  have h2 := Nat.mul_le_mul_right (h*h) (show d/(h*h)+1 ≤ 4*precision h d by
    unfold precision;omega)
  nlinarith

end
end Erdos52.Sample.Protocol.Grid
end SourceGridOffsets

/- Erdos52/GridPair.lean -/
section SourceGridPair
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Grid
open Erdos52.Split Erdos52.Congruence
noncomputable section


/-! Two staggered integer grids. One correction bit on either side
suffices. At small widths we use exact responses and constant bits. -/

def vr (p : ℕ) (i : ℚ) := valVec i p

structure Pair (S : Cloud) (p d h : ℕ) (τ : ℝ) where
  tag : ℤ → Bool
  response : ℤ → ℤ
  cell : ℤ → ℤ
  check : ℤ → Bool
  low : H S.μ (fun e => tag (vr p (R e))) ≤ τ/2
  low' : H S.μ (fun e => check (vr p (X e))) ≤ τ/2
  same_response : ∀ i j, tag i = tag j →
    |i-j| ≤ 4*((precision h d:ℤ)-1) → response i = response j
  narrow : ∀ b b', cell b = cell b' → |b-b'| < (d:ℤ)
  correct : ∀ i j b b', i+b = j+b' → response i = response j →
    check b = check b' → cell b = cell b'

theorem grids (S : Cloud) (p : ℕ) {d h : ℕ} {τ : ℝ}
    (hd : 0 < d) (hh : 2 ≤ h) (ht : 0 < τ) (hprice : 1 ≤ (h:ℝ)*(τ/2/3)^2) :
    Nonempty (Pair S p d h τ) := by
  let w : ℤ := (d/(h*h) : ℕ)
  have hw : 0 ≤ w := by unfold w;positivity
  have hh' : (2:ℤ) ≤ h := by exact_mod_cast hh
  rcases hw.eq_or_lt with h0|hw
  · have hbit : H S.μ (fun _ => false) ≤ τ/2 :=
      (Cloud.constant_H (S := S) (f := fun _ => false) (fun _ _ _ _ => rfl)).le.trans
        (by positivity)
    refine ⟨⟨fun _ => false,id,id,fun _ => false,hbit,hbit,?_,?_,?_⟩⟩
    · intro i j _ he
      have hd' : |i-j| ≤ w := he.trans (precision_close h d)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (hd'.trans h0.ge))
    · intro i j he
      change i = j at he
      rw [he,sub_self,abs_zero]
      exact_mod_cast hd
    · intro i j b b' he h _ 
      exact add_left_cancel ((congrArg (· + b) (show i=j from h)).symm.trans he)
  · have hw' : 0 < w*h := mul_pos hw (by omega)
    obtain ⟨s,hs⟩ := offset S (fun e => vr p (R e)) hw hh ht hprice
    obtain ⟨t,ht'⟩ := offset S (fun e => vr p (X e)) hw' hh ht hprice
    refine ⟨⟨mark w h s,index w h s,index (w*h) h t,mark (w*h) h t,hs,ht',?_,?_,?_⟩⟩
    · intro i j he hd'
      exact same hw hh' he (hd'.trans (precision_close h d))
    · intro i j he
      apply (span hw' hh' he).trans_le
      unfold w
      rw [mul_assoc]
      exact_mod_cast Nat.div_mul_le_self d (h*h)
    · intro i j b b' he h₁ h₂
      apply same hw' hh' h₂
      rw [← diff_bound he]
      exact (span hw hh' h₁).le

def scaled (P : Moduli) (h : ℕ) : Moduli where
  places := P.places
  prime := P.prime
  some_place := P.some_place
  digits p := precision h (P.digits p)
  positive := fun _ _ => Nat.succ_pos _

lemma scaled_price (P : Moduli) {h : ℕ} (hh : 2 ≤ h) :
    P.total ≤ (4*(h:ℝ)*h)*(scaled P h).total := by
  unfold Moduli.total
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hc := Nat.cast_le (α := ℝ) |>.mpr (precision_cost hh (P.digits p))
  push_cast at hc
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ p by exact_mod_cast (P.prime _ hp).one_lt.le)
  unfold Moduli.wt
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc hl

lemma scaled_within {P : Moduli} {h : ℕ} (hh : 2 ≤ h) {C : ℝ} (hc : 0 ≤ C)
    {i j : ℚ} (hw : Within P C j i) : Within (scaled P h) (C*(4*h*h)) j i := by
  refine ⟨hw.1,hw.2.trans ?_⟩
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (scaled_price P hh) hc

end
end Erdos52.Sample.Protocol.Grid
end SourceGridPair

/- Erdos52/GridCost.lean -/
section SourceGridCost
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Grid
open Erdos52.Split
noncomputable section


/-! Paying for the label mark, and recovering the endpoint cell from
the final label response, Y and one cheap correction bit. -/

open Erdos52.Congruence
variable {S : Cloud} {u v : Key} {p d h : ℕ} {ε τ : ℝ}

lemma correction {A B D : Type} (S : Cloud) (a : Edge → A) (b : Edge → B)
    (z : Edge → D) (hc : ∀ i ∈ S.edges, ∀ j ∈ S.edges, z i = z j → b i = b j → a i = a j) :
    uncertainty S.μ a z ≤ H S.μ b := by
  apply le_trans _ (uncertainty_le S.μ b z)
  unfold uncertainty
  refine sub_le_sub ?_ le_rfl
  exact determined _ _ _ (fun i hi j hj h => Prod.ext
    (hc i hi j hj (Prod.mk.inj h).2 (Prod.mk.inj h).1) (Prod.mk.inj h).2)

lemma fee_eq (h : consistent S.labels v u) :
    S.fee ε u v = H S.μ (pair Y (K v)) - H S.μ (pair Y (K u)) -
      ε * (H S.μ (K v) - H S.μ (K u)) := by
  rw [Cloud.fee,Cloud.charge_eq h,Cloud.more_info h]

lemma fee_add {k : Key} (hu : consistent S.labels v u) (hv : consistent S.labels k v) :
    S.fee ε u k = S.fee ε u v + S.fee ε v k := by
  have hh : consistent S.labels k u :=
    fun i hi j hj he => hu i hi j hj (hv i hi j hj he)
  rw [fee_eq hh,fee_eq hu,fee_eq hv]
  ring

namespace Pair
variable (D : Pair S p d h τ)

def pay (v : Key) : Key := refineKey v (fun i => D.tag (vr p i))
def out (v : Key) : Key := refineKey (D.pay v) (fun i => D.response (vr p i))
def ask (e : Edge) : ℕ := Encodable.encode (D.cell (vr p (X e)))

lemma paid (v : Key) : consistent S.labels (D.pay v) v :=
  fun _ _ _ _ he => ((refine_iff _ _ _ _).mp he).1

lemma response_key (v : Key) : consistent S.labels (D.out v) (D.pay v) :=
  fun _ _ _ _ he => ((refine_iff _ _ _ _).mp he).1

lemma tag_charge (he : 0 ≤ ε) (v : Key) : S.fee ε v (D.pay v) ≤ τ/2 := by
  have hh : 0 ≤ S.charge v (D.pay v) := by
    rw [Cloud.charge_as_uncertainty];exact uncertainty_nn _ _ _
  apply le_trans (sub_le_self _ (mul_nonneg he hh))
  apply le_trans _ D.low
  apply correction
  intro i _ j _ hz hb
  exact (refine_iff v (fun x => D.tag (vr p x)) (R i) (R j)).mpr ⟨(Prod.mk.inj hz).2,hb⟩

lemma ask_correct (v : Key) :
    uncertainty S.μ D.ask (pair Y (K (D.out v))) ≤ τ/2 := by
  apply le_trans _ D.low'
  apply correction
  intro i hi j hj hz hb
  obtain ⟨hy,hk⟩ := Prod.mk.inj hz
  have hp (e : Edge) (he : e ∈ S.edges) : vr p (R e) + vr p (X e) = vr p (Y e) := by
    have heq : valVec (Y e) = valVec (R e) + valVec (X e) :=
      valVec_mul (S.pos _ he).1.ne' (S.pos _ he).2.ne'
    rw [vr,vr,vr,heq,Finsupp.add_apply]
  have hadd := (hp i hi).trans ((congrArg (vr p) hy).trans (hp j hj).symm)
  exact congrArg Encodable.encode
    (D.correct _ _ _ _ hadd ((refine_iff (D.pay v) (fun x => D.response (vr p x)) (R i) (R j)).mp hk).2 hb)

lemma responds (v : Key) {i j : ℚ} (he : D.pay v i = D.pay v j)
    (hc : |vr p i - vr p j| ≤ 4*((precision h d:ℤ)-1)) :
    D.out v i = D.out v j :=
  (refine_iff _ _ _ _).mpr ⟨he,D.same_response _ _ ((refine_iff _ _ _ _).mp he).2 hc⟩

end Pair

end
end Erdos52.Sample.Protocol.Grid
end SourceGridCost

/- Erdos52/GridGain.lean -/
section SourceGridGain
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Grid
open Erdos52.Split
noncomputable section


/-! The narrow endpoint cells give both a worst-case depth bound and
a lower bound on the information carried by a row. -/
open Erdos52.Congruence

def drop (κ : ℝ) := -Real.logb 2 (1-κ)

lemma drop_pos {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1) : 0 < drop κ :=
  neg_pos.mpr (Real.logb_neg (by norm_num) (by linarith) (by linarith))

namespace Pair
variable {S : Cloud} {u v : Key} {p d h : ℕ} {ε τ κ C : ℝ}
    (D : Pair S p d h τ)

lemma cell_bound (hd : S.diffuse κ p d)
    (b : ℕ) (hb : b ∈ (S.μ.map D.ask).supp) :
    (S.μ.map D.ask).w b ≤ 1 - κ := by
  simp only [FinDist.map,mem_image] at hb
  obtain ⟨i,_,rfl⟩ := hb
  change S.μ.prob (fun e => D.ask e = D.ask i) ≤ _
  apply le_trans _ (hd (vr p (X i)))
  apply prob_mono
  intro e _ he
  exact smaller (D.narrow _ _ (Encodable.encode_injective he))

lemma drop_bound (hd : S.diffuse κ p d)
    (b : ℕ) (hb : b ∈ (S.μ.map D.ask).supp) :
    (S.slice D.ask b).height + drop κ ≤ S.height := by
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (S.map_pos D.ask hb) (D.cell_bound hd b hb)
  rw [S.slice_prob D.ask hb,Real.logb_div
      (Nat.cast_pos.mpr (card_pos.mpr (S.slice D.ask b).ne)).ne'
      (Nat.cast_pos.mpr (card_pos.mpr S.ne)).ne'] at hh
  unfold Cloud.height drop
  linarith

lemma entropy_bound (hd : S.diffuse κ p d) : drop κ ≤ H S.μ D.ask := by
  have hb : (S.μ.map D.ask).expect (fun _ => drop κ) = drop κ := FinDist.expect_const _ _
  rw [← hb,H,entropy]
  apply sum_le_sum
  intro b hb
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (S.map_pos D.ask hb) (D.cell_bound hd b hb)
  rw [negMulLog2_of_pos (S.map_pos D.ask hb)]
  dsimp only [drop]
  linarith [mul_le_mul_of_nonneg_left hh ((S.μ.map D.ask).w_nonneg b)]

lemma eligible {P : Moduli} (hd : S.diffuse κ p d)
    (hd' : P.digits p = d) (hp : p ∈ P.places) (hh : 2 ≤ h)
    (hc : 0 ≤ C) (hu : consistent S.labels v u)
    (hf : S.fine (fun i j => Within P C j i) v) :
    S.Eligible (drop κ) (C*(4*h*h)) u (D.pay v) (D.out v)
      ⟨scaled P h,p,hp⟩ D.ask := by
  refine ⟨fun i hi j hj he => hu i hi j hj (D.paid v i hi j hj he),
    D.response_key v,fun _ _ _ _ he =>
      congrArg (fun x => Encodable.encode (D.cell (vr p x))) he,D.drop_bound hd,?_⟩
  intro i hi j hj he
  refine ⟨scaled_within hh hc (hf i hi j hj (D.paid v i hi j hj he)),?_⟩
  intro hh
  apply D.responds v he
  rw [vr,vr,valVec_apply_prime _ (P.prime p hp),valVec_apply_prime _ (P.prime p hp),← hd']
  exact hh

lemma net_bound (hd : S.diffuse κ p d) (hu : consistent S.labels v u) (he : 0 ≤ ε)
    (hcost : S.fee ε u v ≤ τ) :
    ε*drop κ - 2*τ ≤ S.net ε u (D.pay v) (D.out v) D.ask := by
  have hh : S.fee ε u (D.pay v) ≤ τ + τ/2 := by
    rw [fee_add hu (D.paid v)]
    exact add_le_add hcost (D.tag_charge he v)
  unfold Cloud.fee at hh
  unfold Cloud.net
  linarith [D.ask_correct v,info_nn S.μ D.ask R,
    mul_le_mul_of_nonneg_left (D.entropy_bound hd) he]

end Pair

end
end Erdos52.Sample.Protocol.Grid
end SourceGridGain

/- Erdos52/ProvedSampling.lean -/
section SourceProvedSampling
/-! # Sampling and extraction without arithmetic geometry

The choices of the grid, the penalty for rare tests, and the partition
costs have all been made before the final size threshold. No hyperplane
covering or Laurent polynomial estimate is used in sampling. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Sample Sample.Protocol Congruence

theorem bounded_sampling : BoundedSampling := by
  intro ε he _ κ hk hk'
  have hd := Grid.drop_pos hk hk'
  let τ := ε * Grid.drop κ / 4
  have ht : 0 < τ := by unfold τ;positivity
  obtain ⟨h,hh,hprice⟩ := Grid.price ht
  refine ⟨Grid.drop κ,ε*Grid.drop κ/2,hd,by positivity,?_⟩
  intro L hL
  obtain ⟨C,hC,hcluster⟩ := Cloud.within_clusters he ht (by linarith : 0 < L)
  refine ⟨C*(4*h*h),by positivity,?_⟩
  intro S u P c hs
  obtain ⟨v,hu,hfine,hfee⟩ := hcluster S u κ P c hs
  refine ⟨Grid.scaled P h,?_⟩
  intro p hp
  have hp' : p ∈ P.places := hp
  obtain ⟨D⟩ := Grid.grids S p (P.positive p hp') hh ht hprice
  refine ⟨D.pay v,D.out v,D.ask,
    D.eligible (hs.wild p hp') rfl hp' hh hC.le hu hfine,?_⟩
  apply le_trans _ (D.net_bound (hs.wild p hp') hu he.le hfee)
  unfold τ
  exact le_of_eq (by ring)

theorem stable_sampling : StableSampling := stable_of_bounded bounded_sampling

theorem local_sampling : LocalSampling := local_of_stable stable_sampling

theorem row_sampling : RowSampling := rows_of_local local_sampling

theorem block_sampling : BlockSampling := blocks_of_rows row_sampling

/-- Full sampling extraction including the separated pair condition,
uniform transfer for the prescribed rules, and exact valuation records. -/
theorem sampling_extraction : SamplingExtraction := sampling_of_blocks block_sampling

/-- The two remaining arithmetic inputs are both geometric. -/
theorem integer_sum_product_of_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation) :
    IntegerSumProduct :=
  integer_sum_product_of_sampling_and_geometry gp hl sampling_extraction

end Erdos52
end SourceProvedSampling

/- Erdos52/JointSmoothing.lean -/
section SourceJointSmoothing
/-! # A common coloring for additive and multiplicative coincidences

Both tests hold on the same set of ordered pairs, with a single color
map. All quantities in the statement use the ordinary finite-set operations.
The only inputs are four positive tolerances. -/

open Finset
open scoped BigOperators Classical
namespace Erdos52

/-- Given any positive overlap exponents, color exponent and exceptional
fraction, a sufficiently large set of positive rationals admits simultaneous
control of its sum and product coincidences. The auxiliary volume exponent
and the size threshold are uniform in the set. -/
theorem joint_smoothing (η θ ζ κ : ℝ)
    (hη : 0 < η) (hθ : 0 < θ) (hζ : 0 < ζ) (hκ : 0 < κ) :
    ∃ J N : ℕ, ∀ n ≥ N, ∀ A : Finset ℚ, A.card = n → (∀ x ∈ A, 0 < x) →
      ∃ (T Z : Finset ℚ) (G : Finset (ℚ × ℚ)) (color : ℚ × ℚ → ℕ × ℕ),
        T.Nonempty ∧ Z.Nonempty ∧ (∀ z ∈ Z, 0 < z) ∧
        T.card ≤ n^J ∧ Z.card ≤ n^J ∧ G ⊆ A ×ˢ A ∧
        (((A ×ˢ A) \ G).card : ℝ) ≤ κ * (n : ℝ)^2 ∧
        ((G.image color).card : ℝ) ≤ (n : ℝ)^ζ ∧
        ∀ x ∈ G, ∀ y ∈ G, color x = color y →
          (x.1 + x.2 = y.1 + y.2 →
            (n : ℝ)^(-η) * T.card ≤ ((T ∩ T.image (· + (y.1 - x.1))).card : ℝ)) ∧
          (x.1 * x.2 = y.1 * y.2 →
            (n : ℝ)^(-θ) * Z.card ≤ ((Z ∩ Z.image (y.1 / x.1 * ·)).card : ℝ)) := by
  obtain ⟨J,N,h⟩ := smooth_covers η θ (ζ/2) (κ/2) hη hθ (by positivity) (by positivity)
  refine ⟨J,N+1,?_⟩
  intro n hn A hA hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨T,Z,hT,hZ,hpZ,ht,hz,a,m,ha,hm⟩ := h n (by omega) A hA hp
  let G := (A ×ˢ A) ∩ (a.good ∩ m.good)
  let color := fun x => (a.color x,m.color x)
  have good {x} (hx : x ∈ G) := mem_inter.mp (mem_inter.mp hx).2
  refine ⟨T,Z,G,color,hT,hZ,hpZ,ht,hz,inter_subset_left,?_,?_,?_⟩
  · have hs : (A ×ˢ A) \ G ⊆ ((A ×ˢ A) \ a.good) ∪ ((A ×ˢ A) \ m.good) := by
      intro x hx
      obtain ⟨hx,hbad⟩ := mem_sdiff.mp hx
      by_cases hax : x ∈ a.good
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,fun hmx =>
          hbad (mem_inter.mpr ⟨hx,mem_inter.mpr ⟨hax,hmx⟩⟩)⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hax⟩)
    have hb := (card_le_card hs).trans (card_union_le _ _)
    have hr := (Nat.cast_le (α := ℝ)).mpr hb
    rw [Nat.cast_add] at hr
    exact hr.trans ((add_le_add ha.1 hm.1).trans_eq (by ring))
  · have hs : G.image color ⊆ (a.good.image a.color) ×ˢ (m.good.image m.color) := by
      intro p h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨mem_image_of_mem _ (good hx).1,mem_image_of_mem _ (good hx).2⟩
    have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_card hs)
    rw [card_product,Nat.cast_mul] at hc
    apply hc.trans
    apply (mul_le_mul ha.2 hm.2 (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_add hn',add_halves]
  · intro x hx y hy he
    obtain ⟨hea,hem⟩ := Prod.mk.inj he
    exact ⟨fun hsum => a.same _ (good hx).1 _ (good hy).1 hsum hea,
      fun hprod => (m.same _ (good hx).2 _ (good hy).2 hprod hem).2⟩

end Erdos52
end SourceJointSmoothing

/- Main.lean -/
section SourceMain
/-! # Integer sum–product over ℤ. Reader's entry point

* Erdos52.joint_smoothing is unconditional. Its statement only uses
  ordinary finite sets, cardinalities, real powers and rational arithmetic.
* Erdos52.sampling_extraction discharges the full sampling requirement.
* Erdos52.Review.conditional_sum_product has two explicit hypotheses.
  Its conclusion uses Mathlib's pointwise operations on finite sets.
  This file makes no claim to have proved the two geometric hypotheses.

The checks below run automatically at the end of this file.
-/

open scoped Pointwise
namespace Erdos52.Review

/-- The conditional reduction in ordinary sumset and product-set notation. -/
theorem conditional_sum_product
    (gp : CommonPrimeSupportGeneralPosition)
    (hl : Congruence.LaurentCancellation) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ, A.Nonempty →
        c * (A.card : ℝ)^(2-ε) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
  intro ε hε hε'
  obtain ⟨c,hc,h⟩ := integer_sum_product_of_geometry gp hl ε hε hε'
  refine ⟨c,hc,?_⟩
  intro A hA
  have hadd : sumset A = A + A :=
    Finset.ext fun _ => mem_sumset.trans Finset.mem_add.symm
  have hmul : prodset A = A * A :=
    Finset.ext fun _ => mem_prodset.trans Finset.mem_mul.symm
  rw [← hadd,← hmul]
  exact h A hA

end Erdos52.Review

-- The theorem types record the hypotheses. The dependency checks alone
-- cannot determine whether the result is conditional.
#check Erdos52.joint_smoothing
#print axioms Erdos52.joint_smoothing
#check Erdos52.integer_sum_product_of_two_estimates
#print axioms Erdos52.integer_sum_product_of_two_estimates
#print Erdos52.CommonPrimeSupportGeneralPosition
#print Erdos52.Congruence.LaurentCancellation
#print Erdos52.SamplingExtraction
#check Erdos52.sampling_extraction
#print axioms Erdos52.sampling_extraction
#check Erdos52.Review.conditional_sum_product
#print axioms Erdos52.Review.conditional_sum_product
end SourceMain

