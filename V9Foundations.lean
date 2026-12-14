module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

@[expose] public section

/-! Finite combinatorics, entropy and the fourth-product estimate. Adapted from the v11 V9 module. -/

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
