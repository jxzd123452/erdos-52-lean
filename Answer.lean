module

public import PrimeCover

@[expose] public section

/-!
# Integer sum–product

The main theorem uses Mathlib's pointwise operations on finite sets of
integers. There are no additional number-theoretic hypotheses.
-/

open scoped Pointwise
namespace Erdos52

theorem common_prime_support : CommonPrimeSupportGeneralPosition := Cover.covering

theorem integer_sum_product : IntegerSumProduct :=
  integer_sum_product_of_common_support common_prime_support

theorem sum_product_nonempty :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ, A.Nonempty →
        c * (A.card : ℝ) ^ (2 - ε) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) :=
  Review.sum_product_of_common_support common_prime_support

/-- Erdős problem 52 for finite sets of integers, including the empty set. -/
theorem erdos_52 :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  intro ε hε hε'
  obtain ⟨c,hc,h⟩ := sum_product_nonempty ε hε hε'
  refine ⟨c,hc,fun A => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp [Real.zero_rpow (show 2 - ε ≠ 0 by linarith)]
  · exact h A hne

/-- Allow every positive real epsilon when A is nonempty. -/
theorem sum_product_all_positive :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ, A.Nonempty →
        c * (A.card : ℝ) ^ (2 - ε) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
  intro ε hε
  obtain ⟨c,hc,h⟩ := sum_product_nonempty (min ε (1/2)) (by positivity)
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  refine ⟨c,hc,fun A hA => le_trans ?_ (h A hA)⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast Finset.card_pos.mpr hA)
    (sub_le_sub_left (min_le_left _ _) _)) hc.le

#check erdos_52
#check sum_product_all_positive
#print axioms sampling_extraction
#print axioms laurent_cancellation
#print axioms Cover.bounded_degree
#print axioms common_prime_support
#print axioms integer_sum_product
#print axioms sum_product_nonempty
#print axioms erdos_52
#print axioms sum_product_all_positive
end Erdos52
