module

public import GeometricUpper
public import OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts
public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound

@[expose] public section

/-! The common-prime-support hyperplane bound is the sole remaining
mathematical hypothesis of the integer sum–product theorem below. -/
open scoped Pointwise
namespace Erdos52
open OAI.NumberTheory.Vojta.Geometry

theorem rational_log_jacobian : Boundary.RationalLogJacobianBound :=
  Boundary.rational OAI.NumberTheory.Vojta.Geometry.Jacobian.integerJacobianBound

theorem generic_gain_bound : Erdos52.Jacobian.GenericUpper :=
  Erdos52.Jacobian.upper_of_jacobian rational_log_jacobian

theorem laurent_cancellation : Congruence.LaurentCancellation :=
  Erdos52.Jacobian.laurent_of_generic_upper generic_gain_bound

theorem integer_sum_product_of_common_support
    (gp : CommonPrimeSupportGeneralPosition) : IntegerSumProduct :=
  integer_sum_product_of_geometry gp laurent_cancellation

theorem Review.sum_product_of_common_support
    (gp : CommonPrimeSupportGeneralPosition) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ, A.Nonempty →
        c * (A.card : ℝ)^(2-ε) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) :=
  Review.conditional_sum_product gp laurent_cancellation

#check laurent_cancellation
#print axioms rational_log_jacobian
#print axioms generic_gain_bound
#print axioms laurent_cancellation
#print axioms sampling_extraction
#check Review.sum_product_of_common_support
#print axioms Review.sum_product_of_common_support
end Erdos52
