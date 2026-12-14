module

public import Laurent
public import OAI.NumberTheory.Vojta.Geometry.Boundary.ChartBounds
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Jacobian
public import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
public import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree

@[expose] public section

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Arith
open ArithmeticJacobian

theorem bounded_degree : BoundedDegreeJacobianBound :=
  boundedDegreeJacobianBound dlogIsometry (arithLimitTheorem Erdos52.rational_log_jacobian)
    (tensorBound InvariantTheory.tensorPrinciple dlogIsometry)

variable {S E : Type} [Field E] {u : Ultrafilter S}

/-- Pointwise representatives of the rational-field germs give an
evaluation in the sense used by the arithmetic Jacobian estimate. -/
lemma is_eval {φ : E →+* Germ (u : Filter S) ℚ} {ev : E → S → ℚ}
    (h : ∀ a, φ a = (ev a : Germ (u : Filter S) ℚ)) :
    IsEval (F := fun _ => ℚ) u ev where
  zero := Germ.coe_eq.mp ((h 0).symm.trans (map_zero φ))
  one := Germ.coe_eq.mp ((h 1).symm.trans (map_one φ))
  add a b := Germ.coe_eq.mp <| (h (a+b)).symm.trans <| (map_add φ a b).trans <| congrArg₂ (·+·) (h a) (h b)
  mul a b := (Rep.agree (h (a*b)) (Rep.mul (h a) (h b)))

variable [CharZero E] [Algebra.EssFiniteType ℚ E]
lemma arithmetic {φ : E →+* Germ (u : Filter S) ℚ} {ev : E → S → ℚ}
    (h : ∀ a, φ a = (ev a : Germ (u : Filter S) ℚ))
    {H : S → ℝ} (hlim : Tendsto H (u : Filter S) atTop)
    (hht : ∀ a, ∃ C : ℝ, ∀ᶠ n in (u : Filter S), height (ev a n) ≤ C * H n)
    {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I E Ω[E⁄ℚ])
    {Z : Type} [Fintype Z] [Nonempty Z] (y : Z → I → E) (hy : ∀ a j, y a j ≠ 0)
    (q : Z → E) (hq : ∀ a, q a = b.det (fun j => dlog ℚ (y a j))) (hn : ∀ a, q a ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (u : Filter S), ∀ f : Place ℚ → Z,
      ∑ᶠ v, (Boundary.logv v (ev (q (f v)) n) -
        penalty v (fun j => ev (y (f v) j) n)) ≤ ε * H n := by
  have hu := bounded_degree (is_eval h) ⟨1,fun _ => (Module.finrank_self ℚ).le⟩
    hlim hht b y hy q hq hn hε
  filter_upwards [hu] with n h' f
  simpa only [Boundary.logv,Place.rat_weight,one_mul,Rat.numberField_discr,
    Int.cast_one,abs_one,Real.log_one,zero_div,zero_add] using h' f

end
end Erdos52.Cover
