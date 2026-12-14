import Representatives
import ChartPayment

open Finset Filter OAI.NumberTheory.Vojta.Geometry
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section


open Erdos52.Record Selector
variable {S E A : Type} [Field E] [Algebra ℚ E] [Fintype A] {u : Ultrafilter S}
    {φ : E →+* Germ (u : Filter S) ℚ} {l r d : ℕ}
    {x : Slots l r d → E} {X : S → Rows l r d}
    (hx : ∀ j, Rep φ (x j) (fun t => coords (X t) j))
    {f : A → Fin r → Exponent d} (s : Selector (flatten f))

include hx

omit [Fintype A] in
lemma rep_atom (c : A → ℚ) (k : Fin l) (a : A) :
    Rep φ (atom x (flatten f) c k a) (fun t => term f c (X t k) a) := by
  apply (Rep.rat φ (c a)).mul
  have hp := Rep.prod (x := fun i => x (k,i) ^ flatten f a i)
    (y := fun t i => coords (X t) (k,i) ^ flatten f a i)
    (fun i => (hx (k,i)).power (flatten f a i))
  simpa only [Fintype.prod_prod_type,flatten,coords,monomial] using hp

lemma rep_stage (c : A → ℚ) (k : Fin l) (a : A) (T : Finset A) :
    Rep φ (s.poly (atom x (flatten f) c k) a T)
      (fun t => s.stage (term f c (X t k)) a T) := by
  exact Rep.sum (y := fun t i => s.mult a T i * term f c (X t k) i)
    (fun i => (Rep.rat φ (s.mult a T i)).mul (rep_atom hx c k i))

lemma rep_ratio (c : A → ℚ) (k : Fin l) (z : Choice A) :
    Rep φ (s.ratio (atom x (flatten f) c k) z)
      (fun t => s.ratio (term f c (X t k)) z) := by
  match z with
  | none => exact Rep.one _
  | some ⟨(a,T,b),_⟩ =>
    simp only [ratio,poly_rat]
    exact (rep_stage hx s c k a (insert b T)).div (rep_stage hx s c k a T)

lemma rep_det (c : A → ℚ) (z : Fin l → Choice A) :
    Rep φ (∏ k, s.ratio (atom x (flatten f) c k) (z k))
      (fun t => ∏ k, s.ratio (term f c (X t k)) (z k)) :=
  Rep.prod (y := fun t k => s.ratio (term f c (X t k)) (z k))
    (fun k => rep_ratio hx s c k (z k))

end
end Erdos52.Jacobian
