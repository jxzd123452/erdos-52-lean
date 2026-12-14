import ShortJets

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


open OAI.NumberTheory.Vojta.Geometry
open scoped Matrix
namespace Jet
variable {E J : Type} [Field E] [Algebra ℚ E] {r : ℕ}
    (D : J → Derivation ℚ E E) (y : Fin r → E)

def coeffs (w : Fin r → List J) : Matrix (Fin r) (Fin r) E :=
  Matrix.of fun i => normalized D y (w i)

lemma full (hi : Independent D y) (hy : ∀ k, y k ≠ 0) :
    ∃ w : Fin r → List J, (∀ i, (w i).length ≤ r) ∧ (coeffs D y w).det ≠ 0 := by
  let m : MultilinearMap E (fun _ : Fin r => Fin r → E) E :=
    Matrix.detRowAlternating.toMultilinearMap
  have h : m (1 : Matrix (Fin r) (Fin r) E) ≠ 0 := by
    change (1 : Matrix (Fin r) (Fin r) E).det ≠ 0
    rw [Matrix.det_one]
    exact one_ne_zero
  obtain ⟨v,hv,hne⟩ := Foliation.exists_on_generators m (fun _ => rows D y) _
    (fun i => by rw [spans D y hi hy]; trivial) h
  choose w hw he using hv
  refine ⟨w,hw,?_⟩
  have heq : coeffs D y w = v := funext he
  rw [heq]
  exact hne

def rhs (E : Type) [Field E] (w : Fin r → List J) (j : Fin r) : E :=
  if w j = [] then 1 else 0

lemma row_sum (hs : ∑ i, y i = 1) (w : List J) :
    (∑ i, value D (y i) w) = if w = [] then 1 else 0 := by
  induction w with
  | nil => simpa [value]
  | cons t w ih =>
    simp only [value,← map_sum,ih]
    split <;> simp

lemma system (hy : ∀ k, y k ≠ 0) (hs : ∑ i, y i = 1) (w : Fin r → List J) :
    coeffs D y w *ᵥ y = rhs E w := by
  funext j
  change (∑ k, (value D (y k) (w j) / y k)*y k) = _
  simp_rw [div_mul_cancel₀ _ (hy _)]
  exact row_sum D y hs (w j)

omit [Algebra ℚ E] in
lemma recover {M : Matrix (Fin r) (Fin r) E} (hm : M.det ≠ 0)
    {b : Fin r → E} (hb : M *ᵥ y = b) (j : Fin r) :
    y j = (M.updateCol j b).det / M.det := by
  have he : M.cramer b = M.det • y := by
    rw [← hb,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [← Matrix.cramer_apply,he,Pi.smul_apply,smul_eq_mul,mul_comm, mul_div_cancel_right₀ _ hm]

end Jet

end
end Erdos52.Cover
