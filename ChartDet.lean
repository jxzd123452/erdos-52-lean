module

public import OperatorStage

@[expose] public section

open Finset Filter OAI.NumberTheory.Vojta.Geometry
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section


/-! Each nontrivial choice replaces one coordinate by a tilted polynomial.
The diagonal entry of its derivative matrix is exactly the desired ratio.
Distinct blocks use disjoint sets of coordinates. -/
namespace Selector
variable {I A E L : Type} [Fintype A] [Field E] [Algebra ℚ E] {e : A → I → ℤ}
    (s : Selector e) [Fintype I] [DecidableEq I] [DecidableEq L]
    {x : L × I → E} (F : Frame x) {c : A → ℚ}

def chart (x : L × I → E) (c : A → ℚ) (z : L → Choice A) (j : L × I) :=
  s.alter (fun i => x (j.1,i)) (atom x e c j.1) (z j.1) j.2

lemma offblock (c : A → ℚ) (j k : L) (hjk : j ≠ k) (v i : I) (z : L → Choice A) :
    F.base.repr (dlog ℚ (s.chart x c z (k,i))) (j,v) = 0 := by
  have hx : F.D (j,v) (x (k,i)) = 0 := by simp [F.DX,hjk]
  have ht : ∀ a, F.D (j,v) (atom x e c k a) = 0 := by
    intro a
    simp [F.D_atom,hjk]
  rw [F.coeff]
  suffices h : F.D (j,v) (s.chart x c z (k,i)) = 0 by rw [h,zero_div]
  change F.D (j,v) (s.alter (fun w => x (k,w)) (atom x e c k) (z k) i) = 0
  match z k with
  | none => exact hx
  | some ⟨(a,S,b),_⟩ =>
    simp only [alter]
    split
    · rw [Derivation.leibniz_div,s.poly_const _ ht,Derivation.leibniz_zpow,hx]
      simp
    · exact hx

lemma diagonal (hc : ∀ a, c a ≠ 0) (k : L) (a b : A) (S : Finset A)
    (hb : b ∉ S) (hne : a ≠ b) :
    let i := s.pick a b
    let t := atom x e c k
    F.base.repr (dlog ℚ (s.poly t a S / x (k,i) ^ e b i)) (k,i) =
      s.poly t a (insert b S) / s.poly t a S := by
  intro i t
  have hn : s.poly t a S ≠ 0 := s.formal_ne F hc k _ _
  have hx : F.D (k,i) (x (k,i)) = (1:E)*x (k,i) := by simp [F.DX]
  have hd (j : A) : F.D (k,i) (t j) = (e j (s.pick a b):E)*t j := by
    simp [t,i,F.D_atom]
  have hv := zpow_ne_zero (e b i) (F.nz (k,i))
  rw [dlog_div _ hn hv,map_sub,Finsupp.sub_apply,F.coeff,F.coeff,
    euler_zpow _ (F.nz _) hx,mul_one,mul_div_cancel_right₀ _ hv,
    s.poly_step _ a b _ hb hne hd,sub_div,mul_div_cancel_right₀ _ hn]

def matrix (c : A → ℚ) (z : L → Choice A) (k : L) : Matrix I I E :=
  Matrix.of fun i j => F.base.repr (dlog ℚ (s.chart x c z (k,j))) (k,i)

lemma single_det (hc : ∀ a, c a ≠ 0) (z : L → Choice A) (k : L) :
    (s.matrix F c z k).det = s.ratio (atom x e c k) (z k) := by
  have hfix (i j : I) (h : s.chart x c z (k,j) = x (k,j)) :
      s.matrix F c z k i j = (1 : Matrix I I E) i j := by
    rw [matrix,Matrix.of_apply,h,← F.log_eq,Module.Basis.repr_self,Finsupp.single_apply,
      Matrix.one_apply]
    simp [eq_comm]
  cases h : z k with
  | none =>
    have he : s.matrix F c z k = 1 := by
      ext i j
      apply hfix
      simp [chart,h,alter]
    rw [he,Matrix.det_one]
    rfl
  | some val =>
    obtain ⟨⟨a,S,b⟩,hb,hne⟩ := val
    let v := s.pick a b
    let w := fun i => s.matrix F c z k i v
    have he : s.matrix F c z k = (1 : Matrix I I E).updateCol v w := by
      ext i j
      by_cases hj : j = v
      · subst j; rw [Matrix.updateCol_self]
      · rw [Matrix.updateCol_ne hj]
        apply hfix
        simp [chart,h,alter,show j ≠ s.pick a b from hj]
    rw [he,← Matrix.cramer_apply,Matrix.cramer_one]
    change s.matrix F c z k v v = s.poly (atom x e c k) a (insert b S) / _
    rw [matrix,Matrix.of_apply]
    simp only [chart,h,alter,v,ite_true]
    exact s.diagonal F hc k a b S hb hne

lemma chart_det [Fintype L] (hc : ∀ a, c a ≠ 0) (z : L → Choice A) :
    F.base.det (fun j => dlog ℚ (s.chart x c z j)) =
      ∏ k, s.ratio (atom x e c k) (z k) := by
  let M := F.base.toMatrix (fun j => dlog ℚ (s.chart x c z j))
  let perm := Equiv.prodComm I L
  have he : M.submatrix perm perm = Matrix.blockDiagonal (s.matrix F c z) := by
    ext ⟨v,j⟩ ⟨i,k⟩
    rw [Matrix.blockDiagonal_apply']
    by_cases h : j = k
    · subst k
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right h]
      exact s.offblock F c j k h v i z
  rw [Module.Basis.det_apply,← Matrix.det_submatrix_equiv_self perm,he,Matrix.det_blockDiagonal]
  exact prod_congr rfl fun k _ => s.single_det F hc z k

end Selector

end
end Erdos52.Jacobian
