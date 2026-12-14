import RowRecovery

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


/-! Only one modified column is allowed at each level. Even when
levels contain many coordinates, the only nonzero summand in the
determinant expansion is the identity permutation. -/
variable {I E : Type} [Field E] [Fintype I] [DecidableEq I] {l : ℕ}

lemma sparse_triangular (M : Matrix I I E) (o : I → Fin l) (active : Set I)
    (inj : Set.InjOn o active)
    (up : ∀ i j, i ≠ j → M i j ≠ 0 → j ∈ active ∧ o i ≤ o j) :
    M.det = ∏ i, M i i := by
  rw [Matrix.det_apply,sum_eq_single (1 : Equiv.Perm I)]
  · simp
  · intro σ _ hσ
    suffices h : ∏ j, M (σ j) j = 0 by rw [h,smul_zero]
    by_contra hn
    have hp (j : I) : M (σ j) j ≠ 0 := prod_ne_zero_iff.mp hn j (mem_univ j)
    have ho (j : I) : o (σ j) ≤ o j := by
      by_cases he : σ j = j
      · rw [he]
      exact (up _ _ he (hp _)).2
    apply hσ
    ext j
    by_contra he
    change σ j ≠ j at he
    have hj := (up _ _ he (hp j)).1
    have hj' := (up _ _ (fun e : σ (σ j) = σ j => he (σ.injective e)) (hp (σ j))).1
    have hlt : o (σ j) < o j := lt_of_le_of_ne (ho j) (fun h => he (inj hj' hj h))
    have hh : (∑ k, (o (σ k)).val) < ∑ k, (o k).val :=
      sum_lt_sum (fun k _ => (show (o (σ k)).val ≤ (o k).val from ho k)) ⟨j,mem_univ _,hlt⟩
    exact hh.ne (Equiv.sum_comp σ (fun i => (o i).val))
  · simp

open OAI.NumberTheory.Vojta.Geometry
namespace Flag
variable {r : ℕ} [Algebra ℚ E] {x : Fin l → Fin r → E} (F : Flag x I)
    {a z : Fin l → E}

lemma active_exists (ha : ∀ i, F.Local i (a i)) (hc : ∀ i, F.Change i (a i) (z i))
    (m : Fin l → Bool) :
    ∃ y : I → E, (∀ j, y j ≠ 0) ∧
      (∀ j, y j = x (F.row j) (F.col j) ∨ y j = a (F.row j)) ∧
      F.frame.base.det (fun j => dlog ℚ (y j)) =
        ∏ i, if m i = true ∧ z i ≠ 0 then z i else 1 := by
  let A := {i : Fin l | m i = true ∧ z i ≠ 0}
  have choose_row (i : A) : ∃ t, F.row t = i.val ∧
      z i.val = F.frame.D t (a i.val) / a i.val := (hc _).resolve_left i.property.2
  choose d hd he using choose_row
  have hd' : Function.Injective d := fun p q h => Subtype.ext
    ((hd p).symm.trans ((congrArg F.row h).trans (hd q)))
  let B := Set.range d
  have hb : Set.InjOn F.row B := by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ h
    exact congrArg d (Subtype.ext (by simpa only [hd] using h))
  let y (j : I) := if j ∈ B then a (F.row j) else x (F.row j) (F.col j)
  refine ⟨y,?_,fun j => by unfold y; split <;> simp,?_⟩
  · intro j
    unfold y
    split
    · next h =>
      obtain ⟨i,rfl⟩ := h
      rw [hd]
      intro hz
      apply i.property.2
      rw [he,hz,div_zero]
    · exact F.frame.nz j
  let M := F.frame.base.toMatrix (fun j => dlog ℚ (y j))
  have hfixed (j : I) (hj : j ∉ B) (k : I) :
      M k j = if j = k then 1 else 0 := by
    have hy : y j = x (F.row j) (F.col j) := ite_eq_right hj
    unfold M
    rw [Module.Basis.toMatrix_apply,hy,← F.frame.log_eq,
      Module.Basis.repr_self,Finsupp.single_apply]
  have hup (i j : I) (hne : i ≠ j) (h : M i j ≠ 0) : j ∈ B ∧ F.row i ≤ F.row j := by
    have hj : j ∈ B := Classical.byContradiction fun hn =>
      h ((hfixed j hn i).trans (ite_eq_right (Ne.symm hne)))
    refine ⟨hj,le_of_not_gt fun hlt => h ?_⟩
    change F.frame.base.repr (dlog ℚ (y j)) i = 0
    have hy : y j = a (F.row j) := ite_eq_left hj
    rw [hy,F.frame.coeff,ha _ _ hlt,zero_div]
  rw [Module.Basis.det_apply,sparse_triangular M F.row B hb hup]
  have hh : ∏ j, M j j = ∏ i : A, z i.val := by
    symm
    apply Fintype.prod_of_injective d hd'
    · intro j hj
      rw [hfixed j hj j,ite_eq_left rfl]
    intro i
    have hy : y (d i) = a (F.row (d i)) := ite_eq_left (Set.mem_range_self _)
    change z i.val = F.frame.base.repr (dlog ℚ (y (d i))) (d i)
    rw [hy,hd,F.frame.coeff,he]
  rw [hh]
  symm
  rw [← prod_filter]
  exact prod_subtype _ (fun _ => mem_filter.trans (and_iff_right (mem_univ _))) _
end Flag

end
end Erdos52.Cover
