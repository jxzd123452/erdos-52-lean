import FreshRows
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section

open OAI.NumberTheory.Transcendence.Arith

variable {l r : ℕ} {C : ℝ}

/-! Work in natural logarithms. The height of the full list is the sum
of the affine coordinate heights, with one unit added for each row. -/
def cost (x : Point r) := 1 + ∑ j, height (x j)
def total (X : Fin l → ℕ → Point r) (n : ℕ) := ∑ i, cost (X i n)

lemma cost_pos (x : Point r) : 0 < cost x :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => height_nonneg _)

lemma coord_le (X : Fin l → ℕ → Point r) (i : Fin l) (j : Fin r) (n : ℕ) :
    height (X i n j) ≤ total X n := by
  apply le_trans _ (single_le_sum (s := univ) (f := fun k => cost (X k n))
    (fun k _ => (cost_pos _).le) (mem_univ i))
  exact le_add_of_nonneg_of_le zero_le_one (single_le_sum (f := fun k => height (X i n k))
    (fun k _ => height_nonneg _) (mem_univ j))

lemma tuple_cost (x : Point r) :
    ratTupleHeight x * Real.log 2 ≤ 2 * cost x := by
  let m (i : Fin r) := max (x i).num.natAbs (x i).den
  let B := ∏ i, m i
  have hm (i : Fin r) : 0 < m i := (x i).den_pos.trans_le (le_max_right ..)
  have hp : 0 < B := prod_pos fun i _ => hm i
  have hd : tupleCommonDen x ≤ B := by
    have hden : 0 < ∏ i, (x i).den := prod_pos fun i _ => (x i).den_pos
    exact (Nat.le_of_dvd hden (lcm_dvd_prod univ _)).trans
      (prod_le_prod (fun i _ => le_max_right _ _))
  let M := max (tupleCommonDen x) (univ.sup fun i => (tupleClearedNum x i).natAbs)
  have hM : 0 < M := (tupleCommonDen_pos x).trans_le (le_max_left _ _)
  have hMB : M ≤ B * B := by
    apply max_le
    · exact hd.trans (Nat.le_mul_of_pos_right _ hp)
    apply Finset.sup_le
    intro i _
    have hi : (x i).num.natAbs ≤ B :=
      (le_max_left _ _).trans (Nat.le_of_dvd hp (dvd_prod_of_mem m (mem_univ i)))
    rw [tupleClearedNum,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul hi ((Nat.div_le_self _ _).trans hd)
  have hlog : Real.log B = ∑ i, height (x i) := by
    rw [show (B:ℝ) = ∏ i, (m i:ℝ) by simp [B],Real.log_prod]
    · apply sum_congr rfl
      intro i _
      rw [height_eq,Module.finrank_self,Nat.cast_one,div_one,Rat.logHeight₁_eq_log_max]
    · intro i _
      exact (Nat.cast_pos.mpr (hm i)).ne'
  have hh := Real.log_le_log (Nat.cast_pos.mpr hM : (0:ℝ)<M)
    (show (M:ℝ) ≤ (B:ℝ)*B by exact_mod_cast hMB)
  rw [Real.log_mul (by positivity) (by positivity),hlog] at hh
  change (1 + Real.logb 2 M) * Real.log 2 ≤ 2 * (1 + ∑ i, height (x i))
  rw [add_mul,one_mul,Real.logb,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma support_cost (F : Family r C) (hC : 0 < C) (X : Fin l → ℕ → Point r)
    (hx : ∀ i n, X i n ∈ F.pts n) (n : ℕ) :
    (l:ℝ) * (commonPrimeWeight (F.pts n) * Real.log 2) ≤ 2 * C * total X n := by
  have h (i : Fin l) :
      commonPrimeWeight (F.pts n) * Real.log 2 ≤ 2 * C * cost (X i n) := by
    have hs := mul_le_mul_of_nonneg_right (F.common _ _ (hx i n))
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    linarith only [hs,mul_le_mul_of_nonneg_left (tuple_cost (X i n)) hC.le]
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hh

lemma free_nonconstant (hr : 2 ≤ r) {T : Set World} {x : ℕ → Point r}
    (hx : Free T (point x)) (ht : ∀ n, InHyperplaneTorus (x n))
    (i : Fin r) (q : ℚ) : ∀ᶠ n in (U : Filter ℕ), x n i ≠ q := by
  rcases U.em (fun n => x n i = q) with e|e
  · have he : point x i = algebraMap ℚ World q := by
      have hh : Rep (RingHom.id World) (algebraMap ℚ World q) (fun _ => q) :=
        Rep.rat _ _
      exact (Germ.coe_eq.mpr e).trans (Eq.symm hh)
    let b := algebraMap ℚ World q
    let f (j : Fin r) := (if j = i then 1 else 0) - b
    have hsub (j : Fin r) : f j ∈ (adjoin ℚ T).acl := by
      apply sub_mem _ (IntermediateField.algebraMap_mem _ _)
      split
      · exact one_mem _
      · exact zero_mem _
    have hs : ∑ j, f j * point x j = 0 := by
      simp only [f,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,
        ← mul_sum,(point_torus x ht).2,mul_one]
      exact sub_eq_zero.mpr he
    have hz := hx f hsub hs
    let _ : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
    obtain ⟨j,hj⟩ := exists_ne i
    have h₁ := congrFun hz i
    have h₂ := congrFun hz j
    simp [f,hj] at h₁ h₂
    rw [h₂,sub_zero] at h₁
    exact (one_ne_zero h₁).elim
  · exact e

lemma total_tends (F : Family r C) (hr : 2 ≤ r) (X : Fin l → ℕ → Point r)
    (hx : ∀ i n, X i n ∈ F.pts n)
    (hf : ∀ i, Free (earlier (fun j => point (X j)) i) (point (X i))) (i : Fin l) :
    Tendsto (total X) (U : Filter ℕ) atTop := by
  let j : Fin r := ⟨0,by omega⟩
  have hd := free_nonconstant hr (hf i) (fun n => F.torus _ _ (hx i n)) j
  refine tendsto_atTop.2 fun M => ?_
  let B := {q : ℚ | Height.logHeight₁ q ≤ M}
  have hb : B.Finite := Northcott.finite_le (h := Height.logHeight₁ (K := ℚ)) _
  let _ := hb.fintype
  have he : ∀ᶠ n in (U : Filter ℕ), ∀ q : B, X i n j ≠ q.val :=
    Filter.eventually_all.mpr fun q => hd q.val
  filter_upwards [he] with n hn
  by_contra! h
  have hh := (coord_le X i j n).trans h.le
  rw [height_eq,Module.finrank_self,Nat.cast_one,div_one] at hh
  exact hn ⟨_,hh⟩ rfl

end
end Erdos52.Cover
