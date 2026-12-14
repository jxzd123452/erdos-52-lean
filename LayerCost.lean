module

public import Scene

@[expose] public section

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
variable {I E : Type} [Field E] [CharZero E] {l r : ℕ}
    {x : Fin l → Fin r → E}

namespace Scene
variable (D : Scene x) (F : Flag x I) [Fintype I] [Algebra.EssFiniteType ℚ E]

def cap (ε : ℝ) (n : ℕ) := 2 * weight (D.P n) + l + ε * D.H n

def factor : ℕ → ℝ
  | 0 => 1
  | k+1 => 1 + 4 * factor k

lemma factor_pos (k : ℕ) : 0 < factor k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [factor]; positivity

lemma start [Nonempty (Fin r)] (z : Fin l → E) (hz : ∀ i, F.Layer i 0 (z i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (U : Filter ℕ), D.mass z n ≤ D.cap ε n := by
  have hsel (i : Fin l) : ∃ (j : Fin r) (t : E), F.Change i (x i j) t ∧
      (z i = t ∨ z i = 0 ∨ z i = 1) := by
    rcases hz i with h|h|⟨j,h⟩
    · exact ⟨Classical.arbitrary _,0,Or.inl rfl,Or.inr (Or.inl h)⟩
    · exact ⟨Classical.arbitrary _,0,Or.inl rfl,Or.inr (Or.inr h)⟩
    · exact ⟨j,z i,h,Or.inl rfl⟩
  choose j t hc he using hsel
  have h := D.changes F (a := fun i => x i (j i)) (z := t)
    (fun i => F.local_entry i (j i)) hc 0
    (D.units.mono fun _ h i => Or.inl (h i (j i))) hε
  filter_upwards [h,D.eq_zero,D.eq_one] with n hn h0 h1
  have hu : D.mass 0 n = 0 := by simp [mass,h0]
  rw [hu,mul_zero,add_zero] at hn
  have hm : D.mass z n ≤ D.mass t n := by
    apply sum_le_sum
    intro i _
    rcases he i with hi|hi|hi
    · exact le_of_eq (congrArg (fun a => height (D.ev a n)) hi)
    · rw [hi,h0,height_zero]; exact height_nonneg _
    · rw [hi,h1,height_one]; exact height_nonneg _
  unfold cap
  linarith only [hn,hm,Nat.cast_nonneg (α := ℝ) l]

omit [Fintype I] [Algebra.EssFiniteType ℚ E] [CharZero E] in
lemma ev_sub (a b : E) : ∀ᶠ n in (U : Filter ℕ), D.ev (a-b) n = D.ev a n - D.ev b n := by
  filter_upwards [(is_eval D.rep).add (a-b) b] with n he
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

omit [Fintype I] [Algebra.EssFiniteType ℚ E] [CharZero E] in
lemma ev_div (a b : E) : ∀ᶠ n in (U : Filter ℕ), D.ev (a/b) n = D.ev a n / D.ev b n :=
  (D.represents _).agree ((D.represents a).div (D.represents b))

omit [Fintype I] [Algebra.EssFiniteType ℚ E] in
lemma combine {i : Fin l} {a b z : E} (h : F.Combine i a b z) :
    ∃ w : E, F.Change i a w ∧ ∀ᶠ n in (U : Filter ℕ),
      height (D.ev z n) ≤ 1 + height (D.ev a n) + height (D.ev b n) + height (D.ev w n) := by
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rcases h with rfl|rfl|rfl|rfl|rfl|h
  · refine ⟨0,Or.inl rfl,Eventually.of_forall fun n => ?_⟩
    linarith only [height_nonneg (D.ev b n),height_nonneg (D.ev 0 n)]
  · refine ⟨0,Or.inl rfl,?_⟩
    filter_upwards [(is_eval D.rep).add a b] with n hn
    rw [hn]
    linarith only [height_add_le (D.ev a n) (D.ev b n),ht,height_nonneg (D.ev 0 n)]
  · refine ⟨0,Or.inl rfl,?_⟩
    filter_upwards [D.ev_sub a b] with n hn
    rw [hn]
    linarith only [height_sub_le (D.ev a n) (D.ev b n),ht,height_nonneg (D.ev 0 n)]
  · refine ⟨0,Or.inl rfl,?_⟩
    filter_upwards [(is_eval D.rep).mul a b] with n hn
    rw [hn]
    linarith only [height_mul_le (D.ev a n) (D.ev b n),height_nonneg (D.ev 0 n)]
  · refine ⟨0,Or.inl rfl,?_⟩
    filter_upwards [D.ev_div a b] with n hn
    rw [hn]
    linarith only [height_div_le (D.ev a n) (D.ev b n),height_nonneg (D.ev 0 n)]
  · refine ⟨z,h,Eventually.of_forall fun n => ?_⟩
    linarith only [height_nonneg (D.ev a n),height_nonneg (D.ev b n)]

lemma layer_cost [Nonempty (Fin r)] {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) (z : Fin l → E) (hz : ∀ i, F.Layer i k (z i)) :
    ∀ᶠ n in (U : Filter ℕ), D.mass z n ≤ factor k * D.cap ε n := by
  induction k generalizing z with
  | zero =>
    simpa only [factor,one_mul] using D.start F _ hz hε
  | succ k ih =>
    simp only [Flag.Layer] at hz
    choose a b ha hb h using hz
    choose w hw he using fun i => D.combine F (h i)
    have hh := D.changes F (fun i => (ha i).locality) hw a
      (Eventually.of_forall fun _ _ => Or.inr rfl) hε
    filter_upwards [ih a ha,ih b hb,hh,Filter.eventually_all.mpr he] with n hu hv ht hp
    have hm := sum_le_sum (s := univ) fun i _ => hp i
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hm
    change D.mass z n ≤ (l:ℝ) + D.mass a n + D.mass b n + D.mass w n at hm
    rw [factor]
    unfold cap at hu hv ⊢
    linarith only [hu,hv,ht,hm]

end Scene

end
end Erdos52.Cover
