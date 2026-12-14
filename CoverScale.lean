module

public import LayerCost
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
variable {I E : Type} [Field E] [CharZero E] {l r : ℕ}
    {x : Fin l → Fin r → E}

/-! The cost multiplier depends on r alone. We can therefore choose
the number of rows after fixing the multiplier. -/

def multiplier (r : ℕ) : ℝ := r * Scene.factor (Flag.depth r)

lemma multiplier_pos (hr : 0 < r) : 0 < multiplier r :=
  mul_pos (Nat.cast_pos.mpr hr) (Scene.factor_pos _)

namespace Scene
variable (D : Scene x) [Algebra.EssFiniteType ℚ E] [Nonempty (Fin r)]

lemma recovered {ε : ℝ} (hε : 0 < ε)
    (ht : adjoin ℚ (Set.range (listEntries x)) = ⊤)
    (hx : ∀ i j, x i j ≠ 0) (hs : ∀ i, ∑ j, x i j = 1)
    (hf : ∀ i, Free (earlier x i) (x i)) :
    ∀ᶠ n in (U : Filter ℕ),
      (∑ j, D.mass (fun i => x i j) n) ≤ multiplier r * D.cap ε n := by
  obtain ⟨I,⟨inst⟩,⟨G⟩⟩ := make_flag x ht
  have h := fun j => D.layer_cost G hε (Flag.depth r) (fun i => x i j)
    (fun i => G.recover i (hx i) (hs i) (hf i) j)
  filter_upwards [Filter.eventually_all.mpr h] with n hn
  have hu := sum_le_sum (s := univ) fun j _ => hn j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hu
  exact hu

lemma incompatible {C : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hl : 16 * multiplier r * C < l)
    (ht : adjoin ℚ (Set.range (listEntries x)) = ⊤)
    (hx : ∀ i j, x i j ≠ 0) (hs : ∀ i, ∑ j, x i j = 1)
    (hf : ∀ i, Free (earlier x i) (x i))
    (hh : ∀ᶠ n in (U : Filter ℕ), D.H n =
      (l:ℝ) + ∑ j, D.mass (fun i => x i j) n)
    (hw : ∀ n, (l:ℝ) * weight (D.P n) ≤ 2 * C * D.H n) : False := by
  let Q := multiplier r
  have hQ : 0 < Q := multiplier_pos hr
  have hL : 0 < (l:ℝ) := lt_trans (by change 0 < 16 * Q * C; positivity) hl
  let ε := 1/(4*Q)
  have hε : 0 < ε := by unfold ε; positivity
  have hlim := D.lim.eventually (eventually_gt_atTop (4 * (1+Q) * (l:ℝ)))
  obtain ⟨n,⟨hbig,he⟩,hu⟩ := ((hlim.and hh).and
    (D.recovered hε ht hx hs hf)).exists
  have hpos : 0 < D.H n := lt_trans (by positivity) hbig
  have hw' : 8 * Q * weight (D.P n) < D.H n := by
    apply lt_of_mul_lt_mul_left _ hL.le
    have h1 := mul_le_mul_of_nonneg_left (hw n) (show 0 ≤ 8 * Q by positivity)
    have h2 := mul_lt_mul_of_pos_right hl hpos
    change 16 * Q * C * D.H n < _ at h2
    linarith only [h1,h2]
  have hmul : Q * (ε * D.H n) = D.H n / 4 := by
    unfold ε
    field_simp
  change (∑ j, D.mass (fun i => x i j) n) ≤ Q * (2 * weight (D.P n) + l + ε * D.H n) at hu
  linarith only [hbig,hw',hmul,hu,he,hpos]
end Scene

end
end Erdos52.Cover
