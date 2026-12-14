import ChartDet
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

open Finset Filter OAI.NumberTheory.Vojta.Geometry
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Boundary

/-! Relate the finite places in the logarithmic Jacobian theorem to the
concrete rational valuations in the sampling argument. -/
def index : Place ℚ → ℕ
  | .inf _ => 0
  | .fin w => w.resPrime.val

lemma rational_abv (w : FinPlace ℚ) {y : ℚ} (hy : y ≠ 0) :
    w.abv y = (w.resPrime.val:ℝ) ^ (-padicValRat w.resPrime.val y) := by
  let p := w.resPrime.val
  let _ : Fact p.Prime := ⟨w.resPrime.property⟩
  let z : PPlace ℚ p := ⟨w,rfl⟩
  have he : w.abv y = ‖(y : ℚ_[p])‖ := by
    simpa only [Rat.cast_id] using z.abv_ratCast y
  rw [he,Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hy),Padic.valuation_ratCast]

lemma log_abv (w : FinPlace ℚ) {y : ℚ} (hy : y ≠ 0) :
    Real.log (w.abv y) =
      -(padicValRat w.resPrime.val y:ℝ) * Real.log w.resPrime.val := by
  rw [rational_abv w hy,Real.log_zpow,Int.cast_neg]

lemma outside (P : Moduli) {J : Type} {X : J → ℚ} (hx : ∀ j, X j ≠ 0)
    (hs : ∀ p, p ∉ P.places → ∀ j, valVec (X j) p = 0)
    (v : Place ℚ) (hv : index v ∉ P.places) :
    charge v X = 0 := by
  cases v with
  | inf => rfl
  | fin w =>
    have hu (j : J) : w.abv (X j) = 1 := by
      have h := hs _ hv j
      rw [index,valVec_apply_prime _ w.resPrime.property] at h
      rw [rational_abv w (hx j),h,neg_zero,zpow_zero]
    simp only [charge,ite_eq_left hu]

def slot (P : Moduli) (p : ↥P.places) : FinPlace ℚ := by
  let _ : Fact p.val.Prime := ⟨P.prime _ p.property⟩
  exact (Classical.arbitrary (PPlace ℚ p.val)).val

lemma slot_index (P : Moduli) (p : ↥P.places) : (slot P p).resPrime.val = p.val := by
  let _ : Fact p.val.Prime := ⟨P.prime _ p.property⟩
  exact (Classical.arbitrary (PPlace ℚ p.val)).property

def address (P : Moduli) (p : ↥P.places) := Place.fin (slot P p)

lemma address_index (P : Moduli) (p : ↥P.places) : index (address P p) = p.val :=
  slot_index P p

lemma address_inj (P : Moduli) : Function.Injective (address P) := by
  intro p q h
  exact Subtype.ext <| (address_index P p).symm.trans
    ((congrArg index h).trans (address_index P q))

lemma at_slot (P : Moduli) (v : Place ℚ) (hv : index v ∈ P.places) :
    v = address P ⟨index v,hv⟩ := by
  cases v with
  | inf => exact ((P.prime _ hv).ne_zero rfl).elim
  | fin w =>
    apply congrArg Place.fin
    exact FinPlace.rat_resPrime_injective (Subtype.ext (slot_index P ⟨w.resPrime.val,hv⟩).symm)

lemma finite_sum (P : Moduli) (g : Place ℚ → ℝ) (hg : ∀ v, index v ∉ P.places → g v = 0) :
    ∑ᶠ v, g v = ∑ p : ↥P.places, g (address P p) := by
  have h : Function.support g ⊆ ↑(univ.image (address P)) := by
    intro v hv
    have hm : index v ∈ P.places := by
      by_contra hn
      exact hv (hg v hn)
    exact mem_image.mpr ⟨⟨_,hm⟩,mem_univ _,(at_slot P _ hm).symm⟩
  rw [finsum_eq_sum_of_support_subset g h,sum_image (address_inj P).injOn]

lemma charge_cap {J : Type} (P : Moduli) (p : ↥P.places) (y : J → ℚ) :
    charge (address P p) y ≤ (P.digits p.val:ℝ) * Real.log p.val := by
  have hn := Real.log_pos (show (1:ℝ)<p.val by exact_mod_cast (P.prime _ p.property).one_lt)
  have hd : 1 ≤ (P.digits p.val:ℝ) := by exact_mod_cast P.positive _ p.property
  simp only [address,charge,slot_index]
  split
  · exact mul_nonneg (by positivity) hn.le
  · exact le_mul_of_one_le_left hn.le hd

/-! One total charge per rational prime suffices, even if the chart
chooses a different replacement in every block at that prime. -/

lemma payment {J Z : Type} (P : Moduli) (B : ℕ → ℝ) (q : Z → ℚ) (y : Z → J → ℚ)
    (z₀ : Z) (hq : q z₀ = 1) (hx : ∀ j, y z₀ j ≠ 0)
    (hs : ∀ p, p ∉ P.places → ∀ j, valVec (y z₀ j) p = 0)
    (pick : ∀ p : ↥P.places, ∃ z, Real.log ((address P p).abv (q z)) = B p.val * Real.log p.val)
    (hu : ∀ f : Place ℚ → Z, ∑ᶠ v,
      (Real.log (v.abv (q (f v))) - charge v (y (f v))) ≤ Real.log 2 * P.total) :
    (∑ p ∈ P.places, B p * Real.logb 2 p) ≤ 2 * P.total := by
  choose best hbest using pick
  let f (v : Place ℚ) := if h : index v ∈ P.places then best ⟨_,h⟩ else z₀
  let g (v : Place ℚ) := Real.log (v.abv (q (f v))) - charge v (y (f v))
  have ho (v : Place ℚ) (hv : index v ∉ P.places) : g v = 0 := by
    have he : f v = z₀ := dite_eq_right hv
    simp only [g,he,hq,map_one,Real.log_one,outside P hx hs v hv,sub_zero]
  have ub : ∑ᶠ v, g v ≤ Real.log 2 * P.total := hu f
  rw [finite_sum P g ho] at ub
  have point (p : ↥P.places) :
      (B p.val * Real.logb 2 p.val - P.wt p.val) * Real.log 2 ≤ g (address P p) := by
    have he : f (address P p) = best p := by
      simp [f,address_index,p.property]
    unfold g
    rw [he,hbest,sub_mul,Moduli.wt,Real.logb,mul_assoc,mul_assoc,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
    exact sub_le_sub_left (charge_cap P p _) _
  have hc := (sum_le_sum (s := univ) fun p _ => point p).trans ub
  rw [← sum_mul,sum_sub_distrib] at hc
  have hh : (∑ p : ↥P.places, P.wt p.val) = P.total := sum_attach P.places P.wt
  have he : (∑ p : ↥P.places, B p.val * Real.logb 2 p.val) =
      ∑ p ∈ P.places, B p * Real.logb 2 p :=
    sum_attach P.places (fun p => B p * Real.logb 2 p)
  rw [hh,he,mul_comm (Real.log 2)] at hc
  linarith only [le_of_mul_le_mul_right hc (Real.log_pos (by norm_num : (1:ℝ) < 2))]

end
end Erdos52.Jacobian
