module

public import SharedCharge

@[expose] public section

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Boundary

variable {I E : Type} [Field E] {l : ℕ}

abbrev Mask (l : ℕ) := Fin l → Bool

def masked (z : Fin l → E) (m : Mask l) :=
  ∏ i, if m i = true ∧ z i ≠ 0 then z i else 1

lemma masked_ne (z : Fin l → E) (m : Mask l) : masked z m ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  split
  · next h => exact h.2
  · exact one_ne_zero

def best (z : Fin l → ℚ) (v : Place ℚ) : Mask l :=
  fun i => decide (0 < logv v (z i))

lemma optimal (z : Fin l → ℚ) (v : Place ℚ) :
    logv v (masked z (best z v)) = ∑ i, max (logv v (z i)) 0 := by
  rw [masked,logv_prod]
  · apply sum_congr rfl
    intro i _
    by_cases hp : 0 < logv v (z i)
    · have hn : z i ≠ 0 := by intro hz; simp [hz,logv] at hp
      simp only [best,decide_eq_true_eq,ite_eq_left (And.intro hp hn),max_eq_left hp.le]
    · rw [max_eq_right (le_of_not_gt hp)]
      have he : best z v i ≠ true := by simpa [best] using hp
      rw [ite_eq_right (fun h => he h.1),logv,map_one,Real.log_one]
  · intro i
    split
    · next h => exact h.2
    · exact one_ne_zero

lemma mask_budget [Fintype I] {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (b z : Fin l → ℚ) (y : Mask l → I → ℚ) (hy : ∀ m j, Paid P b (y m j))
    {B : ℝ} (hu : ∀ f : Place ℚ → Mask l,
      ∑ᶠ v, (logv v (masked z (f v)) - charge v (y (f v))) ≤ B) :
    (∑ i, height (z i)) ≤ 2 * weight P + (∑ i, 2 * height (b i)) + B := by
  have hchoice := hu (best z)
  simp_rw [optimal] at hchoice
  let fee (v : Place ℚ) := charge v (y (best z v))
  have hfee : Light fee := light_choice (best z) (fun m => light_charge (fun i => (hy m i).1))
  have hh := hfee.hasMean.le ((tax_bound hp).add (hasMean_sum_abs_logv b))
    (fun v => pay P b _ (hy (best z v)) v)
  have hg : HasMean (fun v => ∑ i, max (logv v (z i)) 0) (∑ i, height (z i)) :=
    hasMean_sum (fun i _ => hasMean_pos_logv (z i))
  have he := (hg.sub hfee.hasMean).eq
  simp only [mean_place,Place.rat_weight,one_mul] at he hh
  change (∑ᶠ v, ((∑ i, max (logv v (z i)) 0) - fee v)) ≤ B at hchoice
  rw [he] at hchoice
  exact (sub_le_iff_le_add'.mp hchoice).trans (add_le_add_left hh _)

end
end Erdos52.Cover
