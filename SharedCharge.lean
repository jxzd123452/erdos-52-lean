import ArithmeticBound

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Boundary

variable {I : Type} {l : ℕ} {P : Finset ℕ}

def weight (P : Finset ℕ) := ∑ p ∈ P, Real.log p
def tax (P : Finset ℕ) (v : Place ℚ) := ∑ p ∈ P, |logv v (p:ℚ)|

lemma weight_eq (P : Finset ℕ) : weight P = primeWeight P * Real.log 2 := by
  rw [primeWeight,sum_mul]
  exact sum_congr rfl fun p _ => by
    rw [Real.logb,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

lemma tax_bound (hp : ∀ p ∈ P, Nat.Prime p) : HasMean (tax P) (2 * weight P) := by
  rw [weight,mul_sum]
  apply hasMean_sum
  intro p h
  have he : height (p:ℚ) = Real.log p := by
    let _ : NeZero p := ⟨(hp p h).ne_zero⟩
    rw [height_eq,Module.finrank_self,Nat.cast_one,div_one,Rat.logHeight₁_natCast]
  rw [← he]
  exact hasMean_abs_logv (p:ℚ)

lemma cost_of_nonunit (v : FinPlace ℚ) {y : ℚ} (hy : y ≠ 0) (h : v.abv y ≠ 1) :
    Boundary.step v ≤ |logv (.fin v) y| := by
  have hn : padicValRat v.resPrime.val y ≠ 0 := by
    intro hh
    apply h
    rw [rational_abv v hy,hh,neg_zero,zpow_zero]
  have hh : (1:ℝ) ≤ |(padicValRat v.resPrime.val y:ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  rw [logv,Place.abv_fin,log_abv v hy,abs_mul,abs_neg,abs_of_pos (show 0 < Real.log (v.resPrime.val:ℝ) from step_pos v)]
  exact le_mul_of_one_le_left (step_pos v).le hh

def Paid (P : Finset ℕ) (b : Fin l → ℚ) (y : ℚ) : Prop :=
  y ≠ 0 ∧ ((∀ p, p ∉ P → valVec y p = 0) ∨ ∃ i, y = b i)

lemma pay (P : Finset ℕ) (b : Fin l → ℚ) (y : I → ℚ) (h : ∀ j, Paid P b (y j))
    (v : Place ℚ) :
    charge v y ≤ tax P v + ∑ i, |logv v (b i)| := by
  have ht : 0 ≤ tax P v := sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0 ≤ ∑ i, |logv v (b i)| := sum_nonneg fun _ _ => abs_nonneg _
  cases v with
  | inf => exact add_nonneg ht hb
  | fin w =>
    by_cases hu : ∀ j, w.abv (y j) = 1
    · rw [charge,ite_eq_left hu]
      exact add_nonneg ht hb
    rw [charge,ite_eq_right hu]
    by_cases hp : w.resPrime.val ∈ P
    · apply le_add_of_le_of_nonneg _ hb
      have hle := single_le_sum (s := P) (f := fun p : ℕ => |logv (.fin w) (p:ℚ)|)
        (fun _ _ => abs_nonneg _) hp
      rw [logv,Place.abv_fin,w.abv_resPrime,Real.log_inv,abs_neg,abs_of_pos (show 0 < Real.log (w.resPrime.val:ℝ) from step_pos w)] at hle
      exact hle
    apply le_add_of_nonneg_of_le ht
    push Not at hu
    obtain ⟨j,hj⟩ := hu
    obtain ⟨hne,hs|⟨i,he⟩⟩ := h j
    · have hz := hs _ hp
      rw [valVec_apply_prime _ w.resPrime.property] at hz
      exact (hj (by rw [rational_abv w hne,hz,neg_zero,zpow_zero])).elim
    · have hle := cost_of_nonunit w hne hj
      rw [he] at hle
      exact hle.trans (single_le_sum (f := fun i => |logv (.fin w) (b i)|)
        (fun _ _ => abs_nonneg _) (mem_univ i))

lemma penalty_eq_charge (v : Place ℚ) (y : I → ℚ) :
    ArithmeticJacobian.penalty v y = charge v y := by
  cases v with
  | inf => unfold ArithmeticJacobian.penalty; split <;> rfl
  | fin w =>
    have he : w.e = 1 := Nat.eq_one_of_mul_eq_one_right
      (show w.e * w.f = 1 from (Place.fin w).rat_deg)
    simp [ArithmeticJacobian.penalty,ArithmeticJacobian.step,charge,he]

end
end Erdos52.Cover
