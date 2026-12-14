module

public import V9Foundations

@[expose] public section

/-! Conditional entropy, multiplicative relations and arithmetic reduction. Adapted from the v11 V9 module. -/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3


/- Erdos52/Conditioning.lean -/
section SourceConditioning
/-! Entropy of observables conditioned on a finite-valued map. Only the
support of a positive-probability conditional law is used. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Split
noncomputable section

variable {Ω A B C : Type}

def H (μ : FinDist Ω) (X : Ω → A) := entropy (μ.map X)

def pair (X : Ω → A) (Y : Ω → B) (i : Ω) := (X i,Y i)

variable (μ : FinDist Ω)

lemma congr_H (X Y : Ω → A) (h : ∀ i ∈ μ.supp, X i = Y i) : H μ X = H μ Y := by
  apply entropy_congr
  intro a
  simp only [FinDist.map,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [h i hi]

lemma map_H (X : Ω → A) (g : A → B) : H (μ.map X) g = H μ (g ∘ X) :=
  entropy_map_comp μ X g

lemma project (X : Ω → A) (Y : Ω → B) (g : B → A)
    (h : ∀ i ∈ μ.supp, X i = g (Y i)) : H μ X ≤ H μ Y := by
  rw [congr_H μ X (g ∘ Y) h,← map_H]
  exact entropy_map_le _ _

lemma pair_left (X : Ω → A) (Y : Ω → B) : H μ X ≤ H μ (pair X Y) :=
  project μ _ _ Prod.fst (fun _ _ => rfl)

lemma pair_recover (X : Ω → A) (Y : Ω → B) (g : A → B)
    (h : ∀ i ∈ μ.supp, Y i = g (X i)) : H μ (pair X Y) = H μ X :=
  le_antisymm (project μ _ _ (fun x => (x,g x)) (fun i hi => Prod.ext rfl (h i hi)))
    (pair_left μ X Y)

variable (K : Ω → B)

def given (b : B) : FinDist Ω :=
  if hb : 0 < (μ.map K).w b then μ.cond (fun i => K i = b) hb else μ

lemma given_mem {b : B} (hb : 0 < (μ.map K).w b) {i : Ω} :
    i ∈ (given μ K b).supp ↔ i ∈ μ.supp ∧ K i = b := by
  rw [given,dite_eq_left hb]
  exact mem_filter

lemma avg_le (f : B → ℝ) {r : ℝ} (h : ∀ b, 0 < (μ.map K).w b → f b ≤ r) :
    (μ.map K).expect f ≤ r := by
  calc
    _ ≤ (μ.map K).expect (fun _ => r) := by
      apply sum_le_sum
      intro b _
      rcases ((μ.map K).w_nonneg b).eq_or_lt with hh|hh
      · simp [← hh]
      · exact mul_le_mul_of_nonneg_left (h b hh) hh.le
    _ = r := FinDist.expect_const _ _

lemma fiber_H (X : Ω → A) (b : B)
    (hb : 0 < (μ.map K).w b) (h' : 0 < ((μ.map (pair X K)).map Prod.snd).w b) :
    entropy ((μ.map (pair X K)).fiber b h') = H (given μ K b) X := by
  apply entropy_congr
  intro a
  change (μ.map (pair X K)).w (a,b) / ((μ.map (pair X K)).map Prod.snd).w b =
    ((given μ K b).map X).w a
  rw [FinDist.map_comp_w,given,dite_eq_left hb]
  change (μ.map (pair X K)).w (a,b) / (μ.map K).w b =
    ((μ.cond (fun i => K i = b) hb).map X).w a
  simp only [FinDist.map,FinDist.cond,sum_filter,sum_div,FinDist.prob,pair,Prod.mk.injEq]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : K i = b <;> by_cases h1 : X i = a <;> simp [h,h1]

lemma mean (X : Ω → A) :
    (μ.map K).expect (fun b => H (given μ K b) X) = H μ (pair X K) - H μ K := by
  have he : H μ (pair X K) - H μ K = condEntropy (μ.map (pair X K)) := by
    unfold condEntropy
    rw [entropy_map_comp]
    rfl
  rw [he,condEntropy_eq_sum_fiber]
  have hs : ((μ.map (pair X K)).map Prod.snd).supp = (μ.map K).supp := by
    simp only [FinDist.map,image_image]
    rfl
  rw [hs]
  unfold FinDist.expect
  refine sum_congr rfl fun b _ => ?_
  have hw : ((μ.map (pair X K)).map Prod.snd).w b = (μ.map K).w b :=
    FinDist.map_comp_w μ _ _ _
  split
  · next h =>
    rw [fiber_H μ K X b (by rwa [← hw]) h,hw]
  · next h =>
    have hz := le_antisymm (not_lt.mp h) (((μ.map (pair X K)).map Prod.snd).w_nonneg b)
    rw [← hw,hz,zero_mul]

lemma mean_le (X : Ω → A) :
    (μ.map K).expect (fun b => H (given μ K b) X) ≤ H μ X := by
  have h := condEntropy_le_entropy (μ.map (pair X K))
  unfold condEntropy at h
  rw [entropy_map_comp,entropy_map_comp] at h
  rw [mean]
  exact h

lemma reduction (X : Ω → A) (g : B → C) (f : A → C)
    (h : ∀ i ∈ μ.supp, g (K i) = f (X i)) :
    H μ (g ∘ K) + (μ.map K).expect (fun b => H (given μ K b) X) ≤ H μ X := by
  have ht := condEntropy_le_of_map_snd (μ.map (pair X K)) g
  unfold condEntropy at ht
  simp only [entropy_map_comp] at ht
  change H μ (pair X K) - H μ K ≤ H μ (pair X (g ∘ K)) - H μ (g ∘ K) at ht
  rw [pair_recover μ X (g ∘ K) f h] at ht
  rw [mean]
  linarith

end
end Erdos52.Split
end SourceConditioning

/- Erdos52/RareBit.lean -/
section SourceRareBit
/-! A binary entropy estimate with coefficient two. When both bits are
rare the three small cells of the joint table account for all logarithmic
terms. The errors are linear in the two marginal masses. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Rare
noncomputable section

lemma one_cell {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog2 x ≤ -x * Real.logb 2 (x+y) + 2*y := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,negMulLog2_zero]
    linarith
  have hp : 0 < x+y := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hp h)
  rw [Real.log_div hp.ne' h.ne'] at ht
  have hm := mul_le_mul_of_nonneg_left ht hx
  rw [mul_sub x ((x+y)/x),mul_div_cancel₀ _ h.ne'] at hm
  rw [negMulLog2_of_pos h,logb_two_eq,logb_two_eq,← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ log2_pos,add_mul,div_mul_cancel₀ _ log2_pos.ne']
  nlinarith [log_two_gt_half]

lemma merge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    negMulLog2 x + negMulLog2 y ≤ binEntropy (x+y) + 2*(x+y) := by
  have hn := negMulLog2_nonneg (sub_nonneg.mpr hs) (show 1-(x+y) ≤ 1 by linarith)
  have h := one_cell hy hx
  rw [add_comm y x] at h
  have he : negMulLog2 (x+y) = -(x+y)*Real.logb 2 (x+y) := by
    rcases (add_nonneg hx hy).eq_or_lt with he|he
    · rw [← he,negMulLog2_zero]; ring
    · exact negMulLog2_of_pos he
  unfold binEntropy
  linarith [one_cell hx hy]

lemma large_cell {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1) :
    negMulLog2 (1-s) ≤ 2*s := by
  rcases h'.eq_or_lt with he|he
  · simp [he,negMulLog2_zero]
  rw [negMulLog2_of_pos (sub_pos.mpr he),logb_two_eq,← mul_div_assoc,div_le_iff₀ log2_pos]
  nlinarith [neg_one_sub_mul_log_le h h',log_two_gt_half]

def cutoff (ε : ℝ) := (2:ℝ)^(-(8/ε))
def threshold (ε : ℝ) := min (cutoff ε) ((ε * cutoff ε / 3)^2)

lemma cutoff_pos (ε : ℝ) : 0 < cutoff ε := by unfold cutoff; positivity
lemma threshold_pos {ε : ℝ} (he : 0 < ε) : 0 < threshold ε := by
  exact lt_min (cutoff_pos _) (by have := cutoff_pos ε; positivity)

lemma small_gain {u ε : ℝ} (he : 0 < ε) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hs : u ≤ cutoff ε) : 8*u ≤ ε*binEntropy u := by
  rcases hu.eq_or_lt with h|h
  · rw [← h,binEntropy_zero]; simp
  have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) h hs
  unfold cutoff at hh
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hh
  have hc := mul_le_mul_of_nonneg_left hh (mul_nonneg he.le hu)
  have hi : ε*u*(-(8/ε)) = -8*u := by field_simp
  have hp := negMulLog2_nonneg (sub_nonneg.mpr hu1) (sub_le_self 1 hu)
  rw [binEntropy,negMulLog2_of_pos h]
  linarith [mul_nonneg he.le hp]

theorem three_cells {x y z w ε : ℝ} (he : 0 < ε)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h : x+y+z+w = 1) (hu : x+z ≤ cutoff ε) (hv : y+z ≤ cutoff ε) :
    2 * (negMulLog2 x + negMulLog2 y + negMulLog2 z + negMulLog2 w) ≤
      (1+ε)*(binEntropy (x+z) + binEntropy (y+z)) + binEntropy (x+y) := by
  have hb : negMulLog2 w ≤ 2*(x+y+z) := by
    rw [show w = 1-(x+y+z) by linarith]
    exact large_cell (by positivity) (by linarith)
  linarith only [hb, hz, merge hx hy (by linarith),merge hx hz (by linarith),
    merge hy hz (by linarith), small_gain he (add_nonneg hx hz) (by linarith) hu,
    small_gain he (add_nonneg hy hz) (by linarith) hv]

lemma bit (μ : FinDist Bool) : entropy μ = binEntropy (μ.w true) := by
  have h := μ.sum_w_of_superset (subset_univ _)
  simp at h
  have he : μ.w false = 1-μ.w true := by linarith
  rw [entropy_eq_sum_of_superset μ (subset_univ _),Fintype.sum_bool,he,binEntropy]

def parity (p : Bool × Bool) := xor p.1 p.2

lemma bit_true (μ : FinDist (Bool × Bool)) (f : Bool × Bool → Bool) :
    (μ.map f).w true = ∑ p : Bool × Bool, if f p = true then μ.w p else 0 := by
  change μ.prob (fun p => f p = true) = _
  rw [μ.prob_eq_sum_of_superset _ (subset_univ _),sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f i = true <;> simp [h]

lemma large_other {u v ε : ℝ} (he : 0 < ε) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hs : u ≤ threshold ε) (hv : cutoff ε ≤ v) (hv' : cutoff ε ≤ 1-v) :
    binEntropy u ≤ ε * binEntropy v := by
  have ht := cutoff_pos ε
  have hb : cutoff ε ≤ binEntropy v := by
    rcases le_total v (1/2) with h|h
    · linarith [two_mul_le_binEntropy (ht.le.trans hv) h]
    · rw [← binEntropy_symm v]
      linarith [two_mul_le_binEntropy (ht.le.trans hv') (show 1-v ≤ 1/2 by linarith)]
  have hm : u*(1-u) ≤ (ε*cutoff ε/3)^2 :=
    le_trans (by nlinarith : u*(1-u) ≤ u) (hs.trans (min_le_right _ _))
  have hk := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_sq (by positivity)] at hk
  linarith [binEntropy_le_three_sqrt hu hu',mul_le_mul_of_nonneg_left hb he.le]

theorem binary {ε : ℝ} (he : 0 < ε) (μ : FinDist (Bool × Bool))
    (hs : (μ.map Prod.fst).w true ≤ threshold ε) :
    2*entropy μ ≤ (1+ε)*(entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd)) +
      entropy (μ.map parity) := by
  let u := (μ.map Prod.fst).w true
  let v := (μ.map Prod.snd).w true
  by_cases hh : cutoff ε ≤ v ∧ cutoff ε ≤ 1-v
  · have hsmall : entropy (μ.map Prod.fst) ≤ ε * entropy (μ.map Prod.snd) := by
      rw [bit,bit]
      exact large_other he ((μ.map Prod.fst).w_nonneg _) ((μ.map Prod.fst).w_le_one _)
        hs hh.1 hh.2
    let g := fun p : Bool × Bool => (p.1,parity p)
    have hi : Function.Injective g := by decide
    have hl := entropy_le_add_marginals (μ.map g)
    rw [entropy_map_of_injective μ hi,entropy_map_comp,entropy_map_comp] at hl
    change entropy μ ≤ entropy (μ.map Prod.fst) + entropy (μ.map parity) at hl
    linarith [entropy_le_add_marginals μ,mul_nonneg he.le (entropy_nonneg (μ.map Prod.fst))]
  let x := μ.w (true,false)
  let y := μ.w (false,true)
  let z := μ.w (true,true)
  let w := μ.w (false,false)
  have hx : 0 ≤ x := μ.w_nonneg _
  have hy : 0 ≤ y := μ.w_nonneg _
  have hz : 0 ≤ z := μ.w_nonneg _
  have hw : 0 ≤ w := μ.w_nonneg _
  have hu : u = x+z := by
    unfold u x z; rw [bit_true]; simp [Fintype.sum_prod_type,add_comm]
  have hv : v = y+z := by
    unfold v y z; rw [bit_true]; simp [Fintype.sum_prod_type,add_comm]
  have ht : (μ.map parity).w true = x+y := by
    unfold x y; rw [bit_true]; simp [Fintype.sum_prod_type,parity]
  have hsum : x+y+z+w = 1 := by
    have ht := μ.sum_w_of_superset (subset_univ _)
    rw [Fintype.sum_prod_type] at ht
    simp only [Fintype.sum_bool] at ht
    unfold x y z w
    linarith
  have hj : entropy μ = negMulLog2 x + negMulLog2 y + negMulLog2 z + negMulLog2 w := by
    rw [entropy_eq_sum_of_superset μ (subset_univ _),Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,x,y,z,w]
    ring
  have hu' : x+z ≤ cutoff ε := hu ▸ (show u ≤ cutoff ε from hs.trans (min_le_left _ _))
  rw [hj,bit,bit,bit,ht]
  change _ ≤ (1+ε)*(binEntropy u + binEntropy v) + _
  rw [hu,hv]
  rcases lt_or_ge v (cutoff ε) with h|h
  · exact three_cells he hx hy hz hw hsum hu' (hv ▸ h.le)
  · have h' : 1-v < cutoff ε := not_le.mp (fun h0 => hh ⟨h,h0⟩)
    have hf := three_cells he hz hw hx hy (by linarith)
      (by rwa [add_comm]) (by linarith)
    rw [add_comm z x,show w+x = 1-(y+z) by linarith,binEntropy_symm,
      show z+w = 1-(x+y) by linarith,binEntropy_symm] at hf
    linarith

end
end Erdos52.Rare
end SourceRareBit

/- Erdos52/EntropySplit.lean -/
section SourceEntropySplit
/-! The defect in the coefficient-two entropy inequality is subadditive
under a split visible in both inputs and in the product. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Split
noncomputable section

variable {Ω A B C D U V W : Type}

def cost (ε : ℝ) (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) (P : Ω → C) : ℝ :=
  2*H μ (pair X Y) - (1+ε)*(H μ X + H μ Y) - H μ P

lemma expect_sub (μ : FinDist Ω) (f g : Ω → ℝ) :
    μ.expect (fun i => f i - g i) = μ.expect f - μ.expect g := by
  simp [FinDist.expect,mul_sub,sum_sub_distrib]

variable {ε : ℝ} (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) (P : Ω → C)

lemma determined (Z : Ω → U)
    (h : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, Z i = Z j → X i = X j) : H μ X ≤ H μ Z := by
  obtain ⟨i,_⟩ := μ.supp_nonempty
  let g := fun u => if hx : ∃ i ∈ μ.supp, Z i = u then X (Classical.choose hx) else X i
  apply project μ X Z g
  intro j hj
  have he : ∃ i ∈ μ.supp, Z i = Z j := ⟨j,hj,rfl⟩
  rw [show g (Z j) = X (Classical.choose he) by simp [g,he]]
  exact h _ hj _ (Classical.choose_spec he).1 (Classical.choose_spec he).2.symm

lemma convert_cost (he : 0 ≤ ε) (X' : Ω → U) (Y' : Ω → V) (P' : Ω → W)
    (hx : H μ X' ≤ H μ X) (hy : H μ Y' ≤ H μ Y) (hp : H μ P' ≤ H μ P)
    (hj : H μ (pair X Y) ≤ H μ (pair X' Y')) :
    cost ε μ X Y P ≤ cost ε μ X' Y' P' := by
  unfold cost
  linarith [mul_le_mul_of_nonneg_left (add_le_add hx hy) he]

lemma reindex (he : 0 ≤ ε) (X' : Ω → U) (Y' : Ω → V) (P' : Ω → W)
    (hx : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, X i = X j ↔ X' i = X' j)
    (hy : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, Y i = Y j ↔ Y' i = Y' j)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, P i = P j → P' i = P' j) :
    cost ε μ X Y P ≤ cost ε μ X' Y' P' := by
  refine convert_cost μ X Y P he X' Y' P'
    (determined μ X' X (fun i hi j hj => (hx i hi j hj).mp))
    (determined μ Y' Y (fun i hi j hj => (hy i hi j hj).mp))
    (determined μ P' P hp) ?_
  apply determined
  intro i hi j hj h
  exact Prod.ext ((hx i hi j hj).mpr (Prod.mk.inj h).1) ((hy i hi j hj).mpr (Prod.mk.inj h).2)

lemma joint_le (K : Ω → D) :
    H μ (pair X Y) ≤ H μ K + (μ.map K).expect (fun b => H (given μ K b) (pair X Y)) := by
  rw [mean]
  linarith [pair_left μ (pair X Y) K]

lemma by_event (he : 0 ≤ ε) (K : Ω → D) :
    cost ε μ X Y P ≤ 2*H μ K +
      (μ.map K).expect (fun b => cost ε (given μ K b) X Y P) := by
  have hx := mean_le μ K X
  have hy := mean_le μ K Y
  unfold cost
  rw [expect_sub,expect_sub,FinDist.expect_const_mul,FinDist.expect_const_mul,FinDist.expect_add]
  linarith [joint_le μ X Y K,mean_le μ K P,mul_le_mul_of_nonneg_left (add_le_add hx hy) he]

theorem by_pair (he : 0 ≤ ε) (K : Ω → U × V) (g : U × V → W)
    (fX : A → U) (fY : B → V) (fP : C → W)
    (hx : ∀ i ∈ μ.supp, (K i).1 = fX (X i))
    (hy : ∀ i ∈ μ.supp, (K i).2 = fY (Y i))
    (hp : ∀ i ∈ μ.supp, g (K i) = fP (P i)) :
    cost ε μ X Y P ≤ cost ε μ (Prod.fst ∘ K) (Prod.snd ∘ K) (g ∘ K) +
      (μ.map K).expect (fun b => cost ε (given μ K b) X Y P) := by
  have hu := reduction μ K X Prod.fst fX hx
  have hv := reduction μ K Y Prod.snd fY hy
  have hw := reduction μ K P g fP hp
  unfold cost
  rw [expect_sub,expect_sub,FinDist.expect_const_mul,FinDist.expect_const_mul,FinDist.expect_add]
  rw [show pair (Prod.fst ∘ K) (Prod.snd ∘ K) = K from rfl]
  linarith [joint_le μ X Y K, mul_le_mul_of_nonneg_left (add_le_add hu hv) he]

lemma bit_cost (he : 0 < ε) (K : Ω → Bool × Bool)
    (h : (μ.map (Prod.fst ∘ K)).w true ≤ Rare.threshold ε) :
    cost ε μ (Prod.fst ∘ K) (Prod.snd ∘ K) (Rare.parity ∘ K) ≤ 0 := by
  have hb := Rare.binary he (μ.map K) (by rwa [FinDist.map_comp_w])
  rw [entropy_map_comp,entropy_map_comp,entropy_map_comp] at hb
  unfold cost H
  rw [show pair (Prod.fst ∘ K) (Prod.snd ∘ K) = K from rfl]
  linarith

end
end Erdos52.Split
end SourceEntropySplit

/- Erdos52/Events.lean -/
section SourceEvents
/-! Small finite-probability tools for the induction on the input support. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Split

variable {Ω A : Type} (μ : FinDist Ω) {P Q : Ω → Prop}

lemma prob_mono (h : ∀ i ∈ μ.supp, P i → Q i) : μ.prob P ≤ μ.prob Q := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,h i hi hp⟩
  · exact fun i _ _ => μ.w_nonneg i

lemma prob_full (h : ∀ i ∈ μ.supp, P i) : μ.prob P = 1 := by
  rw [FinDist.prob,filter_eq_self.mpr h,μ.sum_w]

lemma support_witness (h : 0 < μ.prob P) : ∃ i ∈ μ.supp, P i := by
  by_contra! hh
  have he : μ.supp.filter P = ∅ := filter_eq_empty_iff.mpr hh
  simp [FinDist.prob,he] at h

lemma prob_sum (P : Ω → Prop) :
    μ.prob P = ∑ i ∈ μ.supp, if P i then μ.w i else 0 := sum_filter _ _

lemma prob_or (P Q : Ω → Prop) :
    μ.prob (fun i => P i ∨ Q i) ≤ μ.prob P + μ.prob Q := by
  rw [prob_sum,prob_sum,prob_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [hp,hq,μ.w_nonneg]

theorem pigeon {s : Finset A} {p : ℝ} (hp : 0 < p) (h : p ≤ μ.prob P)
    (R : A → Ω → Prop) (hc : ∀ i ∈ μ.supp, P i → ∃ a ∈ s, R a i) :
    ∃ a ∈ s, p ≤ (s.card:ℝ) * μ.prob (R a) := by
  obtain ⟨i,hi,hh⟩ := support_witness μ (hp.trans_le h)
  obtain ⟨a,ha,_⟩ := hc i hi hh
  obtain ⟨b,hb,hmax⟩ := s.exists_max_image (fun b => μ.prob (R b)) ⟨a,ha⟩
  refine ⟨b,hb,?_⟩
  have hsum : μ.prob P ≤ ∑ a ∈ s, μ.prob (R a) := by
    simp only [prob_sum]
    rw [sum_comm (s := s)]
    apply sum_le_sum
    intro i hi
    have hn (a : A) (_ha : a ∈ s) : 0 ≤ if R a i then μ.w i else 0 := by
      split <;> [exact μ.w_nonneg _;exact le_rfl]
    split
    · next hpi =>
      obtain ⟨a,ha,hr⟩ := hc i hi hpi
      have hl := single_le_sum hn ha
      rwa [ite_eq_left hr] at hl
    · exact sum_nonneg hn
  exact (h.trans hsum).trans (by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := s) hmax)

lemma card_given_lt (K : Ω → A) {b : A} (hb : 0 < (μ.map K).w b)
    (h : ∃ i ∈ μ.supp, K i ≠ b) :
    (given μ K b).supp.card < μ.supp.card := by
  obtain ⟨i,hi,hn⟩ := h
  apply card_lt_card
  refine ⟨fun j hj => ((given_mem μ K hb).mp hj).1,fun he => ?_⟩
  exact hn ((given_mem μ K hb).mp (he hi)).2

lemma binary_mean (f : Bool → ℝ) (K : Ω → Bool) :
    (μ.map K).expect f = (μ.map K).w true * f true + (μ.map K).w false * f false := by
  have h : (μ.map K).expect f = ∑ b, (μ.map K).w b * f b := by
    exact sum_subset (subset_univ _) (by
      intro b _ hb
      rw [(μ.map K).w_zero_of_not_mem _ hb,zero_mul])
  rw [h,Fintype.sum_bool]

/-- The expensive event has mass at least p. The complement carries the
full induction constant, so a gap of 2/p absorbs the event indicator. -/
lemma pay_event {A B C : Type} {ε L M p : ℝ} (he : 0 ≤ ε)
    (X : Ω → A) (Y : Ω → B) (P : Ω → C) (K : Ω → Bool)
    (hp : 0 < p) (ht : p ≤ (μ.map K).w true) (hgap : 2/p + L ≤ M)
    (good : cost ε (given μ K true) X Y P ≤ L)
    (rest : 0 < (μ.map K).w false → cost ε (given μ K false) X Y P ≤ M) :
    cost ε μ X Y P ≤ M := by
  apply (by_event μ X Y P he K).trans
  rw [binary_mean]
  have h1 : H μ K ≤ 1 := by
    rw [H,Rare.bit]
    exact binEntropy_le_one ((μ.map K).w_nonneg _) ((μ.map K).w_le_one _)
  have h2 := (μ.map K).sum_w_of_superset (subset_univ _)
  rw [Fintype.sum_bool] at h2
  have h3 : (μ.map K).w false * cost ε (given μ K false) X Y P ≤ (μ.map K).w false * M := by
    rcases ((μ.map K).w_nonneg false).eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (rest h) h.le
  have h4 := mul_le_mul_of_nonneg_left good ((μ.map K).w_nonneg true)
  have h5 := (div_le_iff₀ hp).mp (show 2/p ≤ M-L by linarith)
  have h6 : 0 ≤ M-L := (by positivity : 0 ≤ 2/p).trans (by linarith)
  linarith [mul_le_mul_of_nonneg_left ht h6,congrArg (fun x => x*M) h2]

end Erdos52.Split
end SourceEvents

/- Erdos52/TwoColors.lean -/
section SourceTwoColors
/-! A two-color core by maximizing the number of vertices minus a cost
for each occupied class. Loops are counted. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Path

def Dense (S : Finset ℚ) (f : ℚ → ℚ) (d : ℝ) : Prop :=
  ∀ x ∈ S, d ≤ ((S.filter fun y => f y = f x).card : ℝ)

noncomputable def score (S : Finset ℚ) (f g : ℚ → ℚ) (d : ℝ) :=
  (S.card:ℝ) - d * ((S.image f).card + ((S.image g).card:ℝ))

variable {V S : Finset ℚ} {d : ℝ} {f g : ℚ → ℚ}

lemma dense_of_max (hd : 0 ≤ d)
    (hm : ∀ T ⊆ S, score T f g d ≤ score S f g d) : Dense S f d := by
  intro x hx
  let T := S.filter fun y => ¬ f y = f x
  have ht : T ⊆ S := filter_subset _ _
  have ht' : T.image f ⊆ (S.image f).erase (f x) := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    exact mem_erase.mpr ⟨(mem_filter.mp hy).2,mem_image_of_mem f (ht hy)⟩
  have h1 : ((T.image f).card:ℝ)+1 ≤ (S.image f).card := by
    exact_mod_cast (Nat.add_le_add_right (card_le_card ht') 1).trans_eq
      (card_erase_add_one (mem_image_of_mem f hx))
  have h2 : ((T.image g).card:ℝ) ≤ (S.image g).card :=
    Nat.cast_le.mpr (card_le_card (image_mono g ht))
  have hsum : ((S.filter fun y => f y = f x).card:ℝ) + T.card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun y => f y = f x)
  have he := hm T ht
  unfold score at he
  linarith [mul_le_mul_of_nonneg_left h1 hd, mul_le_mul_of_nonneg_left h2 hd]

theorem two_color_core (hd : 0 ≤ d) (h : 0 < score V f g d) :
    ∃ S ⊆ V, S.Nonempty ∧ Dense S f d ∧ Dense S g d := by
  obtain ⟨S,hS,hm⟩ := V.powerset.exists_max_image (fun T => score T f g d)
    ⟨V,mem_powerset.mpr Subset.rfl⟩
  have hs := mem_powerset.mp hS
  have hm' : ∀ T ⊆ S, score T f g d ≤ score S f g d :=
    fun T ht => hm T (mem_powerset.mpr (ht.trans hs))
  refine ⟨S,hs,?_,dense_of_max hd hm',dense_of_max (g := f) hd ?_⟩
  · have hp := h.trans_le (hm V (mem_powerset.mpr Subset.rfl))
    by_contra h0
    simp [not_nonempty_iff_eq_empty.mp h0, score] at hp
  · intro T ht
    simpa only [score,add_comm] using hm' T ht

end Erdos52.Path
end SourceTwoColors

/- Erdos52/Subsums.lean -/
section SourceSubsums
/-! Nondegeneracy for a telescoping path. The distinguished final term
is the residual, so it requires no exclusions of its own. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Path

variable {k : ℕ}

abbrev Vec (k : ℕ) := Fin k → ℚ
def push (x : ℚ) (u : Vec k) : Vec (k+1) := Fin.cons x u
@[simp] lemma push_zero (x : ℚ) (u : Vec k) : push x u 0 = x := by simp [push]
@[simp] lemma push_succ (x : ℚ) (u : Vec k) (i : Fin k) :
    push x u i.succ = u i := by simp [push]
@[simp] lemma tail_push (x : ℚ) (u : Vec k) : Fin.tail (push x u) = u := Fin.tail_cons _ _

def dot (a u : Vec k) := ∑ i, a i * u i

@[simp] lemma dot_push (c t : ℚ) (a u : Vec k) :
    dot (push c a) (push t u) = c*t + dot a u := by
  simp [dot,Fin.sum_univ_succ]

def Clean (b : ℚ) (a u : Vec k) : Prop :=
  ∀ I : Finset (Fin k), (∑ i ∈ I, a i*u i) ≠ b ∧
    ((∑ i ∈ I, a i*u i) = 0 → I = ∅)

def forbidden (b : ℚ) (a u : Vec k) : Finset ℚ :=
  let L := univ.powerset.image (fun I : Finset (Fin k) => ∑ i ∈ I, a i * u i)
  (L.image fun x => -x) ∪ (L.image fun x => b-x)

lemma forbidden_card (b : ℚ) (a u : Vec k) :
    (forbidden b a u).card ≤ 2 * 2^k := by
  let L := univ.powerset.image (fun I : Finset (Fin k) => ∑ i ∈ I, a i * u i)
  have hL : L.card ≤ 2^k := card_image_le.trans (by simp)
  exact (card_union_le _ _).trans
    ((Nat.add_le_add (card_image_le.trans hL) (card_image_le.trans hL)).trans_eq (two_mul _).symm)

lemma sum_tail (c t : ℚ) (a u : Vec k) (I : Finset (Fin (k+1))) :
    (∑ i ∈ I, push c a i * push t u i) =
      (if 0 ∈ I then c*t else 0) +
        ∑ i ∈ univ.filter (fun i : Fin k => i.succ ∈ I), a i*u i := by
  have hI : I = univ.filter (fun i => i ∈ I) := by ext; simp
  conv_lhs => rw [hI,sum_filter,Fin.sum_univ_succ]
  simp only [push_zero,push_succ,sum_filter]

variable {b c t : ℚ} {a u : Vec k}

lemma clean_push (h : Clean b a u) (hf : c*t ∉ forbidden b a u) :
    Clean b (push c a) (push t u) := by
  intro I
  let J := univ.filter (fun i : Fin k => i.succ ∈ I)
  have hj := h J
  rw [sum_tail]
  by_cases h0 : 0 ∈ I
  · rw [ite_eq_left h0]
    constructor
    · intro he
      apply hf
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_image.mpr
        ⟨J,mem_powerset.mpr (subset_univ _),rfl⟩, (eq_sub_of_add_eq he).symm⟩)
    · intro he
      exfalso
      apply hf
      exact mem_union_left _ (mem_image.mpr ⟨_,mem_image.mpr
        ⟨J,mem_powerset.mpr (subset_univ _),rfl⟩, (eq_neg_of_add_eq_zero_left he).symm⟩)
  · rw [ite_eq_right h0,zero_add]
    refine ⟨hj.1,fun he => ?_⟩
    have hJ := hj.2 he
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    cases i using Fin.cases with
    | zero => exact h0 hi
    | succ i =>
      have hm : i ∈ J := mem_filter.mpr ⟨mem_univ _,hi⟩
      simp [hJ] at hm

lemma residual (h : Clean b a u) (he : c*t + dot a u = b) :
    ∀ I : Finset (Fin (k+1)), I.Nonempty → (∑ i ∈ I, push c a i * push t u i) ≠ 0 := by
  intro I hI hz
  rw [sum_tail] at hz
  let J := univ.filter (fun i : Fin k => i.succ ∈ I)
  by_cases h0 : 0 ∈ I
  · rw [ite_eq_left h0] at hz
    have hj := sum_add_sum_compl J (fun i => a i * u i)
    apply (h Jᶜ).1
    unfold dot at he
    change c*t + ∑ i ∈ J, a i*u i = 0 at hz
    linarith
  · rw [ite_eq_right h0,zero_add] at hz
    have hJ := (h J).2 hz
    obtain ⟨i,hi⟩ := hI
    cases i using Fin.cases with
    | zero => exact h0 hi
    | succ i =>
      have hm : i ∈ J := mem_filter.mpr ⟨mem_univ _,hi⟩
      simp [hJ] at hm

lemma finish_equation (hb : b ≠ 0) (h : Clean b a u) (he : c*t + dot a u = b) :
    IsNonDegenerate (fun i => push c a i / b) (push t u) := by
  have h1 (i : Fin (k+1)) : push c a i * push t u i ≠ 0 := by
    simpa using residual h he {i} (singleton_nonempty _)
  have hsum (I : Finset (Fin (k+1))) :
      (∑ i ∈ I, push c a i / b * push t u i) = (∑ i ∈ I, push c a i * push t u i) / b := by
    simp only [div_mul_eq_mul_div,sum_div]
  refine ⟨fun i => div_ne_zero (left_ne_zero_of_mul (h1 i)) hb,
    fun i => right_ne_zero_of_mul (h1 i),?_,?_⟩
  · rw [hsum]
    change dot (push c a) (push t u) / b = 1
    rw [dot_push,he,div_self hb]
  · intro I hI _
    rw [hsum]
    exact div_ne_zero (residual h he I hI) hb

end Erdos52.Path
end SourceSubsums

/- Erdos52/Branches.lean -/
section SourceBranches
/-! Count admissible extensions as *different tuples*. Paths with different
tails are disjoint. The two-color core will be used one side at a time. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Path

def tip : (k : ℕ) → Vec k → ℚ
  | 0, _ => 1
  | _+1, u => u 0

def Trail (Γ : ℚ → Prop) : (k : ℕ) → Vec k → Prop
  | 0, _ => True
  | k+1, u => 0 < u 0 ∧ Γ (u 0 / tip k (Fin.tail u)) ∧ Trail Γ k (Fin.tail u)

variable {k : ℕ} {Γ : ℚ → Prop} {a u : Vec k}

lemma tip_pos (h : Trail Γ k u) : 0 < tip k u := by
  cases k with
  | zero => simp [tip]
  | succ k => exact h.1

@[simp] lemma trail_push {t : ℚ} :
    Trail Γ (k+1) (push t u) ↔ 0 < t ∧ Γ (t / tip k u) ∧ Trail Γ k u := by
  rw [Trail,push_zero,tail_push]

variable {S : Finset ℚ} {X Y : ℚ → ℚ} {d : ℝ} {b c : ℚ}

structure Side (S : Finset ℚ) (X : ℚ → ℚ) (Γ : ℚ → Prop) (d : ℝ) : Prop where
  pos : ∀ v ∈ S, 0 < X v
  inj : Function.Injective X
  large : ∀ v ∈ S, d ≤ ((S.filter fun z => Γ (X v / X z)).card:ℝ)

def Prefix (S : Finset ℚ) (X : ℚ → ℚ) (Γ : ℚ → Prop)
    (b : ℚ) (a u : Vec k) : Prop :=
  Trail Γ k u ∧ Clean b a u ∧ ∃ v ∈ S, tip k u * X v + dot a u = b

/-- All possible new leading entries in one extension, except for those
that would create a zero subsum or make a subsum equal to b. -/
lemma choices {m : ℕ} (hX : Side S X Γ (2*d)) (hc : c ≠ 0)
    (hm : k ≤ m) (hd : (2:ℝ)*2^m ≤ d) (hu : Prefix S X Γ b a u) :
    ∃ L : Finset ℚ, d ≤ L.card ∧ ∀ t ∈ L,
      Trail Γ (k+1) (push t u) ∧ Clean b (push c a) (push t u) ∧
      ∃ z ∈ S, t * X z + dot a u = b := by
  obtain ⟨ht,hs,v,hv,he⟩ := hu
  let R := S.filter fun z => Γ (X v / X z)
  let f := fun z => tip k u * X v / X z
  let B := (forbidden b a u).image fun w => w / c
  have htip := tip_pos ht
  have hpos := hX.pos v hv
  have hf : Function.Injective f := by
    intro i j h
    apply hX.inj
    unfold f at h
    rw [div_eq_mul_inv,div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ (mul_pos htip hpos).ne' h)
  refine ⟨R.image f \ B,?_,?_⟩
  · have hB : (B.card:ℝ) ≤ d := by
      have hnat : B.card ≤ 2 * 2^m := card_image_le.trans
        ((forbidden_card b a u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)))
      exact (show (B.card:ℝ) ≤ 2 * 2^m by exact_mod_cast hnat).trans hd
    have hh : ((R.image f).card:ℝ) ≤ (R.image f \ B).card + (B.card:ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := R.image f) (t := B))
    rw [card_image_of_injective _ hf] at hh
    have hl : 2*d ≤ R.card := hX.large v hv
    linarith
  · intro t ht'
    obtain ⟨ht',hn⟩ := mem_sdiff.mp ht'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht'
    obtain ⟨hz,hr⟩ := mem_filter.mp hz
    have hz' := hX.pos z hz
    refine ⟨trail_push.mpr ⟨div_pos (mul_pos htip hpos) hz',?_,ht⟩,
      clean_push hs ?_,z,hz,?_⟩
    · rw [show f z / tip k u = X v / X z by unfold f; field_simp]
      exact hr
    · intro h
      exact hn (mem_image.mpr ⟨_,h,mul_div_cancel_left₀ _ hc⟩)
    · unfold f
      rwa [div_mul_cancel₀ _ hz'.ne']

/-- Multiplication of real lower bounds for dependent choices. -/
lemma grow (F : Finset (Vec k)) (P : Vec (k+1) → Prop)
    (h : ∀ u ∈ F, ∃ L : Finset ℚ, d ≤ L.card ∧ ∀ t ∈ L, P (push t u)) :
    ∃ G : Finset (Vec (k+1)), (F.card:ℝ)*d ≤ G.card ∧ ∀ w ∈ G, P w := by
  choose! L hL hp using h
  let f : (Σ _ : Vec k, ℚ) → Vec (k+1) := fun p => push p.2 p.1
  have hi : Function.Injective f := by
    rintro ⟨u,t⟩ ⟨v,s⟩ he
    change push t u = push s v at he
    have h1 : u = v := by simpa using congrArg Fin.tail he
    have h2 : t = s := by simpa using congrFun he 0
    rw [h1,h2]
  refine ⟨(F.sigma L).image f,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_sigma,Nat.cast_sum]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := F) hL
  · intro w hw
    obtain ⟨⟨u,t⟩,h,rfl⟩ := mem_image.mp hw
    exact hp u (mem_sigma.mp h).1 t (mem_sigma.mp h).2

end Erdos52.Path
end SourceBranches

/- Erdos52/ValuationBox.lean -/
section SourceValuationBox
/-! Pass from overlaps of adjacent ratios to one overlap in valuation
space. The triangular change of coordinates preserves the volume exactly. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Path
noncomputable section

def hit {G : Type} [AddCommGroup G] [DecidableEq G] (B : Finset G) (v : G) : Finset G :=
  B.filter fun x => v + x ∈ B

variable {Z : Finset ℚ} {n k : ℕ} {θ : ℝ}

lemma val_image_card (hp : Positive Z) : (Z.image valVec).card = Z.card :=
  card_image_of_injOn fun x hx y hy h => eq_of_valVec_eq_pos (hp x hx) (hp y hy) h

lemma single_hit (hp : Positive Z) {q : ℚ} (hq : mulOverlap Z n θ q) :
    (n:ℝ)^(-θ)*Z.card ≤ (hit (Z.image valVec) (valVec q)).card := by
  apply hq.2.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun y => valVec (y/q))
  · intro y hy
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    change valVec (q * x / q) ∈ hit (Z.image valVec) (valVec q)
    rw [mul_div_cancel_left₀ _ hq.1.ne']
    exact mem_filter.mpr ⟨mem_image_of_mem _ hx,by
      rw [← valVec_mul hq.1.ne' (hp x hx).ne']
      exact mem_image_of_mem _ hy⟩
  · intro x hx y hy he
    apply (div_left_inj' hq.1.ne').mp
    exact eq_of_valVec_eq_pos (div_pos (hp x (mem_inter.mp hx).1) hq.1)
      (div_pos (hp y (mem_inter.mp hy).1) hq.1) he

abbrev Lattice (k : ℕ) := Fin k → ValGroup

def head : (k : ℕ) → Lattice k → ValGroup
  | 0, _ => 0
  | _+1, v => v 0

def glue (p : ValGroup × Lattice k) : Lattice (k+1) :=
  Fin.cons (p.1 + head k p.2) p.2

theorem glue_inj : Function.Injective (glue (k := k)) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  have huv : u = v := by simpa [glue] using congrArg Fin.tail h
  subst v
  have hxy : x = y := by simpa [glue] using congrFun h 0
  rw [hxy]

def box (Z : Finset ℚ) : (k : ℕ) → Finset (Lattice k)
  | 0 => {0}
  | k+1 => ((Z.image valVec) ×ˢ box Z k).image glue

lemma box_volume (hp : Positive Z) (k : ℕ) : (box Z k).card = Z.card ^ k := by
  induction k with
  | zero => simp [box]
  | succ k ih => rw [box,card_image_of_injective _ glue_inj,card_product,val_image_card hp,ih,pow_succ']

lemma head_add (u v : Lattice k) : head k (u+v) = head k u + head k v := by
  cases k <;> simp [head]

lemma head_val (u : Vec k) : head k (tupleValVec u) = valVec (tip k u) := by
  cases k with
  | zero =>
    have h := valVec_mul (x := 1) (y := 1) one_ne_zero one_ne_zero
    simpa [head,tip] using (show 0 = valVec 1 by
      rw [one_mul] at h
      exact add_left_cancel (by rw [add_zero]; exact h))
  | succ k => rfl

lemma add_glue {t : ℚ} {u : Vec k} (ht : 0 < t) (hu : 0 < tip k u)
    (x : ValGroup) (v : Lattice k) :
    tupleValVec (push t u) + glue (x,v) =
    glue (valVec (t / tip k u) + x, tupleValVec u + v) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [Pi.add_apply,glue,Fin.cons_zero,head_add,head_val,valVec_div ht.ne' hu.ne']
    change valVec t + (x + head k v) = _
    abel
  | succ i => simp [tupleValVec,glue]

theorem box_hit (hp : Positive Z) {u : Vec k} (hu : Trail (mulOverlap Z n θ) k u) :
    ((n:ℝ)^(-θ)*Z.card)^k ≤ (hit (box Z k) (tupleValVec u)).card := by
  induction k with
  | zero =>
    have hv : tupleValVec u = 0 := by funext i; exact Fin.elim0 i
    simp [hit,box,hv]
  | succ k ih =>
    let t := u 0
    let w : Vec k := Fin.tail u
    have he : u = push t w := (Fin.cons_self_tail u).symm
    rw [he] at hu ⊢
    obtain ⟨ht,hq,hw⟩ := trail_push.mp hu
    let A := hit (Z.image valVec) (valVec (t / tip k w))
    let B := hit (box Z k) (tupleValVec w)
    have hsub : (A ×ˢ B).image glue ⊆ hit (box Z (k+1)) (tupleValVec (push t w)) := by
      intro p h
      obtain ⟨⟨x,v⟩,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hv⟩ := mem_product.mp hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      apply mem_filter.mpr
      rw [add_glue ht (tip_pos hw),box]
      exact ⟨mem_image_of_mem glue (mem_product.mpr ⟨hx,hv⟩),
        mem_image_of_mem glue (mem_product.mpr ⟨hx',hv'⟩)⟩
    rw [pow_succ']
    have hsize := card_le_card hsub
    rw [card_image_of_injective _ glue_inj,card_product] at hsize
    apply (mul_le_mul (single_hit hp hq) (ih hw) (pow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)).trans
    exact_mod_cast hsize

end
end Erdos52.Path
end SourceValuationBox

/- Erdos52/IncidenceEntropy.lean -/
section SourceIncidenceEntropy
/-! From correlated multiplicative entropy to a bound on the number of
high-overlap solutions. The law used here is uniform on all incidences.
Its first marginal need not be uniform on the solutions. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Erdos52.Path

def EntropyAt (k : ℕ) (ε C : ℝ) : Prop :=
  ∀ (a : Vec k) (μ : FinDist (Vec k × Lattice k)),
    (∀ u ∈ (μ.map Prod.fst).supp, IsNonDegenerate a u) →
    (1-ε) * (entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd)) -
      2 * mutualInfo μ - C ≤ entropy (μ.map (fun p => tupleValVec p.1 + p.2))

/-- An explicit arithmetic hypothesis. The nondegeneracy requirement
applies to every point in the support, including in the normalized case. -/
def CorrelatedEntropy : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 ≤ C ∧ EntropyAt k ε C

namespace Path
noncomputable section
variable {k : ℕ} {E : Finset (Vec k)} {B : Finset (Lattice k)} {a : Vec k}

def incidences (E : Finset (Vec k)) (B : Finset (Lattice k)) :=
  (E ×ˢ B).filter fun p => tupleValVec p.1 + p.2 ∈ B

lemma incidence_mem {u : Vec k} {v : Lattice k} :
    (u,v) ∈ incidences E B ↔ u ∈ E ∧ v ∈ B ∧ tupleValVec u + v ∈ B := by
  simp [incidences,and_assoc]

lemma incidence_size {t : ℝ} (ht : ∀ u ∈ E, t ≤ (hit B (tupleValVec u)).card) :
    (E.card:ℝ)*t ≤ (incidences E B).card := by
  have he : (incidences E B).card = ∑ u ∈ E, ((incidences E B).filter fun p => p.1 = u).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (by
      rintro ⟨u,v⟩ h
      exact (incidence_mem.mp h).1)
  rw [he,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun u hu => (ht u hu).trans (Nat.cast_le.mpr ?_)
  apply card_le_card_of_injOn (fun v => (u,v))
  · intro v hv
    exact mem_filter.mpr ⟨incidence_mem.mpr ⟨hu,mem_filter.mp hv⟩,rfl⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2

lemma in_support {α β : Type} (μ : FinDist α) (f : α → β) (y : β)
    (hy : y ∈ (μ.map f).supp) : ∃ x ∈ μ.supp, f x = y := mem_image.mp hy

lemma uniform_map_bound {α β : Type} {F : Finset α} (hF : F.Nonempty)
    (f : α → β) {S : Finset β} (h : ∀ x ∈ F, f x ∈ S) :
    entropy ((FinDist.uniform F hF).map f) ≤ Real.logb 2 (S.card:ℝ) := by
  apply entropy_le_log2_card_of_subset
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact h x hx

/-- The information penalty is paid only on the loss of incidence volume. -/
theorem incidence_entropy {ε C q : ℝ} (hε : 0 ≤ ε)
    (hce : EntropyAt k ε C) (hnd : ∀ u ∈ E, IsNonDegenerate a u)
    (hne : (incidences E B).Nonempty)
    (hsize : Real.logb 2 (E.card:ℝ) + Real.logb 2 (B.card:ℝ) - q ≤
      Real.logb 2 ((incidences E B).card:ℝ)) :
    (1-ε)*Real.logb 2 (E.card:ℝ) ≤ 2*q + ε*Real.logb 2 (B.card:ℝ) + C := by
  let μ := FinDist.uniform (incidences E B) hne
  have h1 : entropy (μ.map Prod.fst) ≤ Real.logb 2 (E.card:ℝ) :=
    uniform_map_bound hne Prod.fst (by rintro ⟨u,v⟩ h; exact (incidence_mem.mp h).1)
  have h2 : entropy (μ.map Prod.snd) ≤ Real.logb 2 (B.card:ℝ) :=
    uniform_map_bound hne Prod.snd (by rintro ⟨u,v⟩ h; exact (incidence_mem.mp h).2.1)
  have h3 : entropy (μ.map (fun p => tupleValVec p.1 + p.2)) ≤ Real.logb 2 (B.card:ℝ) :=
    uniform_map_bound hne _ (by rintro ⟨u,v⟩ h; exact (incidence_mem.mp h).2.2)
  have he := hce a μ (by
    intro u hu
    obtain ⟨⟨x,y⟩,h,rfl⟩ := in_support μ Prod.fst u hu
    exact hnd _ (incidence_mem.mp h).1)
  have hr : entropy μ = Real.logb 2 ((incidences E B).card:ℝ) := entropy_uniform _ _
  unfold mutualInfo at he
  linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hε]

variable {n J : ℕ} {Z : Finset ℚ} {θ ε C : ℝ}

theorem log_record (hn : 1 < (n:ℝ)) (hz : Z.Nonempty) (hp : Positive Z)
    (he : E.Nonempty) (hε : 0 ≤ ε) (hce : EntropyAt k ε C)
    (hu : ∀ u ∈ E, Trail (mulOverlap Z n θ) k u ∧ IsNonDegenerate a u) :
    (1-ε)*Real.logb 2 (E.card:ℝ) ≤ 2*((k:ℝ)*θ*Real.logb 2 n) +
      ε*((k:ℝ)*Real.logb 2 Z.card) + C := by
  have hn0 : (0:ℝ) < n := by linarith
  have hz0 : (0:ℝ) < Z.card := Nat.cast_pos.mpr (card_pos.mpr hz)
  have he0 : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr he)
  have hs := incidence_size (B := box Z k)
    (fun u hu' => box_hit hp (hu u hu').1)
  have h0 : 0 < (E.card:ℝ)*((n:ℝ)^(-θ)*Z.card)^k := by positivity
  have hne := card_pos.mp (Nat.cast_pos.mp (h0.trans_le hs))
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) h0 hs
  rw [Real.logb_mul he0.ne' (by positivity), Real.logb_pow,
    Real.logb_mul (by positivity) hz0.ne',Real.logb_rpow_eq_mul_logb_of_pos hn0] at hl
  have hv : Real.logb 2 ((box Z k).card:ℝ) = (k:ℝ)*Real.logb 2 Z.card := by
    rw [box_volume hp,Nat.cast_pow,Real.logb_pow]
  rw [← hv]
  exact incidence_entropy hε hce (fun u hu' => (hu u hu').2) hne (by rw [hv]; linarith)

end
end Path
end Erdos52
end SourceIncidenceEntropy

/- Erdos52/LinearEntropy.lean -/
section SourceLinearEntropy
/-! Normalized equations, including the condition on *every* nonempty
subsum. Signed rational coordinates are allowed. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path Erdos52.Split
noncomputable section

variable {r : ℕ} {Ω : Type} {ε C : ℝ}

/-- Normalization keeps the nondegenerate locus. -/
def Valid (x : Vec r) : Prop :=
  (∑ i, x i) = 1 ∧ ∀ I : Finset (Fin r), I.Nonempty → (∑ i ∈ I, x i) ≠ 0

lemma Valid.ne {x : Vec r} (h : Valid x) (i : Fin r) : x i ≠ 0 := by
  simpa using h.2 {i} (singleton_nonempty i)

lemma Valid.torus {x : Vec r} (h : Valid x) : InHyperplaneTorus x := ⟨h.ne,h.1⟩

def output (X : Ω → Vec r) (Y : Ω → Lattice r) (i : Ω) :=
  tupleValVec (X i) + Y i

def loss (ε : ℝ) (μ : FinDist Ω) (X : Ω → Vec r) (Y : Ω → Lattice r) :=
  cost ε μ X Y (output X Y)

def Bound (r : ℕ) (ε C : ℝ) : Prop :=
  ∀ (Ω : Type) (μ : FinDist Ω) (X : Ω → Vec r) (Y : Ω → Lattice r),
    (∀ i ∈ μ.supp, Valid (X i)) → loss ε μ X Y ≤ C

lemma normalize {a x : Vec r} (h : IsNonDegenerate a x) :
    Valid (fun j => a j*x j) := by
  refine ⟨h.2.2.1,fun I hI => ?_⟩
  by_cases hu : I = univ
  · rw [hu,h.2.2.1]
    exact one_ne_zero
  · exact h.2.2.2 I hI hu

lemma scale_bound (he : 0 ≤ ε) (h : Bound r ε C) (μ : FinDist Ω)
    (X : Ω → Vec r) (Y : Ω → Lattice r) (a : Vec r)
    (hx : ∀ i ∈ μ.supp, IsNonDegenerate a (X i)) :
    loss ε μ X Y ≤ C := by
  let X' := fun i j => a j * X i j
  have hv (i : Ω) (hi : i ∈ μ.supp) : Valid (X' i) := normalize (hx i hi)
  apply le_trans _ (h Ω μ X' Y hv)
  refine reindex μ X Y (output X Y) he X' Y (output X' Y) ?_ (fun _ _ _ _ => Iff.rfl) ?_
  · intro i hi j _
    constructor
    · intro e; unfold X'; rw [e]
    · intro e; funext k
      exact mul_left_cancel₀ ((hx i hi).1 k) (congrFun e k)
  · intro i hi j hj e
    funext k
    have h' := congrFun e k
    simp only [output,Pi.add_apply,tupleValVec,X'] at h' ⊢
    rw [valVec_mul ((hx i hi).1 k) ((hx i hi).2.1 k),
      valVec_mul ((hx j hj).1 k) ((hx j hj).2.1 k),add_assoc,add_assoc,h']

lemma map_supp {α β : Type} (μ : FinDist α) (f : α → β) {x : α} (h : x ∈ μ.supp) :
    f x ∈ (μ.map f).supp := mem_image_of_mem f h

theorem entropy_of_bound (he : 0 ≤ ε) (h : Bound r ε C) : EntropyAt r ε C := by
  intro a μ hm
  have hnd (p : Vec r × Lattice r) (hp : p ∈ μ.supp) : IsNonDegenerate a p.1 :=
    hm _ (map_supp μ Prod.fst hp)
  have hc := scale_bound he h μ Prod.fst Prod.snd a hnd
  unfold loss cost H at hc
  rw [entropy_map_of_injective μ (show Function.Injective (pair Prod.fst Prod.snd) from
    fun _ _ h => h)] at hc
  unfold mutualInfo
  change 2*entropy μ - (1+ε)*(entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd)) -
    entropy (μ.map (fun p => tupleValVec p.1 + p.2)) ≤ C at hc
  linarith

lemma one_dimensional (he : 0 ≤ ε) : Bound 1 ε 0 := by
  intro Ω μ X Y hx
  have hc (i : Ω) (hi : i ∈ μ.supp) : X i = fun _ => 1 := by
    funext j
    fin_cases j
    simpa using (hx i hi).1
  have hj : H μ (pair X Y) ≤ H μ Y :=
    project μ _ _ (fun y => ((fun _ => 1),y)) (fun i hi => Prod.ext (hc i hi) rfl)
  have hp : H μ Y ≤ H μ (output X Y) := by
    apply project μ _ _ id
    intro i hi
    funext j
    simp [output,hc i hi,tupleValVec,valVec_one]
  have hu : 0 ≤ H μ X := entropy_nonneg _
  have hv : 0 ≤ H μ Y := entropy_nonneg _
  unfold loss cost
  linarith [mul_nonneg he (add_nonneg hu hv)]

end
end Erdos52.Equation
end SourceLinearEntropy

/- Erdos52/MinimalRelation.lean -/
section SourceMinimalRelation
/-! An extra homogeneous relation on the support gives a fixed minimal
vanishing block on a positive fraction of the law. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path Erdos52.Split
noncomputable section

variable {Ω : Type} {r : ℕ} {a x : Vec r} {I : Finset (Fin r)} {j : Fin r}

structure Minimal (a x : Vec r) (I : Finset (Fin r)) : Prop where
  nonempty : I.Nonempty
  nz : ∀ i ∈ I, a i ≠ 0
  vanishes : (∑ i ∈ I, a i*x i) = 0
  proper : ∀ J ⊆ I, J.Nonempty → J ≠ I → (∑ i ∈ J, a i*x i) ≠ 0

lemma minimal_exists (ha : a ≠ 0) (h : dot a x = 0) :
    ∃ I ∈ (univ : Finset (Fin r)).powerset, Minimal a x I := by
  let S := univ.filter fun i => a i ≠ 0
  have hs : S.Nonempty := by
    by_contra he
    apply ha
    ext i
    by_contra hn
    exact he ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  have hz : (∑ i ∈ S, a i*x i) = 0 := by
    refine (sum_subset (subset_univ S) ?_).trans h
    intro i _ hi
    have hh : a i = 0 := by
      by_contra hn
      exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
    simp [hh]
  let F := S.powerset.filter fun T => T.Nonempty ∧ ∑ i ∈ T, a i*x i = 0
  have hS : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs,hz⟩
  obtain ⟨I,hI,hm⟩ := F.exists_min_image card ⟨S,hS⟩
  obtain ⟨hi,hne,he⟩ := mem_filter.mp hI
  have hu := mem_powerset.mp hi
  refine ⟨I,mem_powerset.mpr (subset_univ _),hne,
    fun i h => (mem_filter.mp (hu h)).2,he,?_⟩
  intro T ht hn hne' hz'
  have hc := hm T (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hu),hn,hz'⟩)
  exact hne' (eq_of_subset_of_card_le ht hc)

lemma Minimal.erase_sum (h : Minimal a x I) (hj : j ∈ I) :
    (∑ i ∈ I.erase j, a i*x i) = -(a j*x j) := by
  have he := sum_erase_add _ (fun i => a i*x i) hj
  linarith [h.vanishes]

lemma Minimal.erase_ne (h : Minimal a x I) (hv : Valid x) (hj : j ∈ I) :
    (I.erase j).Nonempty := by
  by_contra hh
  have hs := h.erase_sum hj
  rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at hs
  exact (neg_ne_zero.mpr (mul_ne_zero (h.nz j hj) (hv.ne j))) hs.symm

theorem event_block {b : ℝ} (hb : 0 < b) (μ : FinDist Ω) (X : Ω → Vec r)
    (ha : a ≠ 0) (h : b ≤ μ.prob (fun i => dot a (X i) = 0)) :
    ∃ I : Finset (Fin r), b/(2:ℝ)^r ≤ μ.prob (fun i => Minimal a (X i) I) := by
  obtain ⟨I,_,hh⟩ := pigeon μ (s := (univ : Finset (Fin r)).powerset)
    hb h (fun I i => Minimal a (X i) I) (fun _ _ hv => minimal_exists ha hv)
  refine ⟨I,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  simpa using hh

/-- Enumerating a coordinate set without building an order into the argument. -/
def idx (A : Finset (Fin r)) (t : Fin A.card) : Fin r := (A.equivFin.symm t).val

lemma idx_inj (A : Finset (Fin r)) : Function.Injective (idx A) :=
  fun _ _ he => A.equivFin.symm.injective (Subtype.ext he)

lemma idx_mem (A : Finset (Fin r)) (t : Fin A.card) : idx A t ∈ A :=
  (A.equivFin.symm t).property

lemma idx_surj (A : Finset (Fin r)) {j : Fin r} (hj : j ∈ A) :
    ∃ t, idx A t = j := by
  refine ⟨A.equivFin ⟨j,hj⟩,?_⟩
  simp [idx]

lemma idx_sum (A : Finset (Fin r)) (f : Fin r → ℚ) :
    (∑ t, f (idx A t)) = ∑ i ∈ A, f i :=
  sum_bij (fun t _ => idx A t) (fun _ _ => idx_mem A _) (fun _ _ _ _ h => idx_inj A h)
    (fun _ hi => by obtain ⟨t,ht⟩ := idx_surj A hi; exact ⟨t,mem_univ _,ht⟩)
    (fun _ _ => rfl)

end
end Erdos52.Equation
end SourceMinimalRelation

/- Erdos52/EquationBlocks.lean -/
section SourceEquationBlocks
/-! Two strictly smaller equations. The first has the ratios inside
the chosen block. Its value fixes the coefficients of the second. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path
noncomputable section

variable {r : ℕ} {a x : Vec r} {I A : Finset (Fin r)} {j : Fin r}

def ratios (A : Finset (Fin r)) (j : Fin r) (x : Vec r) : Vec A.card :=
  fun t => x (idx A t) / x j

def differences (A : Finset (Fin r)) (j : Fin r) (y : Lattice r) : Lattice A.card :=
  fun t => y (idx A t) - y j

def restrictTo {α : Type} (B : Finset (Fin r)) (x : Fin r → α) (t : Fin B.card) :=
  x (idx B t)

lemma from_sums (he : (∑ i, a i * x i) = 1)
    (hs : ∀ J : Finset (Fin r), J.Nonempty → (∑ i ∈ J, a i * x i) ≠ 0) :
    IsNonDegenerate a x := by
  have hn (i : Fin r) : a i*x i ≠ 0 := by simpa using hs {i} (singleton_nonempty i)
  exact ⟨fun i => left_ne_zero_of_mul (hn i),fun i => right_ne_zero_of_mul (hn i),
    he,fun J hJ _ => hs J hJ⟩

lemma from_subset (A : Finset (Fin r)) (a x : Vec r)
    (h : (∑ i ∈ A, a i*x i) = 1)
    (hs : ∀ J ⊆ A, J.Nonempty → (∑ i ∈ J, a i*x i) ≠ 0) :
    IsNonDegenerate (restrictTo A a) (restrictTo A x) := by
  apply from_sums
  · exact (idx_sum A (fun i => a i*x i)).trans h
  · intro J hJ
    have hsub : J.image (idx A) ⊆ A := by
      intro i hi
      obtain ⟨t,_,rfl⟩ := mem_image.mp hi
      exact idx_mem _ _
    have hn := hs _ hsub (hJ.image _)
    rw [sum_image (idx_inj A).injOn] at hn
    exact hn

def firstCoeff (A : Finset (Fin r)) (j : Fin r) (a : Vec r) : Vec A.card :=
  restrictTo A (fun i => a i / (-a j))

lemma first_eq (hm : Minimal a x I) (hx : Valid x) (hj : j ∈ I) :
    IsNonDegenerate (firstCoeff (I.erase j) j a) (ratios (I.erase j) j x) := by
  let d := -(a j * x j)
  have hd : d ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (hm.nz j hj) (hx.ne j))
  have he (S : Finset (Fin r)) : (∑ i ∈ S, a i / (-a j) * (x i / x j)) =
      (∑ i ∈ S, a i*x i) / d := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [div_mul_div_comm,neg_mul]
  apply from_subset (I.erase j) (fun i => a i / (-a j)) (fun i => x i / x j)
  · rw [he,hm.erase_sum hj]
    exact div_self hd
  · intro J hJ hne
    rw [he]
    apply div_ne_zero _ hd
    apply hm.proper J (hJ.trans (erase_subset _ _)) hne
    intro heq
    exact notMem_erase j I (hJ (heq ▸ hj))

def coeff (j : Fin r) {k : ℕ} (s : Vec k) (i : Fin r) : ℚ :=
  if i = j then 1 + ∑ t, s t else 1

lemma block_sum (hx : Valid x)
    (B : Finset (Fin r)) (hs : B ⊆ Aᶜ) :
    (∑ i ∈ B, coeff j (ratios A j x) i * x i) =
      ∑ i ∈ (if j ∈ B then B ∪ A else B), x i := by
  have hx' : (∑ t, ratios A j x t)*x j = ∑ i ∈ A, x i := by
    unfold ratios
    rw [← sum_div,div_mul_cancel₀ _ (hx.ne j),idx_sum A x]
  have hp (i : Fin r) :
      coeff j (ratios A j x) i * x i = x i + if j = i then (∑ t, ratios A j x t)*x j else 0 := by
    by_cases h : i = j
    · subst i; simp [coeff,add_mul]
    · simp [coeff,h,Ne.symm h]
  simp_rw [hp]
  rw [sum_add_distrib,sum_ite_eq,hx']
  by_cases h : j ∈ B
  · have hd : Disjoint B A := disjoint_left.mpr (fun _ hi => mem_compl.mp (hs hi))
    rw [ite_eq_left h,ite_eq_left h,sum_union hd]
  · simp [h]

def secondCoeff (A : Finset (Fin r)) (j : Fin r) (s : Vec A.card) : Vec (Aᶜ.card) :=
  restrictTo Aᶜ (coeff j s)

lemma second_eq (hj : j ∉ A) (hx : Valid x) :
    IsNonDegenerate (secondCoeff A j (ratios A j x)) (restrictTo Aᶜ x) := by
  apply from_subset Aᶜ (coeff j (ratios A j x)) x
  · rw [block_sum hx _ Subset.rfl,ite_eq_left (mem_compl.mpr hj),show Aᶜ ∪ A = univ by ext i; simp only [mem_union,mem_compl,mem_univ,iff_true]; exact or_iff_not_imp_left.mpr not_not.mp]
    exact hx.1
  · intro B hs hb
    rw [block_sum hx B hs]
    apply hx.2
    split
    · exact hb.mono subset_union_left
    · exact hb

lemma prod_ratios (A : Finset (Fin r)) (j : Fin r) (hx : Valid x) (y : Lattice r) :
    tupleValVec (ratios A j x) + differences A j y =
    differences A j (tupleValVec x + y) := by
  funext t
  simp only [Pi.add_apply,tupleValVec,ratios,differences,valVec_div (hx.ne _) (hx.ne j)]
  abel

lemma undo_ratios {α : Type} (F : α → α → α) {u v : Fin r → α} (hj : j ∉ A)
    (h : ∀ i ∈ A, F (u i) (u j) = F (v i) (v j))
    (hi : Function.Injective (fun z => F z (u j)))
    (hrest : restrictTo Aᶜ u = restrictTo Aᶜ v) : u = v := by
  have he (i : Fin r) (hI : i ∉ A) : u i = v i := by
    obtain ⟨t,rfl⟩ := idx_surj Aᶜ (mem_compl.mpr hI)
    exact congrFun hrest t
  funext i
  by_cases hI : i ∈ A
  · apply hi
    simpa only [he j hj] using h i hI
  · exact he i hI

end
end Erdos52.Equation
end SourceEquationBlocks

/- Erdos52/ValuationBit.lean -/
section SourceValuationBit
/-! A bit of an integer translate readable from the sum, without a
positivity assumption on either summand. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Rare

def digit (k : ℕ) (z : ℤ) : Bool := decide ((z / 2^k) % 2 = 1)

lemma digit_add {k : ℕ} {x : ℤ} (hx : (2:ℤ)^k ∣ x) (y : ℤ) :
    xor (digit k x) (digit k y) = digit k (x + y) := by
  obtain ⟨q,rfl⟩ := hx
  have hn : (2:ℤ)^k ≠ 0 := by positivity
  unfold digit
  rw [Int.mul_ediv_cancel_left q hn,add_comm,Int.add_mul_ediv_left _ _ hn,
    Int.add_emod]
  rcases Int.emod_two_eq_zero_or_one q with h|h <;>
    rcases Int.emod_two_eq_zero_or_one (y / (2:ℤ)^k) with h'|h' <;> simp [h,h']

lemma lowest {Ω : Type} (S : Finset Ω) (x : Ω → ℤ) (h : ∃ i ∈ S, x i ≠ 0) :
    ∃ k : ℕ, (∀ i ∈ S, (2:ℤ)^k ∣ x i) ∧ ∃ i ∈ S, digit k (x i) = true := by
  have he : ∃ k : ℕ, ∃ i ∈ S, ¬ (2:ℤ)^(k+1) ∣ x i := by
    obtain ⟨i,hi,hx⟩ := h
    refine ⟨(x i).natAbs,i,hi,fun hd => ?_⟩
    have hdiv : (2:ℕ)^((x i).natAbs+1) ∣ (x i).natAbs := by
      rw [← Int.natCast_dvd]
      exact_mod_cast hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hdiv
    exact (not_le.mpr (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)))) hle
  let k := Nat.find he
  have hall (i : Ω) (hi : i ∈ S) : (2:ℤ)^k ∣ x i := by
    by_cases hk : k = 0
    · simp [hk]
    by_contra hn
    exact Nat.find_min he (show k-1 < k by omega)
      ⟨i,hi,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
  obtain ⟨i,hi,hn⟩ := Nat.find_spec he
  refine ⟨k,hall,i,hi,?_⟩
  obtain ⟨q,hq⟩ := hall i hi
  have hodd : q % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one q with hq'|hq'
    · obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero hq'
      apply False.elim
      apply hn
      change (2:ℤ)^(k+1) ∣ x i
      exact ⟨z,by rw [hq,hz,pow_succ,mul_assoc]⟩
    · exact hq'
  unfold digit
  rw [hq,Int.mul_ediv_cancel_left q (by positivity),hodd]
  decide

end Erdos52.Rare
end SourceValuationBit

/- Erdos52/RarePrime.lean -/
section SourceRarePrime
/-! Rare prime step. At a split only the number of support points needs
to decrease. Even zero weights included in the declared support are safe. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path Erdos52.Split
noncomputable section

variable {Ω : Type} {r : ℕ} {ε C : ℝ} (μ : FinDist Ω)
    (X : Ω → Vec r) (Y : Ω → Lattice r)

def lower (ε C : ℝ) : Prop :=
  ∀ ν : FinDist Ω, ν.supp ⊆ μ.supp → ν.supp.card < μ.supp.card →
    loss ε ν X Y ≤ C

def primes := μ.supp.biUnion fun i => primeSupp (X i)

lemma prime_iff {x : Vec r} {p : ℕ} :
    p ∈ primeSupp x ↔ ∃ j, tupleValVec x j p ≠ 0 := by
  simp [primeSupp,tupleValVec,Finsupp.mem_support_iff]

lemma rare_prime (he : 0 < ε) (ih : lower μ X Y ε C)
    {p : ℕ} (hp : p ∈ primes μ X)
    (hr : μ.prob (fun i => p ∈ primeSupp (X i)) ≤ Rare.threshold ε)
    (hr' : μ.prob (fun i => p ∈ primeSupp (X i)) < 1) :
    loss ε μ X Y ≤ C := by
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hp
  obtain ⟨j,hj⟩ := prime_iff.mp hh
  let x := fun i => tupleValVec (X i) j p
  obtain ⟨k,hk,i₁,hi₁,h1⟩ := Rare.lowest μ.supp x ⟨i,hi,hj⟩
  let f := fun v : Vec r => Rare.digit k (tupleValVec v j p)
  let g := fun v : Lattice r => Rare.digit k (v j p)
  let K := fun i => (f (X i),g (Y i))
  have hbit (i : Ω) : (K i).1 = true → p ∈ primeSupp (X i) := by
    intro hs
    apply prime_iff.mpr
    refine ⟨j,fun hz => ?_⟩
    simp [K,f,hz,Rare.digit] at hs
  have hsmall : (μ.map (Prod.fst ∘ K)).w true ≤ Rare.threshold ε := by
    change μ.prob (fun i => (K i).1 = true) ≤ _
    exact (prob_mono μ (fun i _ => hbit i)).trans hr
  have hstep := by_pair μ X Y (output X Y) he.le K Rare.parity f g g
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i hi => Rare.digit_add (hk i hi) (Y i j p))
  apply hstep.trans
  apply add_le_of_nonpos_of_le (bit_cost μ he K hsmall)
  apply avg_le
  intro b hb
  apply ih
  · exact fun _ h => ((given_mem μ K hb).mp h).1
  · apply card_given_lt μ K hb
    by_contra! h
    apply (ne_of_lt hr')
    apply prob_full
    intro v hv
    apply hbit
    rw [h v hv,← h i₁ hi₁]
    exact h1

end
end Erdos52.Equation
end SourceRarePrime

/- Erdos52/CommonWeight.lean -/
section SourceCommonWeight
/-! In the absence of a rare prime the expected support weight is large.
A direct average gives the high subset needed by the arithmetic covering
hypothesis. No choice of a height quantile is needed. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path Erdos52.Split
noncomputable section

variable {Ω : Type} {r : ℕ} {δ : ℝ} (μ : FinDist Ω) (X : Ω → Vec r)

lemma prime_sub {i : Ω} (hi : i ∈ μ.supp) : primeSupp (X i) ⊆ primes μ X :=
  fun _ hp => mem_biUnion.mpr ⟨i,hi,hp⟩

lemma log_nonneg {p : ℕ} (hp : p ∈ primes μ X) : 0 ≤ Real.logb 2 (p:ℝ) := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (mem_primeSupp.mp hi).1.one_lt.le)

lemma weight_mono {S : Finset ℕ} (h : S ⊆ primes μ X) :
    primeWeight S ≤ primeWeight (primes μ X) :=
  sum_le_sum_of_subset_of_nonneg h (fun _ hp _ => log_nonneg μ X hp)

lemma average_weight (hd : ∀ p ∈ primes μ X,
    δ ≤ μ.prob (fun i => p ∈ primeSupp (X i))) :
    δ * primeWeight (primes μ X) ≤ μ.expect (fun i => primeWeight (primeSupp (X i))) := by
  let S := primes μ X
  have he (i : Ω) (hi : i ∈ μ.supp) :
      S.filter (fun p => p ∈ primeSupp (X i)) = primeSupp (X i) := by
    ext p
    exact mem_filter.trans ⟨And.right,fun hp => ⟨prime_sub μ X hi hp,hp⟩⟩
  unfold primeWeight FinDist.expect
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, μ.prob (fun i => p ∈ primeSupp (X i)) * Real.logb 2 p :=
      sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hd p hp) (log_nonneg μ X hp)
    _ = _ := by
      simp only [prob_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      conv_rhs => rw [← he i hi,sum_filter,mul_sum]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : p ∈ primeSupp (X i) <;> simp [h]

def tall (δ : ℝ) (i : Ω) : Prop :=
  primeWeight (primes μ X) ≤ 4*r/δ * ratTupleHeight (X i)

theorem high_mass (hr : 1 ≤ r) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hv : ∀ i ∈ μ.supp, Valid (X i))
    (hd : ∀ p ∈ primes μ X, δ ≤ μ.prob (fun i => p ∈ primeSupp (X i))) :
    δ/2 ≤ μ.prob (tall μ X δ) := by
  let W := primeWeight (primes μ X)
  by_cases hw : 0 < W
  · have hbound (i : Ω) (hi : i ∈ μ.supp) :
        primeWeight (primeSupp (X i)) ≤ δ/2*W + (if tall μ X δ i then W else 0) := by
      split
      · exact (weight_mono μ X (prime_sub μ X hi)).trans
          (le_add_of_nonneg_left (by positivity))
      · next h =>
        have hlt : 4*r/δ * ratTupleHeight (X i) < W := not_le.mp h
        rw [div_mul_eq_mul_div,div_lt_iff₀ hδ] at hlt
        linarith [primeWeight_le_mul_ratTupleHeight hr (X i) (hv i hi).ne]
    have hu := μ.expect_mono hbound
    rw [FinDist.expect_add,FinDist.expect_const] at hu
    have hterm : μ.expect (fun i => if tall μ X δ i then W else 0) =
        μ.prob (tall μ X δ) * W := by
      rw [FinDist.expect,prob_sum,sum_mul]
      apply sum_congr rfl
      intro i _
      split <;> simp
    rw [hterm] at hu
    apply le_of_mul_le_mul_right _ hw
    have hl : δ*W ≤ _ := average_weight μ X hd
    linarith
  · have hf : μ.prob (tall μ X δ) = 1 := by
      apply prob_full
      intro i _
      have h : 0 ≤ ratTupleHeight (X i) := zero_le_one.trans (one_le_ratTupleHeight _)
      exact (not_lt.mp hw).trans (by positivity)
    linarith

/-- A bounded family of homogeneous relations captures a fixed mass. -/
theorem relation_mass (gp : CommonPrimeSupportGeneralPosition) (r : ℕ) (hr : 2 ≤ r)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ (Ω : Type) (μ : FinDist Ω) (X : Ω → Vec r),
      (∀ i ∈ μ.supp, Valid (X i)) →
      (∀ p ∈ primes μ X, δ ≤ μ.prob (fun i => p ∈ primeSupp (X i))) →
      ∃ a : Vec r, a ≠ 0 ∧ b ≤ μ.prob (fun i => dot a (X i) = 0) := by
  have hc : 0 < 4*(r:ℝ)/δ := by
    have : 0 < r := by omega
    positivity
  obtain ⟨B,hB⟩ := gp r hr _ hc
  refine ⟨δ/2/((B:ℝ)+1),by positivity,?_⟩
  intro Ω μ X hv hd
  have hm := high_mass μ X (by omega) hδ hδ' hv hd
  let E := (μ.supp.filter (tall μ X δ)).image X
  have he : E.Nonempty := by
    obtain ⟨i,hi,ht⟩ := support_witness μ ((by positivity : 0 < δ/2).trans_le hm)
    exact ⟨X i,mem_image_of_mem _ (mem_filter.mpr ⟨hi,ht⟩)⟩
  have hs : E.biUnion primeSupp ⊆ primes μ X := by
    intro p hp
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact prime_sub μ X (mem_filter.mp hi).1 hp
  have hvalid : ∀ x ∈ E, InHyperplaneTorus x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hv i (mem_filter.mp hi).1).torus
  have hw : commonPrimeWeight E ≤ 4*r/δ * E.inf' he ratTupleHeight := by
    obtain ⟨x,hx,hx'⟩ := exists_mem_eq_inf' he ratTupleHeight
    rw [hx']
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (weight_mono μ X hs).trans (mem_filter.mp hi).2
  obtain ⟨L,hl,hn,hcover⟩ := hB E he hvalid hw
  obtain ⟨a,ha,hlarge⟩ := pigeon μ (s := L) (by positivity : 0 < δ/2) hm
    (fun a i => dot a (X i) = 0)
    (fun i hi ht => hcover _ (mem_image_of_mem X (mem_filter.mpr ⟨hi,ht⟩)))
  refine ⟨a,hn a ha,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact hlarge.trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hl).trans
    (le_add_of_nonneg_right zero_le_one)) (μ.prob_nonneg _))

end
end Erdos52.Equation
end SourceCommonWeight

/- Erdos52/BlockInduction.lean -/
section SourceBlockInduction
/-! Elimination of a minimal vanishing block and the two nested inductions. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Equation
open Erdos52.Path Erdos52.Split
noncomputable section

variable {r : ℕ} {Ω : Type} {ε C M b : ℝ} {I A : Finset (Fin r)} {j : Fin r}
    (μ : FinDist Ω) (X : Ω → Vec r) (Y : Ω → Lattice r)

lemma within_key (he : 0 ≤ ε) (hj : j ∉ A)
    (hv : ∀ i ∈ μ.supp, Valid (X i)) (h : Bound Aᶜ.card ε M)
    (s : Vec A.card) (t : Lattice A.card)
    (hkey : ∀ i ∈ μ.supp, ratios A j (X i) = s ∧ differences A j (Y i) = t) :
    loss ε μ X Y ≤ M := by
  let U := fun i => restrictTo Aᶜ (X i)
  let V := fun i => restrictTo Aᶜ (Y i)
  have hnd (i : Ω) (hi : i ∈ μ.supp) : IsNonDegenerate (secondCoeff A j s) (U i) := by
    rw [← (hkey i hi).1]
    exact second_eq hj (hv i hi)
  apply le_trans _ (scale_bound he h μ U V _ hnd)
  apply reindex μ X Y (output X Y) he U V (output U V)
  · intro i hi l hl
    refine ⟨fun e => congrArg (restrictTo Aᶜ) e,fun hrest => ?_⟩
    apply undo_ratios (· / ·) hj _ (fun _ _ he => (div_left_inj' ((hv i hi).ne j)).mp he) hrest
    intro z hz
    obtain ⟨v,rfl⟩ := idx_surj A hz
    exact congrFun ((hkey i hi).1.trans (hkey l hl).1.symm) v
  · intro i hi l hl
    refine ⟨fun e => congrArg (restrictTo Aᶜ) e,fun hrest => ?_⟩
    apply undo_ratios (· - ·) hj _ (fun _ _ he => sub_left_inj.mp he) hrest
    intro z hz
    obtain ⟨v,rfl⟩ := idx_surj A hz
    exact congrFun ((hkey i hi).2.trans (hkey l hl).2.symm) v
  · intro i _ l _ h
    exact congrArg (restrictTo Aᶜ) h

def Smaller (r : ℕ) (ε M : ℝ) := ∀ d : ℕ, 1 ≤ d → d < r → Bound d ε M

theorem on_block (he : 0 ≤ ε) (sm : Smaller r ε M) {a : Vec r}
    (hv : ∀ i ∈ μ.supp, Valid (X i)) (hm : ∀ i ∈ μ.supp, Minimal a (X i) I) :
    loss ε μ X Y ≤ M + M := by
  obtain ⟨i,hi⟩ := μ.supp_nonempty
  obtain ⟨j,hj⟩ := (hm i hi).nonempty
  let A := I.erase j
  have ha : j ∉ A := notMem_erase _ _
  have h1 : 1 ≤ A.card := card_pos.mpr ((hm i hi).erase_ne (hv i hi) hj)
  have h2 : 1 ≤ Aᶜ.card := card_pos.mpr ⟨j,mem_compl.mpr ha⟩
  have hcard : Aᶜ.card = r - A.card := by rw [Finset.card_compl,Fintype.card_fin]
  have hA := sm _ h1 (by omega)
  have hB := sm _ h2 (by omega)
  let K := fun i => (ratios A j (X i),differences A j (Y i))
  let g := fun p : Vec A.card × Lattice A.card => tupleValVec p.1 + p.2
  have hstep := by_pair μ X Y (output X Y) he K g
    (ratios A j) (differences A j) (differences A j)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun u hu => prod_ratios A j (hv u hu) (Y u))
  apply hstep.trans
  apply add_le_add
  · exact scale_bound he hA μ (Prod.fst ∘ K) (Prod.snd ∘ K) (firstCoeff A j a)
      (fun u hu => first_eq (hm u hu) (hv u hu) hj)
  · apply avg_le
    intro v hv'
    apply within_key _ X Y he ha _ hB v.1 v.2
    · intro l hl
      exact Prod.mk.inj ((given_mem μ K hv').mp hl).2
    · exact fun l hl => hv l ((given_mem μ K hv').mp hl).1

theorem common_primes (he : 0 ≤ ε) (sm : Smaller r ε M)
    (hv : ∀ i ∈ μ.supp, Valid (X i)) (ih : lower μ X Y ε C)
    (hb : 0 < b) (hC : 2/(b/(2:ℝ)^r) + (M+M) ≤ C)
    {a : Vec r} (ha : a ≠ 0) (h : b ≤ μ.prob (fun i => dot a (X i) = 0)) :
    loss ε μ X Y ≤ C := by
  obtain ⟨I,hI⟩ := event_block hb μ X ha h
  let K := fun i => decide (Minimal a (X i) I)
  have hp : 0 < b/(2:ℝ)^r := by positivity
  have ht : b/(2:ℝ)^r ≤ (μ.map K).w true := by
    change _ ≤ μ.prob (fun i => K i = true)
    exact hI.trans (prob_mono μ (fun _ _ hi => decide_eq_true hi))
  have ht' := hp.trans_le ht
  apply pay_event μ he X Y (output X Y) K hp ht hC
  · apply on_block _ X Y he sm (a := a) (I := I)
    · exact fun i hi => hv i ((given_mem μ K ht').mp hi).1
    · exact fun _ hi => of_decide_eq_true ((given_mem μ K ht').mp hi).2
  · intro hf
    apply ih
    · exact fun _ hh => ((given_mem μ K hf).mp hh).1
    · apply card_given_lt μ K hf
      obtain ⟨i,hi,hi'⟩ := support_witness μ (hp.trans_le hI)
      exact ⟨i,hi,by simp [K,hi']⟩

end
end Erdos52.Equation
end SourceBlockInduction

/- Erdos52/Alternation.lean -/
section SourceAlternation
/-! Alternating the two projections of a fixed-difference fiber.
An entire endpoint fiber has a single nondegenerate linear equation. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Path

variable {S : Finset ℚ} {X Y : ℚ → ℚ} {Γ : ℚ → Prop} {c : ℚ} {d B : ℝ} {m : ℕ}

theorem prefixes (hs : S.Nonempty) (hX : Side S X Γ (2*d)) (hY : Side S Y Γ (2*d))
    (he : ∀ v ∈ S, X v - Y v = c) (hc : c ≠ 0) (hd : (2:ℝ)*2^m ≤ d)
    (k : ℕ) (hk : k ≤ m) :
    ∃ (b : ℚ) (a : Vec k) (F : Finset (Vec k)), b ≠ 0 ∧ d^k ≤ F.card ∧
      ∀ u ∈ F, Prefix S X Γ b a u := by
  induction k generalizing X Y c with
  | zero =>
    obtain ⟨v,hv⟩ := hs
    have hp := hX.pos v hv
    refine ⟨X v,0,{0},hp.ne',by simp,?_⟩
    intro u _
    refine ⟨by simp [Trail],?_,v,hv,by simp [tip,dot]⟩
    intro I
    have hj : I = ∅ := by ext i; exact Fin.elim0 i
    simp [hj,hp.ne]
  | succ k ih =>
    obtain ⟨b,a,F,hb,hF,hp⟩ := ih hY hX
      (fun v hv => show Y v - X v = -c by rw [← he v hv, neg_sub]) (neg_ne_zero.mpr hc)
      (by omega)
    obtain ⟨G,hG,hq⟩ := grow (d := d) F (Prefix S X Γ b (push (-c) a)) (by
      intro u hu
      obtain ⟨L,hL,hL'⟩ := choices hY (neg_ne_zero.mpr hc) (by omega : k ≤ m) hd (hp u hu)
      refine ⟨L,hL,fun t ht => ?_⟩
      obtain ⟨h1,h2,z,hz,h3⟩ := hL' t ht
      refine ⟨h1,h2,z,hz,?_⟩
      rw [tip,push_zero,dot_push,← he z hz]
      linarith)
    refine ⟨b,push (-c) a,G,hb,?_,hq⟩
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hF
      ((by positivity : (0:ℝ) ≤ 2*2^m).trans hd)).trans hG

def RecordAt (Γ : ℚ → Prop) (k : ℕ) (B : ℝ) : Prop :=
  ∀ (a : Vec k) (E : Finset (Vec k)),
    (∀ u ∈ E, Trail Γ k u ∧ IsNonDegenerate a u) → (E.card:ℝ) ≤ B

/-- There are at most |S| terminal equations, no matter how many
admissible partial paths arrive at a given vertex. -/
theorem compare (hs : S.Nonempty) (hX : Side S X Γ (2*d)) (hY : Side S Y Γ (2*d))
    (he : ∀ v ∈ S, X v - Y v = c) (hc : c ≠ 0) (hd : (2:ℝ)*2^m ≤ d)
    (hr : RecordAt Γ (m+1) B) :
    d^(m+1) ≤ (S.card:ℝ)*B := by
  obtain ⟨b,a,F,hb,hF,hp⟩ := prefixes hs hX hY he hc hd m le_rfl
  let coeff := fun z i => push (X z) a i / b
  obtain ⟨G,hG,hq⟩ := grow (d := d) F
    (fun w => Trail Γ (m+1) w ∧ ∃ z ∈ S, IsNonDegenerate (coeff z) w) (by
      intro u hu
      obtain ⟨L,hL,hL'⟩ := choices hX hc le_rfl hd (hp u hu)
      refine ⟨L,hL,fun t ht => ?_⟩
      obtain ⟨h1,_,z,hz,h3⟩ := hL' t ht
      exact ⟨h1,z,hz,finish_equation hb (hp u hu).2.1 (by rwa [mul_comm] at h3)⟩)
  let group := fun z => G.filter fun w => IsNonDegenerate (coeff z) w
  have hsub : G ⊆ S.biUnion group := by
    intro u hu
    obtain ⟨z,hz,h⟩ := (hq u hu).2
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hu,h⟩⟩
  have hcap (z : ℚ) (_hz : z ∈ S) : ((group z).card:ℝ) ≤ B :=
    hr (coeff z) (group z) fun u hu =>
      ⟨(hq u (mem_filter.mp hu).1).1,(mem_filter.mp hu).2⟩
  calc
    d^(m+1) ≤ (F.card:ℝ)*d := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hF ((by positivity : (0:ℝ) ≤ 2*2^m).trans hd)
    _ ≤ G.card := hG
    _ ≤ ∑ z ∈ S, ((group z).card:ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := S) hcap

theorem side_of_dense {color : ℚ → ℚ} {D : Finset ℚ}
    (hD : Positive D) (hmem : ∀ v ∈ S, X v ∈ D) (hi : Function.Injective X)
    (hr : ∀ x ∈ D, ∀ y ∈ D, color x = color y → Γ (y/x))
    (h : Dense S (fun v => color (X v)) d) : Side S X Γ d := by
  refine ⟨fun v hv => hD _ (hmem v hv),hi,fun v hv => (h v hv).trans ?_⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨hu,hc⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,hr _ (hmem _ hu) _ (hmem _ hv) hc⟩

theorem fixed_of_record {n : ℕ} {Z : Finset ℚ} {θ L : ℝ}
    (hd : (2:ℝ)*2^m ≤ d) (hl : 4*d ≤ L) (hB : 0 ≤ B)
    (hgap : (n:ℝ)*B < d^(m+1))
    (hr : RecordAt (mulOverlap Z n θ) (m+1) B) :
    FixedAt n Z θ L := by
  intro D hD hp color hratio c hc
  let V := D.filter fun u => ∃ v ∈ D, u-v = c
  let X : ℚ → ℚ := id
  let Y := fun v : ℚ => v-c
  have hx (v : ℚ) (hv : v ∈ V) : X v ∈ D := (mem_filter.mp hv).1
  have hy (v : ℚ) (hv : v ∈ V) : Y v ∈ D := by
    obtain ⟨w,hw,he⟩ := (mem_filter.mp hv).2
    rwa [show Y v = w by unfold Y; linarith]
  have hcnt (U : ℚ → ℚ) (hu : ∀ v ∈ V, U v ∈ D) :
      ((V.image fun v => color (U v)).card:ℝ) ≤ (D.image color).card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (hu v hv)
  have hd0 : 0 ≤ 2*d := mul_nonneg (by norm_num) ((by positivity : (0:ℝ) ≤ 2*2^m).trans hd)
  by_contra! hlarge
  have hscore : 0 < score V (fun v => color (X v)) (fun v => color (Y v)) (2*d) := by
    change ((D.image color).card:ℝ)*L < V.card at hlarge
    unfold score
    linarith [mul_le_mul_of_nonneg_left (add_le_add (hcnt X hx) (hcnt Y hy)) hd0,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (D.image color).card : (0:ℝ) ≤ _)]
  obtain ⟨S,hs,hne,h1,h2⟩ := two_color_core hd0 hscore
  have hX := side_of_dense (X := X) hp (fun v hv => hx v (hs hv)) Function.injective_id hratio h1
  have hY := side_of_dense (X := Y) hp (fun v hv => hy v (hs hv))
    (fun _ _ h => sub_left_inj.mp h) hratio h2
  have hsmall : S.card ≤ n := (card_le_card (hs.trans (filter_subset _ _))).trans hD
  exact (not_le.mpr hgap) ((compare hne hX hY (fun v _ => by simp [X,Y]) hc hd hr).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsmall) hB))

end Erdos52.Path
end SourceAlternation

/- Erdos52/UniformEntropy.lean -/
section SourceUniformEntropy
/-! Entropy of functions of equiprobable finite inputs, in bits. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth

noncomputable def uniformOn (Ω : Type) [Fintype Ω] [Nonempty Ω] : FinDist Ω :=
  FinDist.uniform univ univ_nonempty

variable {Ω Δ : Type} [Fintype Ω] [Nonempty Ω] [Fintype Δ] [Nonempty Δ]
  {α β γ : Type}

noncomputable def H (f : Ω → α) : ℝ := entropy ((uniformOn Ω).map f)
noncomputable def pre (f : Ω → α) (x : α) := univ.filter fun i => f i = x
noncomputable def mult (f : Ω → α) (x : α) : ℝ := (pre f x).card

omit [Nonempty Ω] in
lemma mem_pre (f : Ω → α) (x : α) (i : Ω) : i ∈ pre f x ↔ f i = x := by
  simp [pre]

omit [Nonempty Ω] in
lemma mult_pos (f : Ω → α) (i : Ω) : 0 < mult f (f i) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨i,(mem_pre _ _ _).mpr rfl⟩)

lemma point (f : Ω → α) (a : α) :
    ((uniformOn Ω).map f).w a = mult f a / Fintype.card Ω := by
  change (∑ i ∈ pre f a, (uniformOn Ω).w i) = _
  simp [uniformOn,FinDist.uniform,mult,div_eq_mul_inv]

lemma entropy_equiv (e : Ω ≃ Δ) (f : Ω → α) (g : Δ → α)
    (he : ∀ i, f i = g (e i)) : H f = H g := by
  apply entropy_congr
  intro a
  rw [point,point,Fintype.card_congr e]
  congr 1
  unfold mult
  congr 1
  refine card_bij (fun i _ => e i) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro i hi
    exact (mem_pre _ _ _).mpr ((he i).symm.trans ((mem_pre _ _ _).mp hi))
  · intro j hj
    refine ⟨e.symm j, ?_,e.apply_symm_apply j⟩
    rw [mem_pre,he,e.apply_symm_apply]
    exact (mem_pre _ _ _).mp hj

lemma post (f : Ω → α) (g : α → β) :
    H (fun i => g (f i)) ≤ H f := by
  have hh := entropy_map_le ((uniformOn Ω).map f) g
  rw [entropy_map_comp] at hh
  exact hh

lemma H_bound (f : Ω → α) : H f ≤ Real.logb 2 (Fintype.card Ω) := by
  apply (entropy_map_le _ _).trans
  simp [uniformOn,entropy_uniform]

lemma H_pos (f : Ω → α) : 0 ≤ H f := entropy_nonneg _

lemma H_unit (f : Unit → α) : H f = 0 := by
  apply le_antisymm _ (H_pos f)
  simpa using H_bound f

lemma pair_indep (f : Ω → α) (g : Δ → β) :
    H (fun p : Ω × Δ => (f p.1, g p.2)) = H f + H g := by
  unfold H
  rw [← entropy_prod]
  apply entropy_congr
  rintro ⟨x,y⟩
  change _ = ((uniformOn Ω).map f).w x * ((uniformOn Δ).map g).w y
  rw [point,point,point,Fintype.card_prod]
  have hh : pre (fun p : Ω × Δ => (f p.1,g p.2)) (x,y) = pre f x ×ˢ pre g y := by
    ext p
    simp only [mem_pre,mem_product,Prod.mk.injEq]
  simp only [mult,hh,card_product,Nat.cast_mul]
  ring

lemma condition_map (f : Ω → α) (g : Ω → β) (h : β → γ) :
    H (fun i => (f i,g i)) - H g ≤
      H (fun i => (f i,h (g i))) - H (fun i => h (g i)) := by
  have hc := condEntropy_le_of_map_snd
    ((uniformOn Ω).map fun i => (f i,g i)) h
  simp only [condEntropy, entropy_map_comp,Function.comp_def] at hc
  exact hc

lemma uncurry_swap (f : Ω → α) (g : Δ → β) :
    H (fun p : Ω × Δ => (g p.2,f p.1)) = H g + H f := by
  rw [← pair_indep]
  exact entropy_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

/-- Self-information summed over witnesses. This avoids conditioning on
zero-weight outcomes anywhere in the subsequent counting argument. -/
lemma entropy_count (f : Ω → α) :
    (Fintype.card Ω:ℝ) * H f =
      ∑ i, (Real.logb 2 (Fintype.card Ω) - Real.logb 2 (mult f (f i))) := by
  let μ := (uniformOn Ω).map f
  let info := fun a => -Real.logb 2 (μ.w a)
  have hi : H f = μ.expect info := by
    unfold H entropy FinDist.expect
    apply sum_congr rfl
    intro a ha
    change a ∈ (univ : Finset Ω).image f at ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    have hp : 0 < μ.w (f i) := by
      unfold μ
      rw [point]
      exact div_pos (mult_pos _ _) (Nat.cast_pos.mpr Fintype.card_pos)
    change negMulLog2 (μ.w (f i)) = _
    rw [negMulLog2_of_pos hp]
    unfold info
    ring
  rw [hi]
  unfold μ
  rw [FinDist.expect_map]
  unfold FinDist.expect
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have hN : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (uniformOn Ω).w i = (Fintype.card Ω:ℝ)⁻¹ := by
    simp [uniformOn, FinDist.uniform]
  dsimp only [info,μ]
  rw [hw,point,Real.logb_div (mult_pos _ _).ne' hN.ne',← mul_assoc,
    mul_inv_cancel₀ hN.ne',one_mul]
  ring

end Erdos52.Smooth
end SourceUniformEntropy

/- Erdos52/Surprise.lean -/
section SourceSurprise
/-! A finite likelihood-ratio estimate. Everything is expressed in
preimage counts on the original equiprobable sample spaces. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth

variable {Ω P B S Y : Type} [Fintype Ω] [Fintype P]

structure Channel (Ω P B S Y : Type) where
  seed : Ω → B
  symbol : P → S
  out : Ω × P → Y
  decode : Y → S
  visible : ∀ z, decode (out z) = symbol z.2
  fixed : ∀ p i j, out (i,p) = out (j,p) ↔ seed i = seed j

namespace Channel
variable (C : Channel Ω P B S Y)

def joint (z : Ω × P) := (C.seed z.1, C.symbol z.2)

noncomputable def ratio (z : Ω × P) :=
  mult C.joint (C.joint z) / mult C.out (C.out z)

theorem ratio_pos (z : Ω × P) : 0 < C.ratio z := div_pos (mult_pos _ _) (mult_pos _ _)

theorem joint_mult (i : Ω) (p : P) :
    mult C.joint (C.joint (i,p)) = mult C.seed (C.seed i) * mult C.symbol (C.symbol p) := by
  have eq : pre C.joint (C.joint (i,p)) = pre C.seed (C.seed i) ×ˢ pre C.symbol (C.symbol p) := by
    ext
    simp only [mem_pre,mem_product,joint,Prod.mk.injEq]
  simp only [mult,eq,card_product,Nat.cast_mul]

theorem out_mass (V : Finset Y) (s : S) (h : ∀ y ∈ V, C.decode y = s) :
    ∑ y ∈ V, mult C.out y ≤ Fintype.card Ω * mult C.symbol s := by
  let D := univ.filter fun z : Ω × P => C.out z ∈ V
  have hh : (D.card : ℝ) = ∑ y ∈ V, mult C.out y := by
    have he := card_eq_sum_card_fiberwise (show Set.MapsTo C.out (↑D) (↑V)
      from fun _ hz => (mem_filter.mp hz).2)
    rw [he,Nat.cast_sum]
    apply sum_congr rfl
    intro y hy
    have hd : D.filter (fun z => C.out z = y) = pre C.out y := by
      ext z
      simp only [D,mem_filter,mem_univ,true_and,mem_pre]
      exact ⟨And.right,fun he => ⟨he.symm ▸ hy,he⟩⟩
    rw [hd]; rfl
  rw [← hh]
  have sub : D ⊆ (univ : Finset Ω) ×ˢ pre C.symbol s := by
    intro z hz
    exact mem_product.mpr ⟨mem_univ _, (mem_pre _ _ _).mpr
      ((C.visible z).symm.trans (h _ (mem_filter.mp hz).2))⟩
  unfold mult
  exact_mod_cast (card_le_card sub).trans (le_of_eq (by rw [card_product,card_univ]))

lemma cancel_fibers (f : Ω → Y) (g : Y → ℝ) :
    ∑ i, g (f i) / mult f (f i) = ∑ y ∈ univ.image f, g y := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := univ.image f)
    (fun i hi => mem_image_of_mem f hi)]
  apply sum_congr rfl
  intro y hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have hp := mult_pos f j
  calc
    _ = ∑ _i ∈ pre f (f j), g (f j) / mult f (f j) := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      change mult f (f j) * (g (f j) / mult f (f j)) = _
      exact mul_div_cancel₀ _ hp.ne'

theorem reciprocal_sum (p : P) :
    ∑ i : Ω, (C.ratio (i,p))⁻¹ ≤ (Fintype.card Ω:ℝ) := by
  let f := fun i => C.out (i,p)
  have he (i : Ω) : mult f (f i) = mult C.seed (C.seed i) := by
    have hp : pre f (f i) = pre C.seed (C.seed i) := by
      ext j
      simp only [mem_pre,f,C.fixed]
    simp only [mult,hp]
  calc
    _ = (∑ i, mult C.out (f i) / mult f (f i)) / mult C.symbol (C.symbol p) := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      rw [ratio, inv_div,C.joint_mult,he]
      unfold f
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = (∑ y ∈ univ.image f, mult C.out y) / mult C.symbol (C.symbol p) := by
      rw [cancel_fibers f (mult C.out)]
    _ ≤ _ := by
      apply (div_le_iff₀ (mult_pos C.symbol p)).mpr
      apply C.out_mass
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact C.visible _

variable [Nonempty Ω] [Nonempty P]

theorem log_sum :
    ∑ z, Real.logb 2 (C.ratio z) = (Fintype.card (Ω × P):ℝ) *
      (H C.out - (H C.seed + H C.symbol)) := by
  have hj : H C.joint = H C.seed + H C.symbol := pair_indep C.seed C.symbol
  rw [← hj, mul_sub, entropy_count, entropy_count, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rw [ratio,Real.logb_div (mult_pos _ _).ne' (mult_pos _ _).ne']
  ring

lemma log_lower {t : ℝ} (ht : 0 < t) : -(2*t⁻¹) ≤ Real.logb 2 t := by
  rw [Real.logb,le_div_iff₀ log2_pos]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  nlinarith [log_two_gt_half, inv_pos.mpr ht]

/-- The average information gain controls the exceptional fraction,
with two bits of slack for the entire negative tail. -/
theorem tail {Q d : ℝ} (hQ : 0 < Q)
    (hg : H C.out < H C.seed + H C.symbol + d) :
    ((univ.filter (fun z => Q < C.ratio z)).card:ℝ) * Real.logb 2 Q ≤
      (Fintype.card (Ω × P):ℝ) * (d+2) := by
  have hrec : ∑ z, (C.ratio z)⁻¹ ≤ (Fintype.card (Ω × P):ℝ) := by
    rw [Fintype.sum_prod_type, sum_comm]
    have ht := sum_le_sum (s := univ) (fun p _ => C.reciprocal_sum p)
    simpa [Fintype.card_prod,mul_comm] using ht
  have htail : ∑ z, (if Q < C.ratio z then Real.logb 2 Q else 0) ≤
      ∑ z, (Real.logb 2 (C.ratio z) + 2*(C.ratio z)⁻¹) := by
    apply sum_le_sum
    intro z _
    split
    · next h =>
        apply (Real.logb_le_logb_of_le (b := 2) (by norm_num) hQ h.le).trans
        exact le_add_of_nonneg_right (by have := C.ratio_pos z; positivity)
    · linarith [log_lower (C.ratio_pos z)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,C.log_sum] at htail
  have hle := mul_le_mul_of_nonneg_left
    (show H C.out - (H C.seed + H C.symbol) ≤ d by linarith)
    (Nat.cast_nonneg (Fintype.card (Ω × P)) : (0 : ℝ) ≤ _)
  linarith

end Channel
end Erdos52.Smooth
end SourceSurprise

/- Erdos52/Tags.lean -/
section SourceTags
/-!
# Encoding all multiplicity levels of the noise at once
A witness receives its index within the fiber of the old observation.
For a fixed pair this tagged output is injective. At a fixed sum/product
the union bound uses the likelihood threshold with no rounding loss.
-/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth.Channel

variable {Ω P B S Y : Type} [Fintype Ω] [Fintype P] (C : Channel Ω P B S Y)

noncomputable def number (f : Ω → B) (b : B) (i : Ω) : ℕ :=
  if h : i ∈ pre f b then ((pre f b).equivFin ⟨i,h⟩).val else 0

lemma num_lt (f : Ω → B) (i : Ω) : number f (f i) i < (pre f (f i)).card := by
  have h := (mem_pre f (f i) i).mpr rfl
  rw [number,dite_eq_left h]
  exact Fin.isLt _

lemma num_unique (f : Ω → B) (i j : Ω) (e : f i = f j)
    (h : number f (f i) i = number f (f j) j) : i = j := by
  have hi := (mem_pre f (f i) i).mpr rfl
  have hj := (mem_pre f (f i) j).mpr e.symm
  rw [← e,number,dite_eq_left hi,number,dite_eq_left hj] at h
  exact congrArg Subtype.val ((pre f (f i)).equivFin.injective (Fin.ext h))

noncomputable def tag (p : P) (i : Ω) := (C.out (i,p), number C.seed (C.seed i) i)

omit [Fintype P] in
lemma tag_inj (p : P) : Function.Injective (C.tag p) := by
  intro i j he
  have hh := Prod.mk.inj he
  exact num_unique C.seed i j ((C.fixed p i j).mp hh.1) hh.2

noncomputable def selected (Q : ℝ) (p : P) :=
  univ.filter fun i => C.ratio (i,p) ≤ Q

noncomputable def sheet (Q : ℝ) (p : P) := (C.selected Q p).image (C.tag p)

lemma sheet_card (Q : ℝ) (p : P) : (C.sheet Q p).card = (C.selected Q p).card :=
  card_image_of_injective _ (C.tag_inj p)

lemma tag_bound {Q : ℝ} {p : P} {z : Y × ℕ} (hz : z ∈ C.sheet Q p) :
    C.decode z.1 = C.symbol p ∧
      (z.2+1:ℝ)*mult C.symbol (C.symbol p) ≤ Q*mult C.out z.1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have h := (mem_filter.mp hi).2
  rw [ratio,div_le_iff₀ (mult_pos C.out _), C.joint_mult] at h
  refine ⟨C.visible _, le_trans ?_ h⟩
  apply mul_le_mul_of_nonneg_right _ (mult_pos _ _).le
  dsimp only [tag,mult]
  exact_mod_cast num_lt C.seed i

lemma row_count (V : Finset (Y × ℕ)) (y : Y) {s : S} (Q : ℝ) (hQ : 0 ≤ Q)
    (hr : ∀ z ∈ V, (z.2+1:ℝ) * mult C.symbol s ≤ Q * mult C.out z.1) :
    ((V.filter (fun z => z.1=y)).card:ℝ)*mult C.symbol s ≤ Q * mult C.out y := by
  let D := V.filter fun z => z.1=y
  by_cases he : D.Nonempty
  · obtain ⟨u,hu,hmax⟩ := D.exists_max_image Prod.snd he
    have hc : D.card ≤ u.2+1 := by
      rw [← card_range (u.2+1)]
      apply card_le_card_of_injOn Prod.snd
      · intro z hz
        exact mem_range.mpr (Nat.lt_succ_of_le (hmax z hz))
      · intro z hz w hw eq
        exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) eq
    have hu' := hr u (mem_filter.mp hu).1
    rw [(mem_filter.mp hu).2] at hu'
    exact (mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ u.2+1 by exact_mod_cast hc)
      (by unfold mult; positivity : 0 ≤ mult C.symbol s)).trans hu'
  · change (D.card:ℝ)*_ ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg hQ (Nat.cast_nonneg _)

lemma sheet_union (T : Finset P) (p : P) (Q : ℝ) (hQ : 0 ≤ Q)
    (ht : ∀ t ∈ T, C.symbol t = C.symbol p) :
    ((T.biUnion (C.sheet Q)).card:ℝ) ≤ (Fintype.card Ω:ℝ) * Q := by
  let V := T.biUnion (C.sheet Q)
  let U := V.image Prod.fst
  have hpoint (z : Y × ℕ) (hz : z ∈ V) :
      C.decode z.1 = C.symbol p ∧ (z.2+1:ℝ) * mult C.symbol (C.symbol p) ≤ Q * mult C.out z.1 := by
    obtain ⟨t,ht',hz'⟩ := mem_biUnion.mp hz
    have he := C.tag_bound hz'
    rw [ht t ht'] at he
    exact he
  have hmass : ∑ y ∈ U, mult C.out y ≤ Fintype.card Ω * mult C.symbol (C.symbol p) := by
    apply C.out_mass
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (hpoint z hz).1
  have hcard : V.card = ∑ y ∈ U, (V.filter (fun z => z.1=y)).card :=
    card_eq_sum_card_fiberwise (show Set.MapsTo (fun z : Y × ℕ => z.1) (↑V : Set (Y × ℕ)) (↑U : Set Y)
      from fun _ hz => mem_image_of_mem _ hz)
  apply le_of_mul_le_mul_right _ (mult_pos C.symbol p)
  change (V.card:ℝ)*_ ≤ _
  rw [hcard,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ y ∈ U, Q*mult C.out y :=
      sum_le_sum fun y _ => C.row_count V y Q hQ (fun z hz => (hpoint z hz).2)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hmass hQ).trans (le_of_eq (by ring))

/-- Pull an intersection of sheets back to actual, distinct noise witnesses. -/
lemma matching [Nonempty Ω] (Q : ℝ) (p q : P) :
    ∃ (D : Finset Ω) (g : Ω → Ω),
      (C.sheet Q p ∩ C.sheet Q q).card ≤ D.card ∧ Set.InjOn g (↑D) ∧
      ∀ i ∈ D, C.out (i,p) = C.out (g i,q) := by
  let V := C.sheet Q p ∩ C.sheet Q q
  let D := univ.filter fun i => C.tag p i ∈ V
  have hs : V ⊆ D.image (C.tag p) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hu).1
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩
  have hg : ∀ i ∈ D, ∃ j, C.tag q j = C.tag p i := by
    intro i hi
    obtain ⟨j,_,he⟩ := mem_image.mp (mem_inter.mp (mem_filter.mp hi).2).2
    exact ⟨j,he⟩
  choose! g h using hg
  refine ⟨D,g,(card_le_card hs).trans card_image_le,?_,?_⟩
  · intro i hi j hj eq
    exact C.tag_inj p ((h i hi).symm.trans ((congrArg _ eq).trans (h j hj)))
  · intro i hi
    exact (Prod.mk.inj (h i hi)).1.symm

end Erdos52.Smooth.Channel
end SourceTags

/- Erdos52/Cluster.lean -/
section SourceCluster
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth

/-- Maximize covered area less a cost for each center. An unrepresented
sheet would increase this objective. This avoids a random covering step. -/
lemma cover_sheets {P Y : Type} [DecidableEq Y] (S : Finset P) (v : P → Finset Y) {N Q : ℝ}
    (hN : 0 < N) (_hQ : 0 < Q)
    (hbig : ∀ p ∈ S, N ≤ 2 * ((v p).card:ℝ))
    (hsize : ((S.biUnion v).card:ℝ) ≤ N*Q) :
    ∃ C : Finset P, C ⊆ S ∧ (C.card:ℝ) ≤ 4*Q ∧
      ∀ p ∈ S, ∃ q ∈ C, N ≤ 16*Q*((v p ∩ v q).card:ℝ) := by
  let gain := fun T : Finset P => 4*((T.biUnion v).card:ℝ) - N*T.card
  obtain ⟨C,hC,hmax⟩ := S.powerset.exists_max_image gain ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have hsub := mem_powerset.mp hC
  let U := C.biUnion v
  have hc : (C.card:ℝ) ≤ 4*Q := by
    have h0 := hmax ∅ (mem_powerset.mpr (empty_subset _))
    have hs : (U.card:ℝ) ≤ N*Q :=
      (Nat.cast_le.mpr (card_le_card (biUnion_subset_biUnion_of_subset_left v hsub))).trans hsize
    have hn : 0 ≤ 4*(U.card:ℝ)-N*C.card := by simpa [gain,U] using h0
    apply le_of_mul_le_mul_left _ hN
    linarith
  refine ⟨C,hsub,hc,?_⟩
  intro p hp
  have hbound : N ≤ 4*((v p ∩ U).card:ℝ) := by
    have ht := hmax (insert p C) (mem_powerset.mpr (insert_subset hp hsub))
    unfold gain at ht
    rw [biUnion_insert] at ht
    have hcard : ((v p ∪ U).card:ℝ) + (v p ∩ U).card = (v p).card + (U.card:ℝ) := by
      exact_mod_cast card_union_add_card_inter (v p) U
    have hle : ((insert p C).card:ℝ) ≤ (C.card:ℝ) + 1 := by
      exact_mod_cast card_insert_le p C
    change 4*((v p ∪ U).card:ℝ) - N*(insert p C).card ≤ 4*U.card - N*C.card at ht
    linarith [hbig p hp,mul_le_mul_of_nonneg_left hle hN.le]
  have hsum : ((v p ∩ U).card:ℝ) ≤ ∑ q ∈ C, ((v p ∩ v q).card:ℝ) := by
    have he : v p ∩ U ⊆ C.biUnion (fun q => v p ∩ v q) := by
      intro u hu
      obtain ⟨h1,h2⟩ := mem_inter.mp hu
      obtain ⟨q,hq,hv⟩ := mem_biUnion.mp h2
      exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨h1,hv⟩⟩
    exact_mod_cast (card_le_card he).trans card_biUnion_le
  have hne : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hsum
    linarith
  obtain ⟨q,hq,hqmax⟩ := C.exists_max_image (fun r => ((v p ∩ v r).card:ℝ)) hne
  refine ⟨q,hq,?_⟩
  have hmax' : ((v p ∩ U).card:ℝ) ≤ (C.card:ℝ) * (v p ∩ v q).card := by
    simpa only [sum_const,nsmul_eq_mul] using
      hsum.trans (sum_le_sum (s := C) (fun r hr => hqmax r hr))
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (v p ∩ v q).card : (0:ℝ) ≤ _)]

namespace Channel
variable {Ω P B S Y : Type} [Fintype Ω] [Fintype P] [Nonempty Ω] [Nonempty P]
  (C : Channel Ω P B S Y)

noncomputable def nice (Q : ℝ) : Finset P :=
  univ.filter fun p => (Fintype.card Ω:ℝ) ≤ 2*((C.sheet Q p).card:ℝ)

lemma few_rejected {Q d κ : ℝ} (hQ : 1 < Q)
    (hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q)
    (hg : H C.out < H C.seed + H C.symbol + d) :
    ((univ \ C.nice Q).card:ℝ) ≤ κ * Fintype.card P := by
  let E := univ.filter fun z : Ω × P => Q < C.ratio z
  let E' := fun p : P => univ.filter fun i => Q < C.ratio (i,p)
  have hc : ∑ p, ((E' p).card:ℝ) = (E.card:ℝ) := by
    calc
      _ = ∑ p, ∑ i, if Q < C.ratio (i,p) then (1:ℝ) else 0 := by
        exact sum_congr rfl fun p _ => by simp [E']
      _ = ∑ z : Ω × P, if Q < C.ratio z then (1:ℝ) else 0 := by
        rw [Fintype.sum_prod_type,sum_comm]
      _ = _ := by simp [E]
  have he : ((univ \ C.nice Q).card:ℝ)*Fintype.card Ω ≤ 2*E.card := by
    rw [← hc, mul_sum,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ C.nice Q)) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro p hp
    have hlt := (mem_sdiff.mp hp).2
    simp only [nice,mem_filter,mem_univ,true_and,not_le,sheet_card] at hlt
    have hall : ((C.selected Q p).card:ℝ) + (E' p).card = (Fintype.card Ω:ℝ) := by
      have hcc := card_filter_add_card_filter_not (s := (univ : Finset Ω))
        (fun i => C.ratio (i,p) ≤ Q)
      simp only [not_le,card_univ] at hcc
      exact_mod_cast hcc
    linarith
  have ht := C.tail (zero_lt_one.trans hQ) hg
  change (E.card:ℝ) * Real.logb 2 Q ≤ _ at ht
  rw [Fintype.card_prod,Nat.cast_mul] at ht
  have hlog := Real.logb_pos (show (1:ℝ)<2 by norm_num) hQ
  have hΩ : 0 < (Fintype.card Ω:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_right _ (mul_pos hΩ hlog)
  have hn := mul_le_mul_of_nonneg_right he hlog.le
  have hc' := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ (Fintype.card Ω:ℝ)*Fintype.card P by positivity)
  linarith

omit [Nonempty P] in
lemma centers (Q : ℝ) (hQ : 0 < Q) (s : S) :
    ∃ D : Finset P, (D.card:ℝ) ≤ 4*Q ∧
      ∀ p ∈ C.nice Q, C.symbol p = s →
        ∃ q ∈ D, (Fintype.card Ω:ℝ) ≤ 16*Q*((C.sheet Q p ∩ C.sheet Q q).card:ℝ) := by
  let T := (C.nice Q).filter fun p => C.symbol p = s
  have hu : ((T.biUnion (C.sheet Q)).card:ℝ) ≤ (Fintype.card Ω:ℝ)*Q := by
    by_cases h : T.Nonempty
    · obtain ⟨p,hp⟩ := h
      exact C.sheet_union T p Q hQ.le fun q hq =>
        (mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm
    simp [not_nonempty_iff_eq_empty.mp h]
    positivity
  have hb : ∀ p ∈ T, (Fintype.card Ω:ℝ) ≤ 2*((C.sheet Q p).card:ℝ) :=
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨D,_,hc,hd⟩ := cover_sheets T (C.sheet Q)
    (Nat.cast_pos.mpr Fintype.card_pos) hQ hb hu
  exact ⟨D,hc,fun p hp he => hd p (mem_filter.mpr ⟨hp,he⟩)⟩

end Channel
end Erdos52.Smooth
end SourceCluster

/- Erdos52/Codebook.lean -/
section SourceCodebook
/-! Pass from overlap with a center to a single finite code alphabet.
The same small alphabet is reused independently for every symbol. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth.Channel
open Walk

variable {Ω P B S Y : Type} [Fintype Ω] [Fintype P] [Nonempty Ω] [Nonempty P]
  (C : Channel Ω P B S Y)

def close (Q : ℝ) (p q : P) :=
  (Fintype.card Ω:ℝ) ≤ 16*Q*((C.sheet Q p ∩ C.sheet Q q).card:ℝ)

omit [Nonempty P] in
lemma codes {Q : ℝ} (hQ : 0 < Q) :
    ∃ code : P → ℕ,
      (∀ p ∈ C.nice Q, ((code p:ℝ)+1) ≤ 4*Q) ∧
      ∀ p ∈ C.nice Q, ∀ p' ∈ C.nice Q,
        C.symbol p = C.symbol p' → code p = code p' →
          ∃ q, C.close Q p q ∧ C.close Q p' q := by
  choose D hd hc using C.centers Q hQ
  have choose_center : ∀ p ∈ C.nice Q, ∃ q : D (C.symbol p), C.close Q p q.val := by
    intro p hp
    obtain ⟨q,hq,he⟩ := hc (C.symbol p) p hp rfl
    exact ⟨⟨q,hq⟩,he⟩
  choose center hcent using choose_center
  let number := fun p (h : p ∈ C.nice Q) =>
    ((D (C.symbol p)).equivFin (center p h)).val
  let code (p : P) : ℕ := if h : p ∈ C.nice Q then number p h else 0
  refine ⟨code,?_,?_⟩
  · intro p hp
    have he : number p hp + 1 ≤ (D (C.symbol p)).card :=
      Nat.succ_le_of_lt (Fin.isLt _)
    rw [show code p = number p hp by simp [code,hp]]
    exact (show ((number p hp:ℝ)+1) ≤ ((D (C.symbol p)).card:ℝ) by exact_mod_cast he).trans
      (hd (C.symbol p))
  · intro p hp p' hp' hs hn
    simp only [code,dite_eq_left hp,dite_eq_left hp',number] at hn
    have same : ∀ (s t : S) (u : D s) (v : D t), s = t →
        ((D s).equivFin u).val = ((D t).equivFin v).val → u.val = v.val := by
      rintro s t u v rfl he
      exact congrArg Subtype.val ((D s).equivFin.injective (Fin.ext he))
    have eq := same _ _ (center p hp) (center p' hp') hs hn
    exact ⟨_,hcent p hp,eq.symm ▸ hcent p' hp'⟩

lemma make_cover {A : Finset ℚ} {op : Op} {rel : RelQ}
    (emb : P → ℚ × ℚ) (hinj : Function.Injective emb)
    (hdom : ∀ z ∈ A ×ˢ A, ∃ p, emb p = z)
    (hsym : ∀ p p', op (emb p).1 (emb p).2 = op (emb p').1 (emb p').2 →
      C.symbol p = C.symbol p')
    {Q d κ : ℝ} (hQ : 1 < Q)
    (hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q)
    (hg : H C.out < H C.seed + H C.symbol + d)
    (hrel : ∀ p p' q, C.close Q p q → C.close Q p' q → rel (emb p).1 (emb p').1) :
    ∃ a : Cover op rel, a.Budget A (κ * Fintype.card P) (4*Q) := by
  obtain ⟨code,hlen,hcoh⟩ := C.codes (zero_lt_one.trans hQ)
  let color := fun z => code (Function.invFun emb z)
  let kept := (C.nice Q).image emb
  have cv (p : P) : color (emb p) = code p :=
    congrArg code (Function.leftInverse_invFun hinj p)
  have hgood : ∀ a ∈ kept, ∀ b ∈ kept, op a.1 a.2 = op b.1 b.2 →
      color a = color b → rel a.1 b.1 := by
    intro a ha b hb hs he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨p',hp',rfl⟩ := mem_image.mp hb
    rw [cv,cv] at he
    obtain ⟨q,hq,hq'⟩ := hcoh p hp p' hp' (hsym _ _ hs) he
    exact hrel _ _ q hq hq'
  refine ⟨⟨kept,color,hgood⟩,?_,?_⟩
  · apply le_trans _ (C.few_rejected hQ hsmall hg)
    apply Nat.cast_le.mpr
    apply le_trans _ (card_image_le (s := univ \ C.nice Q) (f := emb))
    apply card_le_card
    intro z hz
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    obtain ⟨p,rfl⟩ := hdom _ h1
    exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨mem_univ _,fun h => h2 (mem_image_of_mem _ h)⟩,rfl⟩
  · change ((kept.image color).card:ℝ) ≤ 4*Q
    apply (Nat.cast_le.mpr (show (kept.image color).card ≤ (range ⌊4*Q⌋₊).card from ?_)).trans
    · rw [card_range]
      exact Nat.floor_le (by linarith)
    apply card_le_card
    intro j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    rw [cv,mem_range,← Nat.succ_le_iff]
    apply Nat.le_floor
    exact_mod_cast hlen p hp

end Erdos52.Smooth.Channel
end SourceCodebook

/- Erdos52/EntropyDrop.lean -/
section SourceEntropyDrop
/-!
# Entropy drop without choosing a conditional probability space

The noise carries an arbitrary finite observation. A bad lower bound for
the increment with every noise doubles when two independent tests are
combined. The doubling argument ends by nonnegativity of entropy.
-/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth

structure Law where
  op : ℚ → ℚ → ℚ
  ok : ℚ → Prop
  e : ℚ
  ok_e : ok e
  unit : ∀ u, op e u = u
  closed : ∀ u v, ok u → ok v → ok (op u v)
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  medial : ∀ a b c d, op (op a b) (op c d) = op (op a c) (op b d)
  cancel : ∀ u, ok u → ∀ x y, op x u = op y u → x = y

structure Noise (L : Law) where
  Ω : Type
  Y : Type
  [fin : Fintype Ω]
  [ne : Nonempty Ω]
  val : Ω → ℚ
  obs : Ω → Y
  ok : ∀ i, L.ok (val i)
attribute [instance] Noise.fin Noise.ne

structure Trial (L : Law) where
  X : Type
  Y : Type
  [fin : Fintype X]
  [ne : Nonempty X]
  v : X → ℚ
  ok : ∀ x, L.ok (v x)
  report : X × X → Y
  decode : Y → ℚ
  valid : ∀ p, decode (report p) = L.op (v p.1) (v p.2)
attribute [instance] Trial.fin Trial.ne

variable {L : Law}

def trivialNoise (L : Law) : Noise L where
  Ω := Unit
  Y := Unit
  val _ := L.e
  obs _ := ()
  ok _ := L.ok_e

namespace Trial

variable (A : Trial L)

def double : Trial L where
  X := A.X × A.X
  Y := A.Y × A.Y
  v p := L.op (A.v p.1) (A.v p.2)
  ok p := L.closed _ _ (A.ok _) (A.ok _)
  report p := (A.report (p.1.1,p.2.1),A.report (p.1.2,p.2.2))
  decode s := L.op (A.decode s.1) (A.decode s.2)
  valid p := by rw [A.valid,A.valid,L.medial]

def next (W : Noise L) : Noise L where
  Ω := W.Ω × (A.X × A.X)
  Y := W.Y × A.Y
  val p := L.op (W.val p.1) (A.v p.2.1)
  obs p := (W.obs p.1,A.report p.2)
  ok _ := L.closed _ _ (W.ok _) (A.ok _)

def expands (B : ℕ) (d : ℝ) : Prop :=
  ∀ W : Noise L, Fintype.card W.Ω * (Fintype.card A.X)^2 ≤ B →
    H (fun i => (W.val i,W.obs i)) + H A.report + d ≤
      H (fun p => ((A.next W).val p,(A.next W).obs p))

theorem report_double : H A.double.report = H A.report + H A.report := by
  rw [← pair_indep]
  exact entropy_equiv (Equiv.prodProdProdComm A.X A.X A.X A.X) _ _ (fun _ => rfl)

def shuffle (W : Noise L) :
    (A.double.next W).Ω ≃ (A.next (A.next W)).Ω where
  toFun p := ((p.1, (p.2.1.1,p.2.2.1)), (p.2.1.2,p.2.2.2))
  invFun p := (p.1.1, ((p.1.2.1,p.2.1), (p.1.2.2,p.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

lemma double_noise (W : Noise L) :
    H (fun p => ((A.next (A.next W)).val p,(A.next (A.next W)).obs p)) ≤
    H (fun p => ((A.double.next W).val p,(A.double.next W).obs p)) := by
  let g : ℚ × (W.Y × A.Y × A.Y) → ℚ × ((W.Y × A.Y) × A.Y) :=
    fun p => (p.1,((p.2.1,p.2.2.1),p.2.2.2))
  let f := fun p => ((A.double.next W).val p,(A.double.next W).obs p)
  apply le_trans _ (post f g)
  apply le_of_eq
  symm
  refine entropy_equiv (A.shuffle W) _ _ ?_
  intro i
  dsimp only [f,g,shuffle,next,double]
  rw [L.assoc]
  rfl

theorem expands_double {B : ℕ} {d : ℝ} (h : A.expands B d) :
    A.double.expands B (2*d) := by
  intro W hsize
  change Fintype.card W.Ω * Fintype.card (A.X × A.X)^2 ≤ B at hsize
  rw [Fintype.card_prod, mul_pow,← mul_assoc] at hsize
  have h₂ : Fintype.card (A.next W).Ω * (Fintype.card A.X)^2 ≤ B := by
    change Fintype.card (W.Ω × (A.X × A.X)) * (Fintype.card A.X)^2 ≤ B
    rw [Fintype.card_prod,Fintype.card_prod,← pow_two]
    exact hsize
  have h₁ : Fintype.card W.Ω * (Fintype.card A.X)^2 ≤ B :=
    (Nat.le_mul_of_pos_right _ (pow_pos Fintype.card_pos 2)).trans hsize
  have hfirst := h W h₁
  have hsecond := h (A.next W) h₂
  rw [A.report_double]
  apply le_trans _ (A.double_noise W)
  linarith

theorem increment_bound {B : ℕ} {d : ℝ} (h : A.expands B d)
    (hB : (Fintype.card A.X)^2 ≤ B) :
    H A.double.v + d ≤ 2*H A.v := by
  let first := fun p : A.X × A.X => A.v p.1
  have hlow : H A.report + d ≤ H (fun p => (first p,A.report p)) := by
    have hh := h (trivialNoise L) (by
      change Fintype.card Unit * Fintype.card A.X ^ 2 ≤ B
      rw [Fintype.card_unique,one_mul]
      exact hB)
    have hz : H (fun i => ((trivialNoise L).val i,(trivialNoise L).obs i)) = 0 :=
      H_unit (fun _ => (L.e, ()))
    rw [hz,zero_add] at hh
    apply hh.trans
    let g : ℚ × A.Y → ℚ × (Unit × A.Y) := fun p => (p.1,(),p.2)
    have hp := post (fun p => (first p,A.report p)) g
    refine le_trans (le_of_eq ?_) hp
    let e : (A.next (trivialNoise L)).Ω ≃ (A.X × A.X) :=
      { toFun := Prod.snd, invFun := fun u => ((),u),
        left_inv := by rintro ⟨⟨⟩,x⟩; rfl, right_inv := fun _ => rfl }
    refine entropy_equiv e _ _ ?_
    intro p
    dsimp only [trivialNoise,next,first,g]
    rw [L.unit]
    rfl
  have hc := condition_map first A.report A.decode
  simp_rw [A.valid] at hc
  have hh := post (fun p : A.X × A.X => (A.v p.1,A.v p.2))
    (fun p => (p.1,L.op p.1 p.2))
  rw [pair_indep] at hh
  change H (fun i => (first i, A.double.v i)) ≤ H A.v + H A.v at hh
  change H (fun i => (first i,A.report i)) - H A.report ≤
    H (fun i => (first i,A.double.v i)) - H A.double.v at hc
  linarith

/-- An expansion by d at every admissible noise costs d/2 in normalized
entropy at each doubling depth. -/
theorem iterate (s : ℕ) {B : ℕ} {d : ℝ} (h : A.expands B d)
    (hB : (Fintype.card A.X)^(2^s) ≤ B) :
    (s:ℝ) * d ≤ 2 * H A.v := by
  induction s generalizing A d with
  | zero => simpa using (H_pos A.v)
  | succ s ih =>
    have hB' : Fintype.card A.double.X ^ (2^s) ≤ B := by
      change Fintype.card (A.X × A.X) ^ (2^s) ≤ B
      rw [Fintype.card_prod,← pow_two,← pow_mul,← pow_succ']
      exact hB
    have hsize : (Fintype.card A.X)^2 ≤ B :=
      (Nat.pow_le_pow_right Fintype.card_pos (show 2 ≤ 2^(s+1) by rw [pow_succ]; have := Nat.two_pow_pos s; omega)).trans hB
    have hi := ih A.double (A.expands_double h) hB'
    have ha := A.increment_bound h hsize
    push_cast
    linarith

theorem noise_exists (s : ℕ) {d : ℝ} (h : 2 * H A.v < (s:ℝ)*d) :
    ∃ W : Noise L, Fintype.card W.Ω ≤ Fintype.card A.X ^ (2^s) ∧
    H (fun p => ((A.next W).val p,(A.next W).obs p)) <
          H (fun i => (W.val i,W.obs i)) + H A.report + d := by
  have hf : ¬ A.expands (Fintype.card A.X^(2^s)) d :=
    fun hg => (not_le.mpr h) (A.iterate s hg le_rfl)
  unfold expands at hf
  push Not at hf
  obtain ⟨W,hW,hgain⟩ := hf
  exact ⟨W,(Nat.le_mul_of_pos_right _ (pow_pos Fintype.card_pos 2)).trans hW,hgain⟩

end Trial
end Erdos52.Smooth
end SourceEntropyDrop

/- Erdos52/NoiseToMoves.lean -/
section SourceNoiseToMoves
open Finset
open scoped BigOperators Classical
namespace Erdos52.Smooth
open Walk

def addLaw : Law where
  op := (· + ·)
  ok _ := True
  e := 0
  ok_e := trivial
  unit := zero_add
  closed _ _ _ _ := trivial
  assoc := add_assoc
  medial := by intros; ring
  cancel _ _ _ _ := add_right_cancel

def mulLaw : Law where
  op := (· * ·)
  ok x := 0 < x
  e := 1
  ok_e := one_pos
  unit := one_mul
  closed _ _ := mul_pos
  assoc := mul_assoc
  medial := by intros; ring
  cancel _ hu _ _ := mul_right_cancel₀ hu.ne'

variable {L : Law} {A : Finset ℚ} [Nonempty A]

def experiment (ha : ∀ x ∈ A, L.ok x) : Trial L where
  X := A
  Y := ℚ
  v := Subtype.val
  ok x := ha x.val x.property
  report p := L.op p.1.val p.2.val
  decode := id
  valid _ := rfl

def channel (ha : ∀ x ∈ A, L.ok x) (W : Noise L) :
    Channel W.Ω (A × A) (ℚ × W.Y) ℚ (ℚ × W.Y × ℚ) where
  seed i := (W.val i, W.obs i)
  symbol p := L.op p.1.val p.2.val
  out z := (L.op (W.val z.1) z.2.1.val, W.obs z.1, L.op z.2.1.val z.2.2.val)
  decode y := y.2.2
  visible _ := rfl
  fixed p i j := by
    simp only [Prod.mk.injEq, and_true]
    exact ⟨fun h => ⟨L.cancel _ (ha _ p.1.property) _ _ h.1,h.2⟩,
      fun h => ⟨congrArg (fun r => L.op r p.1.val) h.1,h.2⟩⟩

abbrev Pair (A : Finset ℚ) := (↥A × ↥A)

def SmallGain (ha : ∀ x ∈ A, L.ok x) (W : Noise L) (d : ℝ) :=
  H (channel ha W).out < H (channel ha W).seed + H (channel ha W).symbol + d

theorem gain_exists (ha : ∀ x ∈ A, L.ok x) (s : ℕ) (d : ℝ)
    (h : 2 * Real.logb 2 (A.card:ℝ) < (s:ℝ)*d) :
    ∃ W : Noise L, Fintype.card W.Ω ≤ A.card^(2^s) ∧ SmallGain ha W d := by
  have hu : H (experiment ha).v ≤ Real.logb 2 (A.card:ℝ) := by
    apply (H_bound _).trans
    change Real.logb 2 (Fintype.card A) ≤ _
    rw [Fintype.card_coe]
  obtain ⟨W,hs,hg⟩ := (experiment ha).noise_exists s
    ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_lt h)
  change Fintype.card W.Ω ≤ Fintype.card A ^ (2^s) at hs
  rw [Fintype.card_coe] at hs
  exact ⟨W,hs,hg⟩

variable {n : ℕ} {Q γ η θ ζ κ d : ℝ}

omit [Nonempty A] in
lemma extract_match {ha : ∀ x ∈ A, L.ok x} {W : Noise L}
    (p q : Pair A) (hc : (channel ha W).close Q p q)
    (hn : 0 < n) (_hQ : 0 < Q) (hgap : 16*Q ≤ (n:ℝ)^γ) :
    ∃ (D : Finset W.Ω) (g : W.Ω → W.Ω),
      (n:ℝ)^(-γ) * Fintype.card W.Ω ≤ D.card ∧ Set.InjOn g (↑D) ∧
        ∀ i ∈ D, L.op (W.val i) p.1.val = L.op (W.val (g i)) q.1.val := by
  obtain ⟨D,g,hd,hi,he⟩ := (channel ha W).matching Q p q
  refine ⟨D,g,?_,hi,fun i h => (Prod.mk.inj (he i h)).1⟩
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hn0.le,inv_mul_le_iff₀ (by positivity)]
  apply le_trans hc
  exact mul_le_mul hgap (Nat.cast_le.mpr hd) (Nat.cast_nonneg _) (by positivity)

lemma coloring {ha : ∀ x ∈ A, L.ok x} {W : Noise L} {rel : RelQ}
    (hQ : 1 < Q) (hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q)
    (hcolors : 4*Q ≤ (n:ℝ)^ζ)
    (hsize : A.card = n) (hg : SmallGain ha W d)
    (hrel : ∀ p p' q : Pair A, (channel ha W).close Q p q →
      (channel ha W).close Q p' q → rel p.1.val p'.1.val) :
    ∃ a : Cover L.op rel, a.Budget A (κ*(n:ℝ)^2) ((n:ℝ)^ζ) := by
  let f : Pair A → ℚ × ℚ := fun p => (p.1.val,p.2.val)
  have hi : Function.Injective f := fun _ _ e =>
    Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Subtype.ext (Prod.mk.inj e).2)
  have hd : ∀ z ∈ A ×ˢ A, ∃ p, f p = z := by
    rintro ⟨u,v⟩ hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩),rfl⟩
  obtain ⟨a,hb,hc⟩ := (channel ha W).make_cover (op := L.op) (rel := rel)
    f hi hd (by intros; assumption) hQ hsmall hg hrel
  rw [Fintype.card_prod,Fintype.card_coe,hsize,Nat.cast_mul,← pow_two] at hb
  exact ⟨a,hb,hc.trans hcolors⟩

theorem additive_cover {ha : ∀ x ∈ A, addLaw.ok x} {W : Noise addLaw}
    (hn : 0 < n) (hsize : A.card = n) (hQ : 1 < Q)
    (hgap : 16*Q ≤ (n:ℝ)^γ) (hη : γ+γ ≤ η)
    (hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q) (hcolors : 4*Q ≤ (n:ℝ)^ζ)
    (hg : SmallGain ha W d) :
    ∃ T : Finset ℚ, T.Nonempty ∧ T.card = Fintype.card W.Ω * Fintype.card W.Ω ∧
    ∃ a : Cover (· + ·) (shiftRel n T η), a.Budget A (κ*(n:ℝ)^2) ((n:ℝ)^ζ) := by
  obtain ⟨U,hu,hflat⟩ := Push.flatten univ W.val
  rw [card_univ] at hu
  have hpop (p q : Pair A) (hc : (channel ha W).close Q p q) :
      addOverlap U n γ (q.1.val-p.1.val) := by
    obtain ⟨D,g,hd,hi,he⟩ := extract_match p q hc hn (by linarith) hgap
    have hbound := hflat D (subset_univ _) g (q.1.val-p.1.val)
      (fun _ _ => mem_univ _) hi (by
        intro i h
        have e : W.val i + p.1.val = W.val (g i) + q.1.val := he i h
        linarith)
    unfold addOverlap
    rw [hu]
    exact hd.trans (Nat.cast_le.mpr hbound)
  obtain ⟨T,ht,ht'⟩ := Separation.pair_set U hn γ
  rw [hu] at ht
  refine ⟨T,card_pos.mp (ht.symm ▸ Nat.mul_pos Fintype.card_pos Fintype.card_pos),ht,?_⟩
  apply coloring (rel := shiftRel n T η) hQ hsmall hcolors hsize hg
  intro p p' q h h'
  have he := ht' _ _ (hpop p q h) (hpop p' q h')
  rw [show q.1.val - p.1.val - (q.1.val - p'.1.val) = p'.1.val-p.1.val by ring] at he
  exact Separation.relax hn hη he

theorem multiplicative_cover {ha : ∀ x ∈ A, mulLaw.ok x} {W : Noise mulLaw}
    (hn : 0 < n) (hsize : A.card = n) (hQ : 1 < Q)
    (hgap : 16*Q ≤ (n:ℝ)^γ) (hθ : γ+γ ≤ θ)
    (hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q) (hcolors : 4*Q ≤ (n:ℝ)^ζ)
    (hg : SmallGain ha W d) :
    ∃ Z : Finset ℚ, Z.Nonempty ∧ Positive Z ∧ Z.card = Fintype.card W.Ω * Fintype.card W.Ω ∧
    ∃ m : Cover (· * ·) (ratioRel n Z θ), m.Budget A (κ*(n:ℝ)^2) ((n:ℝ)^ζ) := by
  obtain ⟨U,hu,hpos,hflat⟩ := Push.flatten_mul univ W.val (fun i _ => W.ok i)
  rw [card_univ] at hu
  have hp (x : A) : 0 < x.val := ha _ x.property
  have hpop (p q : Pair A) (hc : (channel ha W).close Q p q) :
      mulOverlap U n γ (q.1.val/p.1.val) := by
    obtain ⟨D,g,hd,hi,he⟩ := extract_match p q hc hn (by linarith) hgap
    have hr := div_pos (hp q.1) (hp p.1)
    have hbound := hflat D (subset_univ _) g (q.1.val/p.1.val) hr
      (fun _ _ => mem_univ _) hi (by
        intro i h
        have e : W.val i * p.1.val = W.val (g i) * q.1.val := he i h
        rw [div_mul_eq_mul_div,div_eq_iff (hp p.1).ne',mul_comm]
        exact e.symm)
    refine ⟨hr,?_⟩
    rw [hu]
    exact hd.trans (Nat.cast_le.mpr hbound)
  obtain ⟨Z,hz,hzp,hz'⟩ := Push.square U hpos
  rw [hu] at hz
  refine ⟨Z,card_pos.mp (hz.symm ▸ Nat.mul_pos Fintype.card_pos Fintype.card_pos),hzp,hz,?_⟩
  apply coloring (rel := ratioRel n Z θ) hQ hsmall hcolors hsize hg
  intro p p' q h h'
  have he := hz' n hn γ _ _ (hpop p q h) (mulOverlap_inv (hpop p' q h'))
  have hi := hp q.1
  have hj := hp p.1
  have hk := hp p'.1
  rw [show q.1.val / p.1.val * (q.1.val / p'.1.val)⁻¹ = p'.1.val / p.1.val by field_simp] at he
  exact ⟨he.1, (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n from hn))
      (neg_le_neg hθ)) (Nat.cast_nonneg _)).trans he.2⟩

end Erdos52.Smooth
end SourceNoiseToMoves

/- Erdos52/Reduction.lean -/
section SourceReduction
/-!
# Integer sum-product deduced from the two arithmetic estimates and smoothing

The constants and size exponents are chosen in the required order.
No dependency on the heights of individual elements is allowed.
-/

open Finset
open scoped BigOperators Classical
namespace Erdos52
open Parameters

theorem positive_rat_reduction (hI : IntersectionEstimate)
    (hII : FixedDifferenceEstimate) (hs : SmoothCovers)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ A : Finset ℚ, n₀ ≤ A.card → Positive A →
      (A.card:ℝ)^(2-ε) < max ((sumset A).card:ℝ) ((prodset A).card:ℝ) := by
  let δ := ε / 8
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := by unfold δ; linarith
  have hde : 6 * δ ≤ ε := by unfold δ; linarith
  obtain ⟨k,hk'⟩ := exists_nat_ge (2/ε)
  have hk := (div_le_iff₀ hε).mp hk'
  obtain ⟨l,hl'⟩ := exists_nat_ge (1/δ)
  have hl := (div_le_iff₀ hd).mp hl'
  obtain ⟨κ,ρ,hκ,hκρ,hloss⟩ := choose_losses k l
  obtain ⟨η,θ,hη,hθ,hη',hθ',hθ''⟩ := choose_overlaps k hd
  obtain ⟨J,Ns,hS⟩ := hs η θ (δ/2) κ hη hθ (by positivity) hκ
  obtain ⟨N₁,h₁⟩ := hI δ hd hd1 (((k:ℝ)+1)*(η+η)) θ (by positivity) hη' hθ hθ'
    (J*2*(k+1)+J+1) (by omega)
  obtain ⟨N₂,h₂⟩ := hII δ hd hd1 (θ+θ) (by positivity) hθ'' (J*2+1) (by omega)
  obtain ⟨N₃,h₃⟩ := eventually_large (b := (l:ℝ)+1) (by positivity) hd
  obtain ⟨N₄,h₄⟩ := eventually_large (b := κ⁻¹) (by positivity)
    (show 0 < δ/2 by positivity)
  refine ⟨4 + Ns + N₁ + N₂ + N₃ + N₄, by omega, ?_⟩
  intro A hA hp
  let n := A.card
  have hn : 4 ≤ n := by unfold n; omega
  obtain ⟨T,Z,hT,hZ,hZp,ht,hz,a,m,ha,hm⟩ :=
    hS n (by unfold n; omega) A rfl hp
  obtain ⟨hinter,hfixed⟩ := auxiliary (k := k) (J := J) (n := n) (η := η)
    (θ := θ) (B := (n:ℝ)^δ) (by omega) hZ hZp ht hz
    (h₁ n (by unfold n; omega)) (h₂ n (by unfold n; omega)) (by positivity)
  have hscale : (n:ℝ)^(-(δ/2)) ≤ κ := by
    have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Real.rpow_neg hn0.le,inv_le_comm₀ (by positivity) hκ]
    exact h₄ n (by unfold n; omega)
  exact Walk.finite_bound hn rfl hp hd.le hde hl hk (h₃ n (by unfold n; omega))
    hκ.le hκρ hscale hloss hT hη.le hθ.le hinter hfixed a m ha hm

/-- Main implication. In particular the constant is uniform over *all*
nonempty finite sets of integers, including negative numbers and zero. -/
theorem integer_sum_product_of_three_inputs (hI : IntersectionEstimate)
    (hII : FixedDifferenceEstimate) (hs : SmoothCovers) : IntegerSumProduct := by
  intro ε hε hε'
  obtain ⟨N,hN,hbound⟩ := positive_rat_reduction hI hII hs hε hε'
  apply reduce_int_to_large_pos (α := 2-ε) (by linarith) (by linarith)
  refine ⟨N,hN,?_⟩
  intro A hA hpos
  let D := A.image (fun x : ℤ => (x:ℚ))
  have hsize : D.card = A.card := card_image_of_injective _ Int.cast_injective
  have hp : Positive D := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact_mod_cast hpos x hx
  have h := (hbound D (hA.trans hsize.ge) hp).le
  rw [hsize,show (sumset D).card = (sumset A).card from sumset_cast_rat_card A,
    show (prodset D).card = (prodset A).card from prodset_cast_rat_card A] at h
  exact h

end Erdos52
end SourceReduction

/- Erdos52/Smoothing.lean -/
section SourceSmoothing
/-! Uniform smoothing on the additive and positive multiplicative groups.
The witness-size exponent is chosen before the finite input and depends
only on the four prescribed tolerances. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Smooth

theorem smooth_covers : SmoothCovers := by
  intro η θ ζ κ hη hθ hζ hκ
  let a : ℝ := min (min (η/4) (θ/4)) (ζ/2)
  have ha : 0 < a := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have haη : a ≤ η/4 := (min_le_left _ _).trans (min_le_left _ _)
  have haθ : a ≤ θ/4 := (min_le_left _ _).trans (min_le_right _ _)
  have haζ : a ≤ ζ/2 := min_le_right _ _
  have hka := mul_pos hκ ha
  obtain ⟨s,hs⟩ := exists_nat_gt (8/(κ*a))
  have hs' := (div_lt_iff₀ hka).mp hs
  obtain ⟨N,hN⟩ := Parameters.eventually_large (b := 16) (by norm_num) ha
  obtain ⟨M,hM⟩ := exists_nat_ge ((2:ℝ)^(8/(κ*a)))
  refine ⟨2^s * 2, N + M + 2, ?_⟩
  intro n hn A hsize hpos
  have hn0 : 0 < n := by omega
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn' : (0:ℝ) < n := by linarith
  have hL : 0 < Real.logb 2 (n:ℝ) := Real.logb_pos (by norm_num) hn1
  have hlog : 8 ≤ κ*a * Real.logb 2 (n:ℝ) := by
    rw [mul_comm (κ*a),← div_le_iff₀ hka]
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by positivity : (0:ℝ) < (2:ℝ)^(8/(κ*a)))
      (hM.trans (show (M:ℝ) ≤ n by exact_mod_cast (show M ≤ n by omega)))
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hl
    exact hl
  let d := κ*a * Real.logb 2 (n:ℝ) / 4
  let Q := (n:ℝ)^a
  have hQ0 : 16 ≤ Q := hN n (by omega)
  have hQ : 1 < Q := by linarith
  have hgap : 16*Q ≤ (n:ℝ)^(a+a) := by
    rw [Real.rpow_add hn']
    exact mul_le_mul_of_nonneg_right hQ0 (by positivity : 0 ≤ (n:ℝ)^a)
  have hcolors : 4*Q ≤ (n:ℝ)^ζ := by
    have hle := Real.rpow_le_rpow_of_exponent_le hn1.le (show a+a ≤ ζ by linarith)
    exact (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 16)
      (by linarith : 0 ≤ Q)) hgap).trans hle
  have hsmall : 2*(d+2) ≤ κ * Real.logb 2 Q := by
    unfold Q d
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn']
    linarith
  have hdrop : 2*Real.logb 2 (A.card:ℝ) < (s:ℝ)*d := by
    rw [hsize]
    unfold d
    linarith [mul_lt_mul_of_pos_right hs' hL]
  let _ : Nonempty A := nonempty_coe_sort.mpr (card_pos.mp (hsize.symm ▸ hn0))
  have ha0 : ∀ x ∈ A, addLaw.ok x := fun _ _ => trivial
  have hm0 : ∀ x ∈ A, mulLaw.ok x := hpos
  obtain ⟨V,hV,hgV⟩ := gain_exists ha0 s d hdrop
  obtain ⟨W,hW,hgW⟩ := gain_exists hm0 s d hdrop
  obtain ⟨T,hT,hTc,c,hc⟩ := additive_cover hn0 hsize hQ hgap
    (show a+a+(a+a) ≤ η by linarith) hsmall hcolors hgV
  obtain ⟨Z,hZ,hZp,hZc,m,hm⟩ := multiplicative_cover hn0 hsize hQ hgap
    (show a+a+(a+a) ≤ θ by linarith) hsmall hcolors hgW
  rw [hsize] at hV hW
  exact ⟨T,Z,hT,hZ,hZp,hTc.le.trans (Parameters.square_bound hV),
    hZc.le.trans (Parameters.square_bound hW),c,m,hc,hm⟩

/-- The full arithmetic-to-combinatorial reduction, with smoothing proved. -/
theorem integer_sum_product_of_two_estimates
    (hI : IntersectionEstimate) (hII : FixedDifferenceEstimate) : IntegerSumProduct :=
  integer_sum_product_of_three_inputs hI hII smooth_covers

end Erdos52
end SourceSmoothing

/- Erdos52/FixedDifference.lean -/
section SourceFixedDifference
/-! Estimate II from the nondegenerate correlated entropy inequality,
including the quantifiers over the auxiliary size exponent. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
namespace Path

lemma logarithm_grows {b : ℝ} (C : ℝ) (hb : 0 < b) :
    ∃ M : ℕ, ∀ n ≥ M, C ≤ b * Real.logb 2 (n:ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_ge ((2:ℝ)^(C/b))
  refine ⟨M,fun n hn => ?_⟩
  rw [mul_comm,← div_le_iff₀ hb]
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : (0:ℝ) < (2:ℝ)^(C/b)) (hM.trans (Nat.cast_le.mpr hn))
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hl

theorem records (hce : CorrelatedEntropy) (k : ℕ) (hk : 1 ≤ k)
    {θ : ℝ} (ht : 0 < θ) (J : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
      RecordAt (mulOverlap Z n θ) k ((n:ℝ)^(3*k*θ)) := by
  let ε := θ / (2*(3*θ+J))
  have ht' : 0 < 2*(3*θ+(J:ℝ)) := by positivity
  have hε : 0 < ε := div_pos ht ht'
  have hε1 : ε < 1 := (div_lt_iff₀ ht').mpr (by linarith [Nat.cast_nonneg (α := ℝ) J])
  have hkey : ε * (2*(3*θ+(J:ℝ))) = θ := div_mul_cancel₀ _ ht'.ne'
  obtain ⟨C,_,hC⟩ := hce k hk ε hε hε1
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨M,hM⟩ := logarithm_grows (b := (k:ℝ)*θ/2) C (by positivity)
  refine ⟨M+2,?_⟩
  intro n hn Z hZ hp hsize a E hu
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  by_cases he : E.Nonempty
  · have he0 : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr he)
    have hv := log_record hn' hZ hp he hε.le hC hu
    have hz : Real.logb 2 (Z.card:ℝ) ≤ (J:ℝ)*Real.logb 2 n := by
      have hm : (Z.card:ℝ) ≤ (n:ℝ)^J := by exact_mod_cast hsize
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (Nat.cast_pos.mpr (card_pos.mpr hZ)) hm
      rwa [Real.logb_pow] at hl
    apply (Real.logb_le_logb (b := 2) (by norm_num) he0 (by positivity)).mp
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn0]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hε1)
    have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hk'.le) hε.le
    have hbudget := congrArg (fun t : ℝ => t*(k:ℝ)*Real.logb 2 n) hkey
    linarith [hM n (by omega)]
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    positivity

end Path

theorem fixed_difference_of_correlated (hce : CorrelatedEntropy) : FixedDifferenceEstimate := by
  intro δ hδ _ θ ht hθ J _
  obtain ⟨m,hm⟩ := exists_nat_gt (4/δ)
  have hlen := (div_lt_iff₀ hδ).mp hm
  have hmargin : 1 + 3*((m+1:ℕ):ℝ)*θ < δ/2*((m+1:ℕ):ℝ) := by
    have h := mul_lt_mul_of_pos_left hθ (by positivity : (0:ℝ) < ((m+1:ℕ):ℝ))
    push_cast at *
    linarith
  obtain ⟨N,hN⟩ := Path.records hce (m+1) (by omega) ht J
  obtain ⟨M,hM⟩ := Parameters.eventually_large (b := 4 + 2*2^m)
    (by positivity) (show 0 < δ/2 by positivity)
  refine ⟨M+N+2,?_⟩
  intro n hn Z hZ hp hsize
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hd := hM n (by omega)
  apply Path.fixed_of_record (d := (n:ℝ)^(δ/2)) (m := m) (by linarith) ?_ ?_ ?_
    (hN n (by omega) Z hZ hp hsize)
  · have h4 : 4 ≤ (n:ℝ)^(δ/2) := by linarith [show (0:ℝ) ≤ 2*2^m by positivity]
    apply (mul_le_mul_of_nonneg_right h4 (by positivity)).trans
    rw [← Real.rpow_add hn0,add_halves]
  · positivity
  · have hh := Real.rpow_lt_rpow_of_exponent_lt hn1 hmargin
    rwa [Real.rpow_add hn0, Real.rpow_one, Real.rpow_mul_natCast hn0.le] at hh

theorem integer_sum_product_of_intersection_and_entropy
    (hI : IntersectionEstimate) (hce : CorrelatedEntropy) : IntegerSumProduct :=
  integer_sum_product_of_two_estimates hI (fixed_difference_of_correlated hce)

end Erdos52
end SourceFixedDifference

/- Erdos52/CorrelatedEntropy.lean -/
section SourceCorrelatedEntropy
/-! Correlated entropy on a nondegenerate rational equation from a
common-prime covering estimate. Both inductions preserve a constant
independent of the coefficients and the probability space. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
namespace Equation
open Erdos52.Path Erdos52.Split

lemma bound_mono {r : ℕ} {ε C D : ℝ} (h : Bound r ε C) (hc : C ≤ D) :
    Bound r ε D :=
  fun Ω μ X Y hx => (h Ω μ X Y hx).trans hc

lemma uniform_smaller {r : ℕ} {ε : ℝ}
    (ih : ∀ d < r, 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧ Bound d ε C) :
    ∃ M : ℝ, 0 ≤ M ∧ Smaller r ε M := by
  choose! f _hf hh using ih
  refine ⟨∑ d ∈ range r, |f d|,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro d hd hl
  exact bound_mono (hh d hl hd) ((le_abs_self _).trans
    (single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hl)))

theorem uniform_bound (gp : CommonPrimeSupportGeneralPosition)
    {ε : ℝ} (he : 0 < ε) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ Bound r ε C := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr' : r = 1
    · subst r
      exact ⟨0,le_rfl,one_dimensional he.le⟩
    obtain ⟨M,hM,sm⟩ := uniform_smaller ih
    let δ := min (Rare.threshold ε) (1/2)
    have hδ : 0 < δ := lt_min (Rare.threshold_pos he) (by norm_num)
    have hδ' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨b,hb,hb'⟩ := relation_mass gp r (by omega) hδ hδ'.le
    let C := 2/(b/(2:ℝ)^r) + (M+M)
    refine ⟨C,by unfold C; positivity,?_⟩
    intro Ω μ X Y hv
    suffices claim : ∀ q : ℕ, ∀ ν : FinDist Ω, ν.supp.card ≤ q →
        (∀ i ∈ ν.supp, Valid (X i)) → loss ε ν X Y ≤ C from
      claim μ.supp.card μ le_rfl hv
    intro q
    induction q using Nat.strong_induction_on with
    | h q hq =>
      intro ν hsize hx
      have low : lower ν X Y ε C := by
        intro ν' hs hl
        exact hq ν'.supp.card (hl.trans_le hsize) ν' le_rfl (fun i hi => hx i (hs hi))
      by_cases hd : ∀ p ∈ primes ν X, δ ≤ ν.prob (fun i => p ∈ primeSupp (X i))
      · obtain ⟨a,ha,hm⟩ := hb' Ω ν X hx hd
        exact common_primes ν X Y he.le sm hx low hb le_rfl ha hm
      · push Not at hd
        obtain ⟨p,hp,hl⟩ := hd
        exact rare_prime ν X Y he low hp (hl.le.trans (min_le_left _ _)) (hl.trans hδ')

end Equation

open Erdos52.Path Erdos52.Equation

/-- The coefficient-two estimate in the manuscript, in valuation coordinates. -/
theorem correlated_entropy_sharp (gp : CommonPrimeSupportGeneralPosition)
    (r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Vec r) (μ : FinDist (Vec r × Lattice r)),
      (∀ x ∈ (μ.map Prod.fst).supp, IsNonDegenerate a x) →
      (1-ε) * (entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd)) -
        2 * mutualInfo μ - C ≤ entropy (μ.map (fun p => tupleValVec p.1 + p.2)) := by
  obtain ⟨C,hC,hb⟩ := uniform_bound gp he r hr
  exact ⟨C,hC,entropy_of_bound he.le hb⟩

theorem correlated_of_common_support (gp : CommonPrimeSupportGeneralPosition) :
    CorrelatedEntropy := by
  intro r hr ε he _
  obtain ⟨C,hC,h⟩ := correlated_entropy_sharp gp r hr he
  exact ⟨C,hC,h⟩

theorem fixed_difference_of_common_support (gp : CommonPrimeSupportGeneralPosition) :
    FixedDifferenceEstimate :=
  fixed_difference_of_correlated (correlated_of_common_support gp)

theorem integer_sum_product_of_intersection_and_cover
    (hI : IntersectionEstimate) (gp : CommonPrimeSupportGeneralPosition) : IntegerSumProduct :=
  integer_sum_product_of_two_estimates hI (fixed_difference_of_common_support gp)

end Erdos52
end SourceCorrelatedEntropy

/- Erdos52/RecordEntropy.lean -/
section SourceRecordEntropy
/-! Several successive nondegenerate equations with coefficients chosen
after seeing earlier blocks. The loss in entropy is uniform in the maps,
the coefficients and the finite probability space. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Record
open Erdos52.Path Erdos52.Split Erdos52.Equation
noncomputable section

def Data : List ℕ → Type
 | [] => Unit
 | k::l => Vec k × Data l

def Values : List ℕ → Type
 | [] => Unit
 | k::l => Lattice k × Values l

def shift : (l : List ℕ) → Data l → Values l → Values l
 | [], _, _ => ()
 | _::l, x, y => (tupleValVec x.1 + y.1, shift l x.2 y.2)

/-- Coefficients in a later equation can depend on the exact values of
all earlier blocks. Every accepted tuple must be nondegenerate. -/
def Equations : (l : List ℕ) → (Data l → Prop) → Prop
 | [], _ => True
 | k::l, P => 1 ≤ k ∧ (∃ a : Vec k, ∀ u : Vec k, ∀ v : Data l,
     P (u,v) → IsNonDegenerate a u) ∧
     ∀ u : Vec k, Equations l (fun v => P (u,v))

lemma shift_left (l : List ℕ) (x : Data l) : Function.Injective (shift l x) := by
  induction l with
  | nil =>
    change Unit at x
    intro u v _
    change Unit at u v
    exact (Subsingleton.elim (α := Unit) u v)
  | cons k l ih =>
    change Vec k × Data l at x
    change Function.Injective (fun v : Lattice k × Values l =>
      (tupleValVec x.1 + v.1,shift l x.2 v.2))
    intro u v e
    exact Prod.ext (add_left_cancel (Prod.mk.inj e).1) (ih x.2 (Prod.mk.inj e).2)

variable {ε C : ℝ}

def Controls (l : List ℕ) (ε C : ℝ) : Prop :=
  ∀ (P : Data l → Prop), Equations l P → ∀ (Ω : Type) (μ : FinDist Ω)
    (X : Ω → Data l) (Y : Ω → Values l),
    (∀ i ∈ μ.supp, P (X i)) → cost ε μ X Y (fun i => shift l (X i) (Y i)) ≤ C

lemma empty_control (he : 0 < ε) : Controls [] ε 0 := by
  intro _ _ Ω μ X Y _
  change Ω → Unit at X Y
  have hj : H μ (pair X Y) ≤ H μ Y :=
    project μ _ _ (fun y => ((),y)) (fun _ _ => rfl)
  have hp : H μ Y ≤ H μ (fun _ : Ω => ()) :=
    project μ _ _ (fun _ => ()) (fun _ _ => rfl)
  have hu : 0 ≤ H μ X := entropy_nonneg _
  have hv : 0 ≤ H μ Y := entropy_nonneg _
  change cost ε μ X Y (fun _ : Ω => ()) ≤ 0
  unfold cost
  have hn (x y z w : ℝ) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : 0 ≤ w) (h4 : 0 ≤ y) :
      2*x - (1+ε)*(w+y) - z ≤ 0 := by linarith [mul_nonneg he.le (add_nonneg h3 h4)]
  exact hn _ _ _ _ hj hp hu hv

lemma cons_control {k : ℕ} {l : List ℕ} {M : ℝ} (he : 0 < ε)
    (ha : 1 ≤ k → Bound k ε M) (hb : Controls l ε C) : Controls (k::l) ε (M+C) := by
  intro P h Ω μ X Y hx
  change (Vec k × Data l) → Prop at P
  change Ω → Vec k × Data l at X
  change Ω → Lattice k × Values l at Y
  obtain ⟨hk,⟨a,hnd⟩,ht⟩ := h
  let K := fun i => ((X i).1,(Y i).1)
  let g := fun v : Vec k × Lattice k => tupleValVec v.1 + v.2
  let Z := fun i => (g (K i),shift l (X i).2 (Y i).2)
  change cost ε μ X Y Z ≤ _
  apply (by_pair μ X Y Z he.le K g Prod.fst Prod.fst Prod.fst
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).trans
  apply add_le_add
  · exact scale_bound he.le (ha hk) μ (Prod.fst ∘ K) (Prod.snd ∘ K) a
      (fun i hi => hnd _ _ (hx i hi))
  · apply avg_le
    intro b hb'
    let ν := given μ K b
    have hfix (i : Ω) (hi : i ∈ ν.supp) : K i = b := ((given_mem μ K hb').mp hi).2
    have hsmall (i : Ω) (hi : i ∈ ν.supp) : P (b.1,(X i).2) := by
      rw [← hfix i hi]
      exact hx i ((given_mem μ K hb').mp hi).1
    apply le_trans _ (hb _ (ht b.1) Ω ν (Prod.snd ∘ X) (Prod.snd ∘ Y) hsmall)
    refine reindex ν X Y Z he.le _ _ _ ?_ ?_ ?_
    · intro i hi j hj
      exact ⟨fun e => congrArg Prod.snd e,
        fun e => Prod.ext (Prod.mk.inj ((hfix i hi).trans (hfix j hj).symm)).1 e⟩
    · intro i hi j hj
      exact ⟨fun e => congrArg Prod.snd e,
        fun e => Prod.ext (Prod.mk.inj ((hfix i hi).trans (hfix j hj).symm)).2 e⟩
    · exact fun _ _ _ _ e => congrArg Prod.snd e

theorem uniform (gp : CommonPrimeSupportGeneralPosition) (he : 0 < ε) (l : List ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Controls l ε C := by
  induction l with
  | nil => exact ⟨0,le_rfl,empty_control he⟩
  | cons k l ih =>
    obtain ⟨C,hC,hb⟩ := ih
    by_cases h : 1 ≤ k
    · obtain ⟨M,hM,ha⟩ := uniform_bound gp he k h
      exact ⟨M+C,add_nonneg hM hC,cons_control he (fun _ => ha) hb⟩
    · exact ⟨0,le_rfl,fun _ hP => (h hP.1).elim⟩

end
end Erdos52.Record
end SourceRecordEntropy

/- Erdos52/RecordTransfer.lean -/
section SourceRecordTransfer
/-! Only the volume loss of the original witnesses enters the exponent.
The two terminal encodings need not be injective separately. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Record
open Erdos52.Path Erdos52.Split
noncomputable section

variable {Ω A B C' : Type} {l : List ℕ} {ε C q : ℝ}

lemma processing (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C')
    (g : B → C') (h : ∀ i ∈ μ.supp, Z i = g (Y i)) :
    H μ (pair X Y) - H μ Y ≤ H μ (pair X Z) - H μ Z := by
  have he := condEntropy_le_of_map_snd (μ.map (pair X Y)) g
  unfold condEntropy at he
  simp only [entropy_map_comp] at he
  rw [congr_H μ Z (g ∘ Y) h,congr_H μ (pair X Z) (pair X (g ∘ Y))
    (fun i hi => Prod.ext rfl (h i hi))]
  exact he

lemma lower_joint {F : Finset Ω} (hf : F.Nonempty) (X : Ω → A) (Y : Ω → B)
    (hi : Set.InjOn (pair X Y) (↑F : Set Ω)) :
    Real.logb 2 (F.card:ℝ) ≤ H (FinDist.uniform F hf) (pair X Y) := by
  have he := determined (FinDist.uniform F hf) id (pair X Y)
    (fun _ h _ h' e => hi h h' e)
  have hid : H (FinDist.uniform F hf) id = Real.logb 2 (F.card:ℝ) := by
    unfold H
    rw [entropy_map_of_injective _ Function.injective_id,entropy_uniform]
  rwa [hid] at he

lemma lower_conditional {F : Finset Ω} (hf : F.Nonempty) {S : Finset B}
    (X : Ω → A) (Y : Ω → B) (Z : Ω → C') (g : B → C')
    (hi : Set.InjOn (pair X Y) (↑F : Set Ω)) (hs : ∀ i ∈ F, Y i ∈ S)
    (h : ∀ i ∈ F, Z i = g (Y i)) :
    Real.logb 2 (F.card:ℝ) - Real.logb 2 (S.card:ℝ) ≤
      H (FinDist.uniform F hf) (pair X Z) - H (FinDist.uniform F hf) Z :=
  (sub_le_sub (lower_joint hf X Y hi) (uniform_map_bound hf Y hs)).trans
    (processing _ X Y Z g h)

theorem transfer (he : 0 ≤ ε) (hc : Controls l ε C)
    {P : Data l → Prop} (heq : Equations l P) {F : Finset Ω} (hf : F.Nonempty)
    (X : Ω → Data l) (Y Z : Ω → Values l)
    (hx : ∀ i ∈ F, P (X i)) (hz : ∀ i ∈ F, Z i = shift l (X i) (Y i))
    {L V : ℝ} (hX : H (FinDist.uniform F hf) X ≤ L)
    (hY : H (FinDist.uniform F hf) Y ≤ V)
    (hy : L-q ≤ H (FinDist.uniform F hf) (pair X Y) - H (FinDist.uniform F hf) Y)
    (hp : L-q ≤ H (FinDist.uniform F hf) (pair X Z) - H (FinDist.uniform F hf) Z) :
    (1-ε)*L ≤ 2*q + ε*V + C := by
  let μ := FinDist.uniform F hf
  have hh := hc P heq Ω μ X Y hx
  unfold Split.cost at hh
  rw [← congr_H μ Z _ hz] at hh
  have hj : H μ (pair X Z) ≤ H μ (pair X Y) := by
    apply determined
    intro i hi j hj e
    apply Prod.ext (Prod.mk.inj e).1
    change Z i = Z j
    rw [hz i hi,hz j hj,(Prod.mk.inj e).1,(Prod.mk.inj e).2]
  dsimp [μ] at hh hj
  linarith [mul_le_mul_of_nonneg_left (add_le_add hX hY) he]

/-- Counting form of the record bound. A label i carries the record
x i. For every admissible pair (i,v), the new witness w(i,v) determines
the translated record of the old witness. -/
theorem incidence_record (he : 0 ≤ ε) (hc : Controls l ε C)
    {P : Data l → Prop} (heq : Equations l P)
    {E : Finset A} {S : Finset B} {F : Finset (A × B)} (hf : F.Nonempty)
    (x : A → Data l) (y z : B → Values l) (w : A × B → B)
    (hi : Set.InjOn x (↑E : Set A)) (hx : ∀ i ∈ E, P (x i))
    (ha : ∀ i ∈ F, i.1 ∈ E) (hb : ∀ i ∈ F, i.2 ∈ S) (hw : ∀ i ∈ F, w i ∈ S)
    (hinj : ∀ i ∈ F, ∀ j ∈ F, i.1 = j.1 → w i = w j → i = j)
    (hshift : ∀ i ∈ F, z (w i) = shift l (x i.1) (y i.2))
    (hvol : Real.logb 2 (E.card:ℝ) + Real.logb 2 (S.card:ℝ) - q ≤ Real.logb 2 (F.card:ℝ)) :
    (1-ε)*Real.logb 2 (E.card:ℝ) ≤ 2*q + ε*Real.logb 2 (S.card:ℝ) + C := by
  let X := fun i : A × B => x i.1
  have hu : Real.logb 2 (E.card:ℝ)-q ≤ Real.logb 2 (F.card:ℝ)-Real.logb 2 (S.card:ℝ) := by
    linarith
  apply transfer he hc heq hf X (y ∘ Prod.snd) (z ∘ w) (fun i h => hx _ (ha i h)) hshift
  · exact (project _ X Prod.fst x (fun _ _ => rfl)).trans (uniform_map_bound hf Prod.fst ha)
  · exact (project _ _ Prod.snd y (fun _ _ => rfl)).trans (uniform_map_bound hf Prod.snd hb)
  · apply hu.trans (lower_conditional hf X Prod.snd _ y _ hb (fun _ _ => rfl))
    intro i h j h' e
    exact Prod.ext (hi (ha i h) (ha j h') (Prod.mk.inj e).1) (Prod.mk.inj e).2
  · apply hu.trans (lower_conditional hf X w _ z _ hw (fun _ _ => rfl))
    intro i h j h' e
    exact hinj i h j h' (hi (ha i h) (ha j h') (Prod.mk.inj e).1) (Prod.mk.inj e).2

end
end Erdos52.Record
end SourceRecordTransfer

/- Erdos52/JointRecords.lean -/
section SourceJointRecords
/-! Bounds on successive records. Use the same t old and new witnesses
throughout the record, even if it has many blocks. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Record
open Erdos52.Path Erdos52.Split
noncomputable section

variable {A : Type} {t n J : ℕ} {l : List ℕ} {ε C θ ζ : ℝ}
    {Z : Finset ℚ} {E : Finset A}

def cube (Z : Finset ℚ) (t : ℕ) : Finset (Lattice t) :=
  Fintype.piFinset fun _ => Z.image valVec

def available (Z : Finset ℚ) (g : Vec t) : Finset (Lattice t) :=
  Fintype.piFinset fun j => hit (Z.image valVec) (valVec (g j))

lemma cube_card (hp : Positive Z) (t : ℕ) : (cube Z t).card = Z.card^t := by
  rw [cube,Fintype.card_piFinset]
  simp [val_image_card hp]

lemma available_card (hp : Positive Z) (g : Vec t) (h : ∀ j, mulOverlap Z n θ (g j)) :
    ((n:ℝ)^(-θ)*Z.card)^t ≤ (available Z g).card := by
  rw [available,Fintype.card_piFinset,Nat.cast_prod]
  have h1 := prod_le_prod₀ (s := univ) (fun _ _ => by positivity : ∀ j : Fin t, j ∈ univ →
      0 ≤ (n:ℝ)^(-θ)*Z.card) (fun j _ => single_hit hp (h j))
  simpa only [prod_const,card_univ,Fintype.card_fin] using h1

lemma endpoints {g : Vec t} {v : Lattice t} (h : v ∈ available Z g) :
    v ∈ cube Z t ∧ tupleValVec g + v ∈ cube Z t := by
  have hs := Fintype.mem_piFinset.mp h
  exact ⟨Fintype.mem_piFinset.mpr (fun i => (mem_filter.mp (hs i)).1),
    Fintype.mem_piFinset.mpr (fun i => (mem_filter.mp (hs i)).2)⟩

def samples (E : Finset A) (Z : Finset ℚ) (g : A → Vec t) :=
  (E ×ˢ cube Z t).filter fun p => p.2 ∈ available Z (g p.1)

lemma samples_lower [DecidableEq A] (hp : Positive Z) (g : A → Vec t)
    (h : ∀ i ∈ E, ∀ j, mulOverlap Z n θ (g i j)) :
    (E.card:ℝ)*((n:ℝ)^(-θ)*Z.card)^t ≤ (samples E Z g).card := by
  have he := card_eq_sum_card_fiberwise (f := Prod.fst) (s := samples E Z g) (t := E)
    (fun _ hu => (mem_product.mp (mem_filter.mp hu).1).1)
  rw [he,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => (available_card hp _ (h i hi)).trans (Nat.cast_le.mpr ?_)
  apply card_le_card_of_injOn (fun v => (i,v))
  · intro v hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,(endpoints hv).1⟩,hv⟩,rfl⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2

theorem log_bound (he : 0 ≤ ε) (hc : Controls l ε C) {P : Data l → Prop}
    (heq : Equations l P) (hn : 0 < (n:ℝ)) (hz : Z.Nonempty) (hp : Positive Z)
    (hne : E.Nonempty) (g : A → Vec t) (h : ∀ i ∈ E, ∀ j, mulOverlap Z n θ (g i j))
    (x : A → Data l) (y z : Lattice t → Values l)
    (hi : Set.InjOn x (↑E : Set A)) (hx : ∀ i ∈ E, P (x i))
    (hm : ∀ i ∈ E, ∀ v, z (tupleValVec (g i) + v) = shift l (x i) (y v)) :
    (1-ε)*Real.logb 2 (E.card:ℝ) ≤
      2*((t:ℝ)*θ*Real.logb 2 n) + ε*((t:ℝ)*Real.logb 2 Z.card) + C := by
  have h1 : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have h2 : (0:ℝ) < Z.card := Nat.cast_pos.mpr (card_pos.mpr hz)
  have hs := samples_lower hp g h
  have h3 : 0 < (E.card:ℝ)*((n:ℝ)^(-θ)*Z.card)^t := by positivity
  have hf := card_pos.mp (Nat.cast_pos.mp (h3.trans_le hs))
  have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) h3 hs
  rw [Real.logb_mul h1.ne' (by positivity),Real.logb_pow,Real.logb_mul (by positivity) h2.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hn] at hh
  have hcube : Real.logb 2 ((cube Z t).card:ℝ) = (t:ℝ)*Real.logb 2 Z.card := by
    rw [cube_card hp,Nat.cast_pow,Real.logb_pow]
  let w := fun p : A × Lattice t => tupleValVec (g p.1)+p.2
  have ha : ∀ p ∈ samples E Z g, p.1 ∈ E := fun _ hh => (mem_product.mp (mem_filter.mp hh).1).1
  rw [← hcube]
  refine incidence_record he hc heq hf x y z w hi hx ha
    (fun _ h => (mem_product.mp (mem_filter.mp h).1).2)
    (fun _ h => (endpoints (mem_filter.mp h).2).2) ?_ (fun p h => hm p.1 (ha p h) p.2) ?_
  · intro i _ j _ he hw
    unfold w at hw
    rw [he] at hw
    exact Prod.ext he (add_left_cancel hw)
  · rw [hcube]
    linarith

/-- The exponent loss counts t input variables. It is independent of the
number and sizes of the equation blocks and of the exponent J. -/
theorem count (gp : CommonPrimeSupportGeneralPosition) (l : List ℕ) (t J : ℕ)
    (ht : 0 ≤ θ) (hzeta : 0 < ζ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
      ∀ (A : Type) (E : Finset A) (g : A → Vec t), (∀ i ∈ E, ∀ j, mulOverlap Z n θ (g i j)) →
      ∀ P : Data l → Prop, Equations l P →
      ∀ (x : A → Data l) (y z : Lattice t → Values l),
      Set.InjOn x (↑E : Set A) → (∀ i ∈ E, P (x i)) →
      (∀ i ∈ E, ∀ v, z (tupleValVec (g i) + v) = shift l (x i) (y v)) →
      (E.card:ℝ) ≤ (n:ℝ)^(2*t*θ+ζ) := by
  let b := 2*t*θ+ζ
  have hb : 0 < b := by unfold b; positivity
  let ε := ζ/(2*(b+t*J))
  have hden : 0 < 2*(b+t*J) := by positivity
  have he : 0 < ε := div_pos hzeta hden
  have he1 : ε < 1 := by
    apply (div_lt_iff₀ hden).mpr
    unfold b
    linarith [show (0:ℝ) ≤ t*θ by positivity,show (0:ℝ) ≤ (t:ℝ)*J by positivity]
  have hkey : ε*(2*(b+t*J)) = ζ := div_mul_cancel₀ _ hden.ne'
  obtain ⟨C,_,hc⟩ := uniform gp he l
  obtain ⟨M,hM⟩ := logarithm_grows (b := ζ/2) C (by positivity)
  refine ⟨M+2,?_⟩
  intro n hn Z hz hp hsize A E g h P heq x y z hi hx hm
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hne : E.Nonempty
  · have hl := log_bound he.le hc heq hn0 hz hp hne g h x y z hi hx hm
    have hz' := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr hz))
      (show (Z.card:ℝ) ≤ (n:ℝ)^J by exact_mod_cast hsize)
    rw [Real.logb_pow] at hz'
    have hd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg t)) he.le
    apply (Real.logb_le_logb (b := 2) (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr hne))
      (by positivity)).mp
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn0]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr he1)
    have hh := congrArg (fun q => q*Real.logb 2 n) hkey
    unfold b at hh
    linarith [hM n (by omega)]
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
    positivity

end
end Erdos52.Record
end SourceJointRecords

/- Erdos52/ValuationCells.lean -/
section SourceValuationCells
/-! A weighted count of valuation patterns. Within a valuation cell, two
different children cannot both contain more than half the candidates.
For a fixed endpoint the radii where its child is small have a geometric
weight bound. No choice of a common denominator is required. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
noncomputable section

abbrev Pool := ℚ → Finset ℚ

def agree (p : ℕ) (t : ℤ) (x y : ℚ) := x = y ∨ t ≤ padicValRat p (y-x)

variable {p : ℕ} {t u : ℤ} {x y z : ℚ} {s α : ℝ} {C : Pool}

lemma agree_refl (p : ℕ) (t : ℤ) (x : ℚ) : agree p t x x := Or.inl rfl

lemma agree_comm (h : agree p t x y) : agree p t y x := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rwa [← neg_sub y x,padicValRat.neg])

lemma agree_trans (hp : p.Prime) (h : agree p t x y) (h' : agree p t y z) :
    agree p t x z := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases he : x = z
  · exact Or.inl he
  rcases h with he'|h
  · exact he' ▸ h'
  rcases h' with he'|h'
  · exact he' ▸ Or.inr h
  right
  have hz : z-y+(y-x) ≠ 0 := by rw [sub_add_sub_cancel]; exact sub_ne_zero.mpr (Ne.symm he)
  have hd := padicValRat.min_le_padicValRat_add (p := p) hz
  rw [sub_add_sub_cancel] at hd
  exact (le_min h' h).trans hd

def pool (C : Pool) (p : ℕ) (t : ℤ) (x : ℚ) := (C x).filter (agree p t x)

lemma pool_mono (C : Pool) (p : ℕ) (x : ℚ) (h : t ≤ u) :
    pool C p u x ⊆ pool C p t x := by
  intro y hy
  obtain ⟨hy,hz⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,hz.imp_right (fun ht => h.trans ht)⟩

lemma pool_equal (hp : p.Prime) (h : agree p t x y) (hc : C x = C y) :
    pool C p t x = pool C p t y := by
  ext z
  simp only [pool,mem_filter,hc]
  exact and_congr_right' ⟨agree_trans hp (agree_comm h),agree_trans hp h⟩

def light (C : Pool) (p : ℕ) (t : ℤ) (x : ℚ) :=
  2*(pool C p (t+1) x).card ≤ (pool C p t x).card

lemma light_side (hp : p.Prime) (hc : C x = C y) (hne : x ≠ y)
    (he : padicValRat p (y-x) = t) :
    light C p t x ∨ light C p t y := by
  have h := pool_equal hp (Or.inr he.ge : agree p t x y) hc
  have hdis : Disjoint (pool C p (t+1) x) (pool C p (t+1) y) := by
    apply disjoint_left.mpr
    intro z hx hy
    have he' := agree_trans hp (mem_filter.mp hx).2 (agree_comm (mem_filter.mp hy).2)
    have := he'.resolve_left hne
    omega
  have hs : pool C p (t+1) x ∪ pool C p (t+1) y ⊆ pool C p t x := by
    apply union_subset (pool_mono _ _ _ (by omega))
    rw [h]
    exact pool_mono _ _ _ (by omega)
  have hh := card_le_card hs
  rw [card_union_of_disjoint hdis] at hh
  unfold light
  rw [← h]
  omega

def charge (C : Pool) (p : ℕ) (α : ℝ) (x : ℚ) (t : ℤ) :=
  if light C p t x then ((pool C p t x).card:ℝ)^α else 0

def factor (α : ℝ) := (2:ℝ)^α / ((2:ℝ)^α - 1)

lemma factor_id (hα : 0 < α) : factor α * ((2:ℝ)^α - 1) = (2:ℝ)^α :=
  div_mul_cancel₀ _ (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)).ne'

lemma factor_pos (hα : 0 < α) : 0 < factor α :=
  div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα))

lemma charge_sum_aux (hα : 0 < α) (C : Pool) (p : ℕ) (x : ℚ) (V : Finset ℤ)
    (hs : 0 ≤ s) (h : ∀ t ∈ V, ((pool C p t x).card:ℝ) ≤ s) :
    ∑ t ∈ V, charge C p α x t ≤ factor α * s^α := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    by_cases hv : V.Nonempty
    · let t := V.min' hv
      have ht : t ∈ V := min'_mem _ _
      rw [← add_sum_erase _ _ ht,charge]
      split
      · next hl =>
        have hsmall (u : ℤ) (hu : u ∈ V.erase t) : ((pool C p u x).card:ℝ) ≤ s/2 := by
          obtain ⟨hn,hu⟩ := mem_erase.mp hu
          have hle : t ≤ u := min'_le _ _ hu
          have hsub := card_le_card (pool_mono C p x (by omega : t+1 ≤ u))
          unfold light at hl
          have hle' : 2*((pool C p u x).card:ℝ) ≤ (pool C p t x).card := by
            exact_mod_cast (Nat.mul_le_mul_left 2 hsub).trans hl
          linarith [h t ht]
        have htail := ih _ (erase_ssubset ht) (s := s/2) (by positivity) hsmall
        apply (add_le_add (Real.rpow_le_rpow (by positivity) (h t ht) hα.le) htail).trans
        rw [Real.div_rpow hs (by norm_num),← mul_div_assoc,← le_sub_iff_add_le',
          div_le_iff₀ (by positivity)]
        linarith [congrArg (fun z => z*s^α) (factor_id hα)]
      · rw [zero_add]
        exact ih _ (erase_ssubset ht) hs (fun u hu => h u (mem_of_mem_erase hu))
    · rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
      exact mul_nonneg (factor_pos hα).le (by positivity)

lemma charge_sum (hα : 0 < α) (C : Pool) (p : ℕ) (x : ℚ) (V : Finset ℤ) :
    ∑ t ∈ V, charge C p α x t ≤ factor α * ((C x).card:ℝ)^α :=
  charge_sum_aux hα C p x V (by positivity)
    (fun _ _ => Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

end
end Erdos52.Digits
end SourceValuationCells

/- Erdos52/PatternMass.lean -/
section SourcePatternMass
/-! Squared matching counts over valuations visible on specified primes. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
noncomputable section

variable {S T E : Finset ℚ} {C : Pool} {p : ℕ} {t : ℤ} {α : ℝ}

def weight (C : Pool) (α : ℝ) (S : Finset ℚ) :=
  ∑ x ∈ S, ((C x).card:ℝ)^α

def small (C : Pool) (p : ℕ) (t : ℤ) (S : Finset ℚ) := S.filter (light C p t)

lemma weight_pos (C : Pool) (α : ℝ) (S : Finset ℚ) : 0 ≤ weight C α S :=
  sum_nonneg (fun _ _ => by positivity)

lemma weight_card (hα : 0 < α) (hc : ∀ x ∈ S, x ∈ C x) : (S.card:ℝ) ≤ weight C α S := by
  rw [← mul_one (S.card:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  exact Real.one_le_rpow (by exact_mod_cast
    (show 1 ≤ (C x).card from card_pos.mpr ⟨x,hc x hx⟩)) hα.le

lemma weight_le (hα : 0 < α) (C : Pool) (p : ℕ) (t : ℤ) (S : Finset ℚ) :
    weight (pool C p t) α S ≤ weight C α S :=
  sum_le_sum fun _ _ => Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hα.le

lemma light_weight (hα : 0 < α) (C : Pool) (p : ℕ) (S : Finset ℚ) (V : Finset ℤ) :
    ∑ t ∈ V, weight (pool C p t) α (small C p t S) ≤ factor α * weight C α S := by
  simp only [weight,small,sum_filter]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun x _ => charge_sum hα C p x V

def matchers (S T : Finset ℚ) (h : ℚ) := S.filter fun x => x+h ∈ T

def energy (S T E : Finset ℚ) :=
  ∑ h ∈ E, ((matchers S T h).card:ℝ)^2

def Coherent (C : Pool) (S T E : Finset ℚ) : Prop :=
  ∀ h ∈ E, ∀ x ∈ S, x+h ∈ T → C x = C (x+h)

lemma match_bound (S T : Finset ℚ) (h : ℚ) :
    ((matchers S T h).card:ℝ)^2 ≤ (S.card:ℝ)*T.card := by
  have h1 : (matchers S T h).card ≤ S.card := card_le_card (filter_subset _ _)
  have h2 : (matchers S T h).card ≤ T.card :=
    card_le_card_of_injOn (· + h) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => add_right_cancel h)
  rw [pow_two]
  exact_mod_cast Nat.mul_le_mul h1 h2

lemma match_split (hp : p.Prime) (hco : Coherent C S T E)
    {h : ℚ} (hh : h ∈ E) (hz : h ≠ 0) (ht : padicValRat p h = t) :
    ((matchers S T h).card:ℝ)^2 ≤
    2 * (((matchers (small C p t S) T h).card:ℝ)^2 +
      ((matchers S (small C p t T) h).card:ℝ)^2) := by
  let A := matchers (small C p t S) T h
  let B := matchers S (small C p t T) h
  have hsub : matchers S T h ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    have hne : x ≠ x+h := by intro he; exact hz (by linarith)
    rcases light_side hp (hco h hh x hx hy) hne (by rwa [add_sub_cancel_left] :
        padicValRat p (x+h-x) = t) with h1|h2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h1⟩,hy⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,mem_filter.mpr ⟨hy,h2⟩⟩)
  have hle : ((matchers S T h).card:ℝ) ≤ A.card + (B.card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le A B)
  apply (pow_le_pow_left₀ (by positivity) hle 2).trans
  change _ ≤ 2*(((A.card:ℝ)^2) + (B.card:ℝ)^2)
  nlinarith [sq_nonneg ((A.card:ℝ)-B.card)]

def group (E : Finset ℚ) (p : ℕ) (t : ℤ) := E.filter fun h => padicValRat p h = t

lemma coherent_smaller {S' T' : Finset ℚ} (hp : p.Prime) (hco : Coherent C S T E)
    (hs : S' ⊆ S) (ht : T' ⊆ T) (t : ℤ) :
    Coherent (pool C p t) S' T' (group E p t) := by
  intro h hh x hx hy
  obtain ⟨hh,he⟩ := mem_filter.mp hh
  exact pool_equal hp (Or.inr (by rw [add_sub_cancel_left,he])) (hco h hh x (hs hx) (ht hy))

lemma energy_split (hp : p.Prime) (hco : Coherent C S T E)
    (hn : ∀ h ∈ E, h ≠ 0) :
    energy S T E ≤ 2 * ∑ t ∈ E.image (padicValRat p),
      (energy (small C p t S) T (group E p t) +
       energy S (small C p t T) (group E p t)) := by
  have hmap : Set.MapsTo (padicValRat p) (↑E : Set ℚ)
      (↑(E.image (padicValRat p)) : Set ℤ) := fun _ h => mem_image_of_mem _ h
  unfold energy
  rw [← sum_fiberwise_of_maps_to hmap,mul_sum]
  apply sum_le_sum
  intro t _
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun h hh => match_split hp hco (mem_filter.mp hh).1
    (hn h (mem_filter.mp hh).1) (mem_filter.mp hh).2

end
end Erdos52.Digits
end SourcePatternMass

/- Erdos52/Patterns.lean -/
section SourcePatterns
/-! A bound exponential in the number of queried primes with an
arbitrarily small power of the auxiliary volume. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
noncomputable section

def pattern (P : List ℕ) (h : ℚ) := P.map fun p => padicValRat p h

variable {S T E : Finset ℚ} {C : Pool} {P : List ℕ} {α : ℝ}

lemma first_stage (h : Set.InjOn (pattern []) (↑E : Set ℚ)) :
    energy S T E ≤ (S.card:ℝ) * T.card := by
  have hc : (E.card:ℝ) ≤ 1 := by
    have ht : E.card ≤ 1 := card_le_one.mpr (fun _ ha _ hb => h ha hb rfl)
    exact_mod_cast ht
  have ht := sum_le_sum (s := E) (fun h _ => match_bound S T h)
  rw [sum_const,nsmul_eq_mul] at ht
  exact ht.trans (mul_le_of_le_one_left (by positivity) hc)

lemma pattern_tail {p : ℕ} (h : Set.InjOn (pattern (p::P)) (↑E : Set ℚ)) (t : ℤ) :
    Set.InjOn (pattern P) (↑(group E p t) : Set ℚ) := by
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  apply h hx hy
  change padicValRat p x :: pattern P x = padicValRat p y :: pattern P y
  rw [hx',hy',he]

def base (α : ℝ) := 4*factor α

lemma combine_weights (hα : 0 < α) (C : Pool) (p : ℕ) (S T : Finset ℚ)
    (V : Finset ℤ) (d : ℕ) :
    2*(∑ t ∈ V,
      ((base α)^d * weight (pool C p t) α (small C p t S) * weight (pool C p t) α T +
       (base α)^d * weight (pool C p t) α S * weight (pool C p t) α (small C p t T))) ≤
    (base α)^(d+1) * weight C α S * weight C α T := by
  have hb : 0 ≤ (base α)^d := pow_nonneg (by unfold base; have := factor_pos hα; positivity) _
  have hs := weight_pos C α S
  have ht := weight_pos C α T
  calc
    _ ≤ 2*∑ t ∈ V, ((base α)^d * weight (pool C p t) α (small C p t S) * weight C α T +
        (base α)^d * weight C α S * weight (pool C p t) α (small C p t T)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum
          intro t _
          exact add_le_add
            (mul_le_mul_of_nonneg_left (weight_le hα C p t T) (mul_nonneg hb (weight_pos _ _ _)))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_le hα C p t S) hb)
              (weight_pos _ _ _))
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum]
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (light_weight hα C p S V) hb) ht
      have h2 := mul_le_mul_of_nonneg_left (light_weight hα C p T V) (mul_nonneg hb hs)
      apply (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)).trans
      rw [pow_succ]
      unfold base
      exact le_of_eq (by ring)

theorem energy_bound (hα : 0 < α) (hp : ∀ p ∈ P, Nat.Prime p)
    (h : Set.InjOn (pattern P) (↑E : Set ℚ)) (hn : ∀ x ∈ E, x ≠ 0)
    (hco : Coherent C S T E)
    (ha : ∀ x ∈ S, x ∈ C x) (hb : ∀ y ∈ T, y ∈ C y) :
    energy S T E ≤ (base α)^P.length * weight C α S * weight C α T := by
  induction P generalizing S T E C with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul]
    exact (first_stage h).trans (mul_le_mul (weight_card hα ha) (weight_card hα hb)
      (Nat.cast_nonneg _) (weight_pos _ _ _))
  | cons p P ih =>
    have hp' := hp p (List.mem_cons_self)
    have htail : ∀ q ∈ P, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    apply (energy_split hp' hco hn).trans
    apply le_trans _ (combine_weights hα C p S T (E.image (padicValRat p)) P.length)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro t _
    have hx (x : ℚ) (h : x ∈ C x) : x ∈ pool C p t x :=
      mem_filter.mpr ⟨h,agree_refl p t x⟩
    have hn' : ∀ x ∈ group E p t, x ≠ 0 := fun _ hg => hn _ (mem_filter.mp hg).1
    apply add_le_add
    · exact ih htail (pattern_tail h t) hn'
        (coherent_smaller hp' hco (filter_subset _ _) Subset.rfl t)
        (fun x hh => hx _ (ha x (mem_filter.mp hh).1)) (fun x hh => hx _ (hb x hh))
    · exact ih htail (pattern_tail h t) hn'
        (coherent_smaller hp' hco Subset.rfl (filter_subset _ _) t)
        (fun x hh => hx _ (ha x hh)) (fun x hh => hx _ (hb x (mem_filter.mp hh).1))

lemma reps {X Y : Type} [DecidableEq X] [DecidableEq Y] (A : Finset X) (f : X → Y)
    [Nonempty X] : ∃ B ⊆ A, Set.InjOn f (↑B : Set X) ∧ B.card = (A.image f).card := by
  have h : ∀ y ∈ A.image f, ∃ x ∈ A, f x = y := fun _ hy => mem_image.mp hy
  choose! g hg hs using h
  have hi : Set.InjOn g (↑(A.image f) : Set Y) := by
    intro i hu j hv he
    exact (hs i hu).symm.trans ((congrArg f he).trans (hs j hv))
  refine ⟨(A.image f).image g,?_,?_,card_image_of_injOn hi⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hg y hy
  · intro x hx z hz he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact congrArg g ((hs i hi).symm.trans (he.trans (hs j hj)))

theorem pattern_count {n : ℕ} {η : ℝ} (hα : 0 < α) (hn : 0 < (n:ℝ))
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : S.Nonempty)
    (h : ∀ x ∈ E, x ≠ 0 ∧ addOverlap S n η x) :
    ((E.image (pattern P)).card:ℝ) ≤ (base α)^P.length * ((S.card:ℝ)^α)^2 * ((n:ℝ)^η)^2 := by
  obtain ⟨B,hb,hi,hcard⟩ := reps E (pattern P)
  let C : Pool := fun _ => S
  have he := energy_bound (C := C) (S := S) (T := S) hα hp hi
    (fun x hx => (h x (hb hx)).1) (fun _ _ _ _ _ => rfl) (fun _ h => h) (fun _ h => h)
  have hl : (B.card:ℝ) * ((n:ℝ)^(-η)*S.card)^2 ≤ energy S S B := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun x hx => pow_le_pow_left₀ (by positivity)
      (Refine.shift_count x (h x (hb hx)).2) 2)
  have hwt : weight C α S = (S.card:ℝ)*(S.card:ℝ)^α := by simp [weight,C]
  have hs' : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hh := hl.trans he
  rw [← hcard]
  rw [hwt,Real.rpow_neg hn.le] at hh
  apply le_of_mul_le_mul_right _ (show 0 < (((n:ℝ)^η)⁻¹*S.card)^2 by positivity)
  apply hh.trans
  exact le_of_eq (by field_simp)

end
end Erdos52.Digits
end SourcePatterns

/- Erdos52/MonomialRecords.lean -/
section SourceMonomialRecords
/-! Uniform counting theorem for monomial records, with arbitrary signed
integer exponents and a common translation for each input coordinate. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Record
open Erdos52.Path
noncomputable section

variable {t : ℕ}

def monomial (a : Fin t → ℤ) (x : Vec t) : ℚ := ∏ i, (x i)^(a i)
def linear (a : Fin t → ℤ) (v : Lattice t) : ValGroup := ∑ i, (a i) • v i

lemma valuation_pow {x : ℚ} (hx : x ≠ 0) (n : ℕ) :
    valVec (x^n) = n • valVec x := by
  induction n with
  | zero => simp [valVec_one]
  | succ n ih => rw [pow_succ,valVec_mul (pow_ne_zero n hx) hx,ih,add_smul,one_smul]

lemma valuation_zpow {x : ℚ} (hx : x ≠ 0) (m : ℤ) :
    valVec (x^m) = m • valVec x := by
  cases m with
  | ofNat n => simpa using valuation_pow hx n
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, valVec_inv,← Nat.cast_add_one,zpow_natCast,valuation_pow hx,neg_smul,natCast_zsmul]

lemma valuation_monomial (a : Fin t → ℤ) (x : Vec t) (hx : ∀ i, x i ≠ 0) :
    valVec (monomial a x) = linear a (tupleValVec x) := by
  suffices hm : ∀ S : Finset (Fin t), valVec (∏ i ∈ S, x i ^ a i) =
      ∑ i ∈ S, a i • valVec (x i) from hm univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [valVec_one]
  | @insert j S hj ih =>
    have hn (i : Fin t) : x i ^ a i ≠ 0 := zpow_ne_zero _ (hx i)
    rw [prod_insert hj,sum_insert hj,valVec_mul (hn j) (prod_ne_zero_iff.mpr (fun i _ => hn i)),
      ih,valuation_zpow (hx j)]

lemma linear_add (a : Fin t → ℤ) (v w : Lattice t) :
    linear a (v+w) = linear a v + linear a w := by
  simp [linear,smul_add,sum_add_distrib]

def Powers (t : ℕ) : List ℕ → Type
  | [] => Unit
  | k::l => (Fin k → Fin t → ℤ) × Powers t l

def eval : (l : List ℕ) → Powers t l → Vec t → Data l
  | [], _, _ => ()
  | _::l, a, x => (fun j => monomial (a.1 j) x,eval l a.2 x)

def act : (l : List ℕ) → Powers t l → Lattice t → Values l
  | [], _, _ => ()
  | _::l, a, v => (fun j => linear (a.1 j) v,act l a.2 v)

lemma translate (l : List ℕ) (a : Powers t l) (x : Vec t) (hx : ∀ j, x j ≠ 0)
    (v : Lattice t) :
    act l a (tupleValVec x + v) = shift l (eval l a x) (act l a v) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    change (Fin k → Fin t → ℤ) × Powers t l at a
    change ((fun j => linear (a.1 j) (tupleValVec x + v)),act l a.2 (tupleValVec x + v)) =
      ((tupleValVec (fun j => monomial (a.1 j) x) + fun j => linear (a.1 j) v),
        shift l (eval l a.2 x) (act l a.2 v))
    exact Prod.ext (funext (fun j => (linear_add _ _ _).trans (by
      change _ = valVec (monomial (a.1 j) x) + linear (a.1 j) v
      rw [valuation_monomial _ x hx]))) (ih a.2)

lemma with_scale (l : List ℕ) (a : Powers t l) (x z : Vec t)
    (hx : ∀ j, x j ≠ 0) (hz : ∀ j, z j ≠ 0) (v : Lattice t) :
    act l a (tupleValVec z + (tupleValVec (fun j => x j / z j) + v)) =
      shift l (eval l a x) (act l a v) := by
  have he : tupleValVec z + tupleValVec (fun j => x j / z j) = tupleValVec x := by
    funext j
    simp only [Pi.add_apply,tupleValVec,valVec_div (hx j) (hz j)]
    abel
  rw [← add_assoc,he,translate _ _ _ hx]

theorem monomial_count (gp : CommonPrimeSupportGeneralPosition)
    (l : List ℕ) (t J : ℕ) {θ ζ : ℝ} (ht : 0 ≤ θ) (hzeta : 0 < ζ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
      ∀ (E : Finset (Vec t)) (z : Vec t), (∀ j, 0 < z j) →
      (∀ x ∈ E, ∀ j, mulOverlap Z n θ (x j/z j)) →
      ∀ (a : Powers t l) (P : Data l → Prop), Equations l P →
      (∀ x ∈ E, P (eval l a x)) →
      ((E.image (eval l a)).card:ℝ) ≤ (n:ℝ)^(2*t*θ+ζ) := by
  obtain ⟨N,hN⟩ := count gp l t J ht hzeta
  refine ⟨N,?_⟩
  intro n hn Z hz hp hsize E z hz' h a P heq hx
  obtain ⟨F,hF,hi,hc⟩ := Digits.reps E (eval l a)
  rw [← hc]
  refine hN n hn Z hz hp hsize _ F (fun x j => x j/z j)
    (fun x hh => h x (hF hh)) P heq (eval l a) (act l a)
    (fun v => act l a (tupleValVec z + v)) hi (fun x hh => hx x (hF hh)) ?_
  intro x hh v
  apply with_scale _ _ _ _ _ (fun j => (hz' j).ne')
  intro j h0
  have hnz := (h x (hF hh) j).1
  simp [h0] at hnz


/-- The entropy version for arbitrary finite laws. No upper bound on
the size of the original support is needed. -/
theorem monomial_entropy (gp : CommonPrimeSupportGeneralPosition)
    (l : List ℕ) (t J : ℕ) {θ ζ : ℝ} (ht : 0 ≤ θ) (hzeta : 0 < ζ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
      ∀ (μ : FinDist (Vec t)) (z : Vec t), (∀ j, 0 < z j) →
      (∀ x ∈ μ.supp, ∀ j, mulOverlap Z n θ (x j/z j)) →
      ∀ (a : Powers t l) (P : Data l → Prop), Equations l P →
      (∀ x ∈ μ.supp, P (eval l a x)) →
      entropy (μ.map (eval l a)) ≤ (2*t*θ+ζ)*Real.logb 2 n := by
  obtain ⟨N,hN⟩ := monomial_count gp l t J ht hzeta
  refine ⟨N+1,?_⟩
  intro n hn Z hz hp hsize μ z hz' h a P heq hx
  have hc := hN n (by omega) Z hz hp hsize μ.supp z hz' h a P heq hx
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr (card_pos.mpr (μ.supp_nonempty.image (eval l a)))) hc
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn0] at hl
  exact (entropy_le_log2_card _).trans hl

end
end Erdos52.Record
end SourceMonomialRecords

/- Erdos52/RecordFibers.lean -/
section SourceRecordFibers
/-! Terminal fiber count for the simultaneous-congruence argument.
Once the unanchored ratio classes contain at least two entries each,
at most floor(t/2) free coordinates remain. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Record
open Erdos52.Path
noncomputable section

variable {t N : ℕ} {E : Finset (Vec t)} {l : List ℕ} {a : Powers t l}

/-- An index outside an unanchored class has its value determined by the
record. Members of a class have their ratios to a representative determined.
These are hypotheses on the rows in E. -/
structure Terminal (E : Finset (Vec t)) (a : Powers t l) where
  reps : Finset (Fin t)
  group : Fin t → Option (Fin t)
  covers : ∀ i j, group i = some j → j ∈ reps
  several : ∀ j ∈ reps, 2 ≤ (univ.filter fun i => group i = some j).card
  nonzero : ∀ x ∈ E, ∀ j ∈ reps, x j ≠ 0
  known : ∀ x ∈ E, ∀ y ∈ E, eval l a x = eval l a y →
    ∀ i, group i = none → x i = y i
  ratio : ∀ x ∈ E, ∀ y ∈ E, eval l a x = eval l a y →
    ∀ i j, group i = some j → x i / x j = y i / y j

namespace Terminal
variable (h : Terminal E a)

theorem few : h.reps.card ≤ t/2 := by
  have hs : h.reps.card*2 ≤ t := by
    calc
      _ = ∑ _j ∈ h.reps, 2 := by simp
      _ ≤ ∑ j ∈ h.reps, (univ.filter fun i => h.group i = some j).card :=
        sum_le_sum h.several
      _ = ∑ j ∈ h.reps.image some, (univ.filter fun i => h.group i = j).card := by
        rw [sum_image (fun _ _ _ _ e => Option.some.inj e)]
      _ ≤ t := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact (card_filter_le _ _).trans (by simp)
  omega

lemma recover {x y : Vec t} (hx : x ∈ E) (hy : y ∈ E) (he : eval l a x = eval l a y)
    (hf : ∀ j ∈ h.reps, x j = y j) : x = y := by
  funext i
  cases hi : h.group i with
  | none => exact h.known x hx y hy he i hi
  | some j =>
    have hj := h.covers i j hi
    have hr := h.ratio x hx y hy he i j hi
    rw [← hf j hj] at hr
    exact (div_left_inj' (h.nonzero x hx j hj)).mp hr

include h in
theorem rows (hn : 1 ≤ N) (hc : ∀ j, (E.image fun x => x j).card ≤ N) :
    E.card ≤ (E.image (eval l a)).card * N^(t/2) := by
  let S := Fintype.piFinset (fun j : h.reps => E.image fun x => x j.val)
  let pack := fun x : Vec t => (eval l a x,fun j : h.reps => x j.val)
  have hi : Set.InjOn pack (↑E : Set (Vec t)) := by
    intro x hx y hy he
    exact h.recover hx hy (Prod.mk.inj he).1
      (fun j hj => congrFun (Prod.mk.inj he).2 ⟨j,hj⟩)
  have hsub : E.image pack ⊆ E.image (eval l a) ×ˢ S := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,Fintype.mem_piFinset.mpr
      (fun j => mem_image_of_mem (fun x : Vec t => x j.val) hx)⟩
  have hS : S.card ≤ N^(t/2) := by
    rw [show S.card = _ from Fintype.card_piFinset _]
    have h1 := prod_le_prod₀ (s := (univ : Finset h.reps))
      (fun _ _ => Nat.zero_le _) (fun j _ => hc j.val)
    rw [prod_const,card_univ,Fintype.card_coe] at h1
    exact h1.trans (Nat.pow_le_pow_right hn h.few)
  have ht := card_le_card hsub
  rw [card_product,card_image_of_injOn hi] at ht
  exact ht.trans (Nat.mul_le_mul_left _ hS)

end Terminal

/-- A fixed positive retention fraction is enough. No dependence on the
sizes of the later blocks appears in the coefficient of θ. -/
theorem retained_rows (gp : CommonPrimeSupportGeneralPosition)
    (l : List ℕ) (t J : ℕ) {θ ζ ρ : ℝ} (ht : 0 ≤ θ) (hzeta : 0 < ζ) (hr : 0 < ρ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
      ∀ (N : ℕ), 1 ≤ N → ∀ (F E : Finset (Vec t)), E ⊆ F → ρ*F.card ≤ (E.card:ℝ) →
      (∀ j, (F.image fun x => x j).card ≤ N) →
      ∀ z : Vec t, (∀ j, 0 < z j) → (∀ x ∈ F, ∀ j, mulOverlap Z n θ (x j/z j)) →
      ∀ (a : Powers t l) (P : Data l → Prop), Equations l P →
      (∀ x ∈ E, P (eval l a x)) → Terminal E a →
      (F.card:ℝ) ≤ (N:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+ζ) := by
  obtain ⟨M,hM⟩ := monomial_count gp l t J ht (show 0 < ζ/2 by positivity)
  obtain ⟨M',hM'⟩ := Parameters.eventually_large (by positivity : 0 ≤ ρ⁻¹)
    (show 0 < ζ/2 by positivity)
  refine ⟨M+M'+1,?_⟩
  intro n hn Z hz hp hsize N hN F E hs hl hc z hz' hm a P heq hx h
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv := hM n (by omega) Z hz hp hsize E z hz' (fun _ hi => hm _ (hs hi)) a P heq hx
  have hrows := h.rows hN (fun j => (card_le_card (image_mono _ hs)).trans (hc j))
  have hh : ρ*F.card ≤ (n:ℝ)^(2*t*θ+ζ/2)*(N:ℝ)^(t/2) := by
    apply hl.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (N:ℝ)^(t/2)))
    exact_mod_cast hrows
  rw [← le_inv_mul_iff₀ hr] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right (hM' n (by omega)) (by positivity)).trans
  conv_rhs => rw [show 2*t*θ+ζ = ζ/2+(2*t*θ+ζ/2) by ring, Real.rpow_add hn0]
  exact le_of_eq (by ring)

end
end Erdos52.Record
end SourceRecordFibers

/- Erdos52/RatioClasses.lean -/
section SourceRatioClasses
/-! A rational subspace tracks differences of valuation columns. Equality
of two coordinate functionals on that space means that their ratio is
constant on each record fiber. The extra coordinate none has value one. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

abbrev Space (t : ℕ) := Submodule ℚ (Vec t)
abbrev Col (t : ℕ) := Option (Fin t)
variable {t r : ℕ} {S : Space t}

def Pos (x : Vec t) := ∀ i, 0 < x i

def col (x : Vec t) : Col t → ℚ
  | none => 1
  | some j => x j

def proj (v : Vec t) : Col t → ℚ
  | none => 0
  | some j => v j

def orders (x : Vec t) (p : ℕ) : Vec t := fun j => (valVec (x j) p : ℚ)

lemma col_pos {x : Vec t} (h : Pos x) (i : Col t) : 0 < col x i := by
  cases i with
  | none => exact one_pos
  | some j => exact h j

lemma proj_orders (x y : Vec t) (u : Col t) (p : ℕ) :
    proj (orders x p - orders y p) u =
      ((valVec (col x u) p - valVec (col y u) p : ℤ) : ℚ) := by
  cases u <;> simp [col,proj,orders]

structure Frame (S : Space t) (r : ℕ) where
  slot : Col t → Fin r
  rep : Fin r → Col t
  right : ∀ j, slot (rep j) = j
  same : ∀ i j, slot i = slot j ↔ ∀ v ∈ S, proj v i = proj v j

lemma exists_frame (S : Space t) : ∃ r, Nonempty (Frame S r) := by
  let f := fun i : Col t => fun v : S => proj v.val i
  let A := univ.image f
  let g : Col t → A := fun i => ⟨f i,mem_image_of_mem _ (mem_univ _)⟩
  have hs : Function.Surjective g := by
    rintro ⟨v,hv⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨i,rfl⟩
  obtain ⟨h,hh⟩ := hs.hasRightInverse
  refine ⟨A.card,⟨⟨fun i => A.equivFin (g i),fun j => h (A.equivFin.symm j),?_,?_⟩⟩⟩
  · intro j
    rw [hh _,Equiv.apply_symm_apply]
  · intro i j
    rw [Equiv.apply_eq_iff_eq]
    constructor
    · intro e v hv
      exact congrFun (congrArg Subtype.val e) ⟨v,hv⟩
    · intro he
      exact Subtype.ext (funext fun v => he v.val v.property)

namespace Frame
variable (D : Frame S r)

def Lone (i : Fin t) := ∀ u, D.slot u = D.slot (some i) → u = some i

lemma relative {x y : Vec t} (hx : Pos x) (hy : Pos y)
    (hc : ∀ p, orders x p - orders y p ∈ S)
    {i j : Col t} (he : D.slot i = D.slot j) :
    col x i / col x j = col y i / col y j := by
  apply eq_of_valVec_eq_pos (div_pos (col_pos hx i) (col_pos hx j))
    (div_pos (col_pos hy i) (col_pos hy j))
  rw [valVec_div (col_pos hx i).ne' (col_pos hx j).ne',
    valVec_div (col_pos hy i).ne' (col_pos hy j).ne']
  ext p
  have hp := (D.same i j).mp he _ (hc p)
  rw [proj_orders,proj_orders] at hp
  simp only [Finsupp.sub_apply]
  have hv := Int.cast_injective (α := ℚ) hp
  omega

def cluster (i : Fin t) : Option (Fin t) :=
  if D.slot (some i) = D.slot none then none else D.rep (D.slot (some i))

lemma cluster_slot (i : Fin t) : D.slot (D.cluster i) = D.slot (some i) := by
  unfold cluster
  split
  · next h => exact h.symm
  · exact D.right _

lemma multiple (h : ¬ ∃ i, D.Lone i) (j : Fin t)
    (hj : ∃ i, D.cluster i = some j) :
    2 ≤ (univ.filter fun i => D.cluster i = some j).card := by
  obtain ⟨i,hi⟩ := hj
  have hn : D.slot none ≠ D.slot (some i) := by
    intro he
    simp [cluster,he.symm] at hi
  have hh : ¬D.Lone i := fun hl => h ⟨i,hl⟩
  unfold Lone at hh
  push Not at hh
  obtain ⟨u,hu,hne⟩ := hh
  cases u with
  | none => exact (hn hu).elim
  | some k =>
    have hki : k ≠ i := fun e => hne (by rw [e])
    have he : D.cluster k = D.cluster i := by unfold cluster; rw [hu]
    have hsub : ({k,i} : Finset (Fin t)) ⊆ univ.filter (fun i => D.cluster i = some j) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,he.trans hi⟩
      · exact mem_filter.mpr ⟨mem_univ _,hi⟩
    simpa [hki] using card_le_card hsub

def terminal {l : List ℕ} {a : Powers t l} {E : Finset (Vec t)}
    (h : ¬ ∃ i, D.Lone i) (hp : ∀ x ∈ E, Pos x)
    (hc : ∀ x ∈ E, ∀ y ∈ E, eval l a x = eval l a y →
      ∀ p, orders x p - orders y p ∈ S) : Terminal E a where
  reps := univ.filter fun j => ∃ i, D.cluster i = some j
  group := D.cluster
  covers i _ he := mem_filter.mpr ⟨mem_univ _,i,he⟩
  several j hj := D.multiple h j (mem_filter.mp hj).2
  nonzero x hx j _ := (hp x hx j).ne'
  known x hx y hy he i hi := by
    have hslot := D.cluster_slot i
    rw [hi] at hslot
    simpa [col] using D.relative (hp x hx) (hp y hy) (hc x hx y hy he) hslot.symm
  ratio x hx y hy he i j hi := by
    have hslot := D.cluster_slot i
    rw [hi] at hslot
    exact D.relative (hp x hx) (hp y hy) (hc x hx y hy he) hslot.symm

end Frame
end
end Erdos52.Congruence
end SourceRatioClasses

/- Erdos52/TestColumn.lean -/
section SourceTestColumn
/-! The coefficient of a singleton column survives grouping, including
when coefficients of all the other columns cancel. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path
noncomputable section

variable {t r : ℕ} {S : Space t}

def expression (a : Col t → ℚ) (x : Vec t) := ∑ i, a i * col x i

def Success (p : ℕ) (d : ℤ) (a : Col t → ℚ) (x : Vec t) :=
  (∀ i, LocalUnit p (x i)) ∧ Precise p d (expression a x)

def normalized (x b : Vec t) : Vec t := fun j => x j / b j

lemma col_normalized (x b : Vec t) (i : Col t) :
    col (normalized x b) i = col x i / col b i := by
  cases i <;> simp [col,normalized]

namespace Frame
variable (D : Frame S r)

def matrix (X : Fin r → Vec t) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => col (X i) (D.rep j)

def compressed (a : Col t → ℚ) (b : Vec t) (j : Fin r) :=
  ∑ i ∈ univ.filter (fun i => D.slot i = j), a i * (col b i / col b (D.rep j))

lemma expand (a : Col t → ℚ) {b x : Vec t} (hb : Pos b) (hx : Pos x)
    (h : ∀ p, orders x p - orders b p ∈ S) :
    (∑ j, D.compressed a b j * col x (D.rep j)) = expression a x := by
  unfold expression
  rw [← sum_fiberwise univ D.slot]
  apply sum_congr rfl
  intro j _
  rw [compressed,sum_mul]
  apply sum_congr rfl
  intro i hi
  have he := D.relative hx hb h (show D.slot i = D.slot (D.rep j) from
    (mem_filter.mp hi).2.trans (D.right j).symm)
  rw [← he,mul_assoc,div_mul_cancel₀ _ (col_pos hx _).ne']

lemma singleton_coeff {i : Fin t} (hl : D.Lone i) (a : Col t → ℚ)
    {b : Vec t} (hb : Pos b) : D.compressed a b (D.slot (some i)) = a (some i) := by
  have he : univ.filter (fun j => D.slot j = D.slot (some i)) = {some i} := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨hl j,fun h => by rw [h]⟩
  rw [compressed,he,sum_singleton,hl _ (D.right _),div_self (col_pos hb _).ne',mul_one]

theorem simultaneous {i : Fin t} (hl : D.Lone i) {p : ℕ} (hp : p.Prime) {d : ℤ}
    {a : Col t → ℚ} (ha : LocalUnit p (a (some i)))
    {b : Vec t} (hb : Pos b) (X : Fin r → Vec t)
    (hx : ∀ j, Pos (X j)) (hf : ∀ j q, orders (X j) q - orders b q ∈ S)
    (hs : ∀ j, Success p d a (X j)) :
    Cancels p d (D.matrix (fun j => normalized (X j) b)) := by
  have hu (j k : Fin r) : LocalUnit p (D.matrix X j k) := by
    change LocalUnit p (col (X j) (D.rep k))
    cases D.rep k with
    | none => exact LocalUnit.one _
    | some v => exact (hs j).1 v
  have ht (j : Fin r) : Precise p d (∑ k, D.compressed a b k * D.matrix X j k) := by
    change Precise p d (∑ k, D.compressed a b k * col (X j) (D.rep k))
    rw [D.expand a hb (hx j) (hf j)]
    exact (hs j).2
  have hd := replace_column hp (D.matrix X) (D.slot (some i)) (D.compressed a b)
    (by rwa [D.singleton_coeff hl a hb]) (fun j k _ => hu j k) ht
  have he : D.matrix (fun j => normalized (X j) b) =
      Matrix.of (fun j k => D.matrix X j k / col b (D.rep k)) := by
    ext j k
    exact col_normalized (X j) b (D.rep k)
  rw [he]
  exact cancel_divide hp _ _ (fun _ => (col_pos hb _).ne') hu hd

end Frame

lemma signs_unit {c : ℚ} (p : ℕ) (h : c = 1 ∨ c = -1) : LocalUnit p c := by
  rcases h with rfl|rfl
  · exact LocalUnit.one p
  · exact ⟨by norm_num,by rw [padicValRat.neg,padicValRat.one]⟩

end
end Erdos52.Congruence
end SourceTestColumn

/- Erdos52/Specialization.lean -/
section SourceSpecialization
/-! Specialization to a single sample. For product laws, a nonzero
coefficient tensor vanishing with probability b forces a nonzero
one-block linear combination vanishing with probability at least b/m.
The feature functions may in particular be Laurent monomials. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Specialize
noncomputable section

variable {Ω A : Type} [Fintype Ω] [Fintype A] {m : ℕ}

def cons {X : Type} (x : X) (v : Fin m → X) : Fin (m+1) → X := Fin.cons x v

lemma expand {X R : Type} [Fintype X] [AddCommMonoid R] (f : (Fin (m+1) → X) → R) :
    ∑ v, f v = ∑ x, ∑ u : Fin m → X, f (cons x u) := by
  rw [← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ => X)) _ _ (fun _ => rfl)

def block (f : A → Ω → ℚ) (g : (Fin m → A) → ℚ) (u : Fin m → Ω) :=
  ∑ v, g v * ∏ i, f (v i) (u i)

def line (f : A → Ω → ℚ) (c : A → ℚ) (x : Ω) := ∑ a, c a*f a x

def row (g : (Fin (m+1) → A) → ℚ) (a : A) (v : Fin m → A) := g (cons a v)

omit [Fintype Ω] in
lemma slice (f : A → Ω → ℚ) (g : (Fin (m+1) → A) → ℚ) (x : Ω) (u : Fin m → Ω) :
    block f g (cons x u) = line f (fun a => block f (row g a) u) x := by
  unfold block line
  rw [expand]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  apply sum_congr rfl
  intro v _
  rw [Fin.prod_univ_succ]
  simp only [row,cons,Fin.cons_zero,Fin.cons_succ]
  ring

def mass (w : Ω → ℝ) (u : Fin m → Ω) := ∏ i, w (u i)

omit [Fintype Ω] in
lemma mass_cons (w : Ω → ℝ) (x : Ω) (u : Fin m → Ω) :
    mass w (cons x u) = w x * mass w u := by
  simp [mass,Fin.prod_univ_succ,cons]

lemma total (w : Ω → ℝ) (hw : ∑ x, w x = 1) (m : ℕ) :
    (∑ u : Fin m → Ω, mass w u) = 1 := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    rw [expand]
    simp_rw [mass_cons,← mul_sum,ih,mul_one]
    exact hw

def zeroMass (w : Ω → ℝ) (f : A → Ω → ℚ) (g : (Fin m → A) → ℚ) :=
  ∑ u, if block f g u = 0 then mass w u else 0

def lineMass (w : Ω → ℝ) (f : A → Ω → ℚ) (c : A → ℚ) :=
  ∑ x, if line f c x = 0 then w x else 0

lemma zeroStep (w : Ω → ℝ) (f : A → Ω → ℚ) (g : (Fin (m+1) → A) → ℚ) :
    zeroMass w f g =
    ∑ u : Fin m → Ω, mass w u * lineMass w f (fun a => block f (row g a) u) := by
  unfold zeroMass
  rw [expand,sum_comm]
  apply sum_congr rfl
  intro u _
  rw [lineMass,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [slice,mass_cons]
  split <;> simp [mul_comm]

lemma row_nonzero {g : (Fin (m+1) → A) → ℚ} (hg : g ≠ 0) : ∃ a, row g a ≠ 0 := by
  by_contra! h
  apply hg
  funext v
  have hh := congrFun (h (v 0)) (Fin.tail v)
  simpa [row,cons,Fin.cons_self_tail] using hh

theorem specialize {w : Ω → ℝ} (hw : ∑ x, w x = 1) (hn : ∀ x, 0 ≤ w x)
    (f : A → Ω → ℚ) (g : (Fin m → A) → ℚ) (hg : g ≠ 0) (hm : 0 < m) :
    ∃ c : A → ℚ, c ≠ 0 ∧ zeroMass w f g ≤ (m:ℝ)*lineMass w f c := by
  obtain ⟨a⟩ : Nonempty A := by
    by_contra hemp
    apply hg
    funext v
    exact (hemp ⟨v ⟨0,hm⟩⟩).elim
  have hwit : ∃ c : A → ℚ, c ≠ 0 := ⟨fun _ => 1,fun h => one_ne_zero (congrFun h a)⟩
  let Z := fun c : A → ℚ => univ.filter fun x => line f c x = 0
  let S := univ.powerset.filter fun V : Finset Ω => ∃ c, c ≠ 0 ∧ Z c = V
  obtain ⟨c,hc⟩ := hwit
  have hz : ∀ c, c ≠ 0 → Z c ∈ S :=
    fun c h => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),c,h,rfl⟩
  obtain ⟨V,hV,hmax⟩ := S.exists_max_image (fun V => ∑ x ∈ V, w x) ⟨_,hz c hc⟩
  obtain ⟨d,hd,rfl⟩ := (mem_filter.mp hV).2
  have hu (c : A → ℚ) (hc : c ≠ 0) : lineMass w f c ≤ lineMass w f d := by
    simpa only [Z,sum_filter,lineMass] using hmax _ (hz c hc)
  have hd0 : 0 ≤ lineMass w f d := sum_nonneg (fun x _ => by split <;> [exact hn x; exact le_rfl])
  refine ⟨d,hd,?_⟩
  clear hm
  induction m with
  | zero =>
    have h0 : g default ≠ 0 := fun h => hg (funext fun v => by rwa [Subsingleton.elim v default])
    simp [zeroMass,block,h0]
  | succ m ih =>
    obtain ⟨a,ha⟩ := row_nonzero hg
    have hpoint (u : Fin m → Ω) :
        mass w u * lineMass w f (fun j => block f (row g j) u) ≤
        (if block f (row g a) u = 0 then mass w u else 0) + mass w u * lineMass w f d := by
      have hm : 0 ≤ mass w u := prod_nonneg fun _ _ => hn _
      split
      · have h1 : lineMass w f (fun j => block f (row g j) u) ≤ 1 := by
          apply le_trans _ hw.le
          apply sum_le_sum
          intro x _
          split <;> [exact le_rfl;exact hn x]
        exact (mul_le_of_le_one_right hm h1).trans (le_add_of_nonneg_right (mul_nonneg hm hd0))
      · next h =>
        rw [zero_add]
        exact mul_le_mul_of_nonneg_left (hu _ (fun h0 => h (congrFun h0 a))) hm
    have hs := sum_le_sum (s := univ) (fun u _ => hpoint u)
    rw [← zeroStep,sum_add_distrib,← sum_mul,total w hw,one_mul] at hs
    have hi := ih (row g a) ha
    unfold zeroMass at hi
    push_cast
    linarith

end
end Erdos52.Specialize
end SourceSpecialization

/- Erdos52/SimultaneousMass.lean -/
section SourceSimultaneousMass
/-! A lower bound for the probability of simultaneous success, for
arbitrary weights on the places and independent samples from a finite law. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Specialize
noncomputable section

variable {A B : Type}

structure Weights (A : Type) where
  support : Finset A
  w : A → ℝ
  nonneg : ∀ i ∈ support, 0 ≤ w i
  total : ∑ i ∈ support, w i = 1

namespace Weights
variable (μ : Weights A)

def prob (P : A → Prop) := ∑ x ∈ μ.support, if P x then μ.w x else 0

lemma mono {P Q : A → Prop} (h : ∀ x ∈ μ.support, P x → Q x) :
    μ.prob P ≤ μ.prob Q := by
  apply sum_le_sum
  intro x hx
  by_cases hp : P x
  · rw [ite_eq_left hp,ite_eq_left (h x hx hp)]
  · rw [ite_eq_right hp]
    split <;> [exact μ.nonneg x hx;exact le_rfl]

lemma le_one (P : A → Prop) : μ.prob P ≤ 1 := by
  apply le_trans _ μ.total.le
  apply sum_le_sum
  intro x hx
  split <;> [exact le_rfl;exact μ.nonneg x hx]

lemma nonneg_prob (P : A → Prop) : 0 ≤ μ.prob P := by
  apply sum_nonneg
  intro x hx
  split <;> [exact μ.nonneg x hx;exact le_rfl]

lemma average_swap (ν : Weights B) (R : A → B → Prop) :
    ∑ i ∈ μ.support, μ.w i * ν.prob (R i) =
    ∑ j ∈ ν.support, ν.w j * μ.prob (fun i => R i j) := by
  simp only [prob,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  by_cases h : R i j <;> simp [h,mul_comm]

lemma threshold {f : A → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, f i ≤ 1)
    (h : c ≤ ∑ i ∈ μ.support, μ.w i*f i) :
    c/2 ≤ μ.prob (fun i => c/2 ≤ f i) := by
  have h1 : (∑ i ∈ μ.support, μ.w i*f i) ≤
      ∑ i ∈ μ.support, (μ.w i*(c/2) + if c/2 ≤ f i then μ.w i else 0) := by
    apply sum_le_sum
    intro i hi
    have hw := μ.nonneg i hi
    split
    · exact (mul_le_of_le_one_right hw (hf i)).trans (le_add_of_nonneg_left (by positivity))
    · next hh =>
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (not_le.mp hh).le hw
  rw [sum_add_distrib,← sum_mul,μ.total,one_mul] at h1
  unfold prob
  linarith

lemma power_lower {f : A → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, f i ≤ 1)
    (h0 : ∀ i, 0 ≤ f i) (h : c ≤ ∑ i ∈ μ.support, μ.w i*f i) (r : ℕ) :
    (c/2)^(r+1) ≤ ∑ i ∈ μ.support, μ.w i*f i^r := by
  have ht := μ.threshold hc hf h
  rw [pow_succ']
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (c/2)^r)).trans
  rw [prob,sum_mul]
  apply sum_le_sum
  intro i hi
  have hw := μ.nonneg i hi
  by_cases hh : c/2 ≤ f i
  · rw [ite_eq_left hh]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) hw
  · rw [ite_eq_right hh,zero_mul]
    exact mul_nonneg hw (pow_nonneg (h0 i) _)

end Weights

variable [Fintype A] {w : A → ℝ} (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i)
include hw hn

def law (w : A → ℝ) (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i) : Weights A where
  support := univ
  w := w
  nonneg i _ := hn i
  total := hw

def batch (w : A → ℝ) (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i) (r : ℕ) :
    Weights (Fin r → A) :=
  law (mass w) (Specialize.total w hw r) (fun _ => prod_nonneg (fun _ _ => hn _))

lemma independent (P : A → Prop) (r : ℕ) :
    (batch w hw hn r).prob (fun u => ∀ j, P (u j)) = (law w hw hn |>.prob P)^r := by
  let f := fun (_ : Fin r) (x : A) => if P x then w x else 0
  have hs := Fintype.prod_sum f
  have he : ∏ i, ∑ j, f i j = (law w hw hn |>.prob P)^r := by
    simp only [f,prod_const,card_univ,Fintype.card_fin]; rfl
  rw [← he,hs]
  apply sum_congr rfl
  intro u _
  split
  · next h =>
    change (∏ j, w (u j)) = _
    exact prod_congr rfl fun j _ => (ite_eq_left (h j)).symm
  · next h =>
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact (prod_eq_zero (mem_univ j) (show f j (u j) = 0 from ite_eq_right hj)).symm

theorem batch_success (ν : Weights B) (R : A → B → Prop) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, c ≤ ν.prob (R i)) (r : ℕ) :
    (c/2)^(r+1)/2 ≤ (batch w hw hn r).prob
      (fun u => (c/2)^(r+1)/2 ≤ ν.prob (fun p => ∀ j, R (u j) p)) := by
  let μ := law w hw hn
  let f := fun p => μ.prob (fun i => R i p)
  have hm : c ≤ ∑ p ∈ ν.support, ν.w p*f p := by
    unfold f
    rw [← μ.average_swap ν R]
    calc
      c = ∑ i ∈ μ.support, μ.w i*c := by rw [← sum_mul,μ.total,one_mul]
      _ ≤ _ := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i) (μ.nonneg i hi))
  have hp := ν.power_lower hc (fun p => μ.le_one _) (fun p => μ.nonneg_prob _) hm r
  apply Weights.threshold _ (by positivity) (fun _ => ν.le_one _)
  rw [Weights.average_swap (batch w hw hn r) ν (fun u p => ∀ j, R (u j) p)]
  apply hp.trans
  apply le_of_eq
  refine sum_congr rfl fun p _ => ?_
  rw [independent hw hn (fun i => R i p) r]

end
end Erdos52.Congruence
end SourceSimultaneousMass

/- Erdos52/LogDirections.lean -/
section SourceLogDirections
/-! Keep rational subspaces of directions, so there is no choice of
a lattice basis at intermediate stages. Each new exponent cuts out a
strictly smaller subspace. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

abbrev Exponent (t : ℕ) := Fin t → ℤ

variable {t m : ℕ} {S : Space t} {x y : Vec t}

def form (a : Exponent t) (v : Vec t) : ℚ := ∑ i, (a i:ℚ)*v i

def cut (S : Space t) (a : Exponent t) : Space t where
  carrier := {v | v ∈ S ∧ form a v = 0}
  zero_mem' := ⟨S.zero_mem,by simp [form]⟩
  add_mem' := by
    rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    refine ⟨S.add_mem hv hw,?_⟩
    rw [show form a (v+w) = form a v + form a w by simp [form,mul_add,sum_add_distrib],hv',hw',zero_add]
  smul_mem' := by
    rintro c v ⟨hv,hv'⟩
    refine ⟨S.smul_mem c hv,?_⟩
    have h : form a (c • v) = c*form a v := by
      unfold form
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
    rw [h,hv',mul_zero]

def New (S : Space t) (a : Exponent t) := ∃ v ∈ S, form a v ≠ 0

def Separate (S : Space t) (a : Fin m → Exponent t) :=
  ∀ i j, i ≠ j → New S (a i - a j)

theorem cut_rank {a : Exponent t} (h : New S a) :
    Module.finrank ℚ (cut S a) < Module.finrank ℚ S := by
  apply Submodule.finrank_lt_finrank_of_lt
  obtain ⟨v,hv,hne⟩ := h
  exact ⟨fun _ h => h.1,fun he => hne (he hv).2⟩

lemma mono_ne (hx : Pos x) (a : Exponent t) : monomial a x ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx i).ne'

lemma mono_sub (hx : Pos x) (a b : Exponent t) :
    monomial (a-b) x = monomial a x / monomial b x := by
  unfold monomial
  rw [← prod_div_distrib]
  exact prod_congr rfl fun i _ => zpow_sub₀ (hx i).ne' _ _

lemma mono_div (a : Exponent t) (x y : Vec t) :
    monomial a (normalized x y) = monomial a x / monomial a y := by
  simp only [monomial,normalized,div_zpow,prod_div_distrib]

lemma orders_div (hx : Pos x) (hy : Pos y) (p : ℕ) :
    orders (normalized x y) p = orders x p - orders y p := by
  funext i
  simp [orders,normalized,valVec_div (hx i).ne' (hy i).ne']

lemma read_form (hx : Pos x) (a : Exponent t) (p : ℕ) :
    (valVec (monomial a x) p : ℚ) = form a (orders x p) := by
  rw [valuation_monomial a x (fun i => (hx i).ne')]
  simp [linear,tupleValVec,form,orders]

lemma cut_mem {a : Exponent t} (hx : Pos x) (hy : Pos y)
    (h : monomial a x = monomial a y) {p : ℕ} (hv : orders x p - orders y p ∈ S) :
    orders x p - orders y p ∈ cut S a := by
  refine ⟨hv,?_⟩
  have hp : Pos (normalized x y) := fun i => div_pos (hx i) (hy i)
  rw [← orders_div hx hy,← read_form hp,mono_div,h,div_self (mono_ne hy _),valVec_one]
  simp

structure Moduli where
  places : Finset ℕ
  prime : ∀ p ∈ places, Nat.Prime p
  some_place : places.Nonempty
  digits : ℕ → ℕ
  positive : ∀ p ∈ places, 0 < digits p

namespace Moduli
variable (P : Moduli)

def wt (p : ℕ) := (P.digits p:ℝ) * Real.logb 2 p
def total := ∑ p ∈ P.places, P.wt p

lemma wt_pos (p : ℕ) (hp : p ∈ P.places) : 0 < P.wt p :=
  mul_pos (Nat.cast_pos.mpr (P.positive p hp)) (Real.logb_pos (by norm_num)
    (by exact_mod_cast (P.prime _ hp).one_lt))

lemma total_pos : 0 < P.total := sum_pos (fun p hp => P.wt_pos p hp) P.some_place

def measure : Weights ℕ where
  support := P.places
  w p := P.wt p / P.total
  nonneg p hp := (div_pos (P.wt_pos p hp) P.total_pos).le
  total := by rw [← sum_div];exact div_self P.total_pos.ne'

def size (x : ℚ) := ∑ p ∈ P.places, |(valVec x p : ℝ)| * Real.logb 2 p

def Bounded (C : ℝ) (x : Vec t) :=
  Pos x ∧ (∀ p, p ∉ P.places → orders x p = 0) ∧ ∀ i, P.size (x i) ≤ C*P.total

lemma relative_size (hx : Pos x) (hy : Pos y) (i : Fin t) :
    P.size (normalized x y i) ≤ P.size (x i) + P.size (y i) := by
  unfold size
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [normalized,valVec_div (hx i).ne' (hy i).ne',Finsupp.sub_apply,Int.cast_sub,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _)
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast (P.prime p hp).one_lt.le))

lemma bounded_div {C : ℝ} (hx : P.Bounded C x) (hy : P.Bounded C y) :
    P.Bounded (C+C) (normalized x y) := by
  refine ⟨fun i => div_pos (hx.1 i) (hy.1 i),?_,?_⟩
  · intro p hp
    rw [orders_div hx.1 hy.1,hx.2.1 p hp,hy.2.1 p hp,sub_self]
  · intro i
    rw [add_mul]
    exact (P.relative_size hx.1 hy.1 i).trans (add_le_add (hx.2.2 i) (hy.2.2 i))

def score (a : Col t → ℚ) (x : Vec t) :=
  P.measure.prob (fun p => Success p (P.digits p) a x)

end Moduli
end
end Erdos52.Congruence
end SourceLogDirections

/- Erdos52/DeterminantEscape.lean -/
section SourceDeterminantEscape
/-! Interface to the geometric cancellation argument. The interface asks
only for non-containment in general position on a determinant locus. It
does not involve popularity, the test coefficients, or cardinality estimates.
The polynomial coefficients may depend on the moduli. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record Erdos52.Specialize
noncomputable section

variable {t r m : ℕ} {S : Space t} {c C : ℝ}

def features (a : Fin m → Exponent t) (j : Fin m) (x : Vec t) := monomial (a j) x

def Locus (D : Frame S r) (P : Moduli) (C b : ℝ) (X : Fin r → Vec t) :=
  (∀ j, P.Bounded C (X j)) ∧ (∀ j p, orders (X j) p ∈ S) ∧
    b ≤ P.measure.prob (fun p => Cancels p (P.digits p) (D.matrix X))

def Vanishes (D : Frame S r) (C b : ℝ) (a : Fin m → Exponent t) : Prop :=
  ∀ P : Moduli, ∃ G : (Fin r → Fin m) → ℚ, G ≠ 0 ∧
    ∀ X, Locus D P C b X → block (features a) G X = 0

/-- The remaining determinant case of arithmetic cancellation on a torus.
Every coordinate functional in a frame is distinct on S. This condition
rules out a determinant which vanishes identically on that torus. -/
def DeterminantEscape : Prop :=
  ∀ (t r : ℕ) (S : Space t) (D : Frame S r), (∃ i, D.Lone i) →
    ∀ C b : ℝ, 0 < C → 0 < b →
      ∃ m : ℕ, ∃ a : Fin m → Exponent t, Separate S a ∧ Vanishes D C b a

def Signed (u : Col t → ℚ) := ∀ j, u (some j) = 1 ∨ u (some j) = -1

def Inputs (P : Moduli) (C c : ℝ) (u : Col t → ℚ) (F : Finset (Vec t)) :=
  ∀ x ∈ F, P.Bounded C x ∧ c ≤ P.score u x

def batchRate (c : ℝ) (r : ℕ) := (c/2)^(r+1)/2

lemma rate_pos (hc : 0 < c) (r : ℕ) : 0 < batchRate c r := by
  unfold batchRate
  positivity

variable {P : Moduli} {u : Col t → ℚ} {E : Finset (Vec t)}

theorem batch_relation (D : Frame S r) {i : Fin t} (hi : D.Lone i)
    (hs : Signed u) (hc : 0 < c) (hE : Inputs P C c u E)
    (hco : ∀ x ∈ E, ∀ y ∈ E, ∀ p, orders x p - orders y p ∈ S)
    {b : Vec t} (hb : b ∈ E)
    {a : Fin m → Exponent t} (hv : Vanishes D (C+C) (batchRate c r) a)
    {w : E → ℝ} (hw : ∑ j, w j = 1) (hn : ∀ j, 0 ≤ w j) :
    ∃ G : (Fin r → Fin m) → ℚ, G ≠ 0 ∧ batchRate c r ≤
      zeroMass w (fun j x => features a j (normalized x.val b)) G := by
  obtain ⟨G,hG,hzero⟩ := hv P
  let R := fun (x : E) p => Success p (P.digits p) u x.val
  have hmass := batch_success hw hn P.measure R hc.le (fun x => (hE _ x.property).2) r
  refine ⟨G,hG,hmass.trans ?_⟩
  apply sum_le_sum
  intro X _
  split
  case isFalse =>
    split
    · exact prod_nonneg (fun _ _ => hn _)
    · exact le_rfl
  case isTrue h =>
    apply le_of_eq
    symm
    apply ite_eq_left
    let Y := fun j => normalized (X j).val b
    apply hzero Y
    refine ⟨fun j => P.bounded_div (hE _ (X j).property).1 (hE b hb).1,?_,?_⟩
    · intro j p
      unfold Y
      rw [orders_div (hE _ (X j).property).1.1 (hE b hb).1.1]
      exact hco _ (X j).property b hb p
    · apply h.trans
      apply Weights.mono
      intro p hp hs'
      exact D.simultaneous hi (P.prime p hp) (signs_unit p (hs i)) (hE b hb).1.1
        (fun j => (X j).val) (fun j => (hE _ (X j).property).1.1)
        (fun j => hco _ (X j).property b hb) hs'

def vector (a : Fin m → Exponent t) (x : Vec t) : Vec m := fun j => monomial (a j) x

lemma clear_reference {b : Vec t} (hb : Pos b) (a : Fin m → Exponent t)
    {f : Vec m} (hf : f ≠ 0) :
    ∃ g : Vec m, g ≠ 0 ∧ ∀ x : Vec t,
      line (fun j x => features a j (normalized x b)) f x = dot g (vector a x) := by
  let g := fun j => f j / monomial (a j) b
  refine ⟨g,?_,fun x => ?_⟩
  · intro hz
    apply hf
    funext j
    exact (div_eq_zero_iff.mp (congrFun hz j)).resolve_right (mono_ne hb _)
  · refine sum_congr rfl fun j _ => ?_
    dsimp only [vector,g,features]
    rw [mono_div]
    ring

theorem positive_relation (D : Frame S r) {i : Fin t} (hi : D.Lone i)
    (hs : Signed u) (hc : 0 < c) (hE : Inputs P C c u E)
    (hco : ∀ x ∈ E, ∀ y ∈ E, ∀ p, orders x p - orders y p ∈ S)
    (hne : E.Nonempty)
    {a : Fin m → Exponent t} (hv : Vanishes D (C+C) (batchRate c r) a) :
    ∃ g : Vec m, g ≠ 0 ∧ batchRate c r / r * E.card ≤
      ((E.filter (fun x => dot g (vector a x) = 0)).card:ℝ) := by
  obtain ⟨b,hb⟩ := hne
  let w : E → ℝ := fun _ => (E.card:ℝ)⁻¹
  have hpos : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr (show E.Nonempty from ⟨b,hb⟩))
  have hsum : ∑ x, w x = 1 := by simp [w,hpos.ne']
  have hnn (x : E) : 0 ≤ w x := by unfold w; positivity
  obtain ⟨G,hG,hg⟩ := batch_relation D hi hs hc hE hco hb hv hsum hnn
  have hr : 0 < r := Fin.pos (D.slot none)
  obtain ⟨f,hf,hl⟩ := specialize hsum hnn _ G hG hr
  obtain ⟨g,hg',he⟩ := clear_reference (hE _ hb).1.1 a hf
  refine ⟨g,hg',?_⟩
  let Q := fun x => dot g (vector a x) = 0
  have heq : lineMass w (fun j (x : E) => features a j (normalized x.val b)) f =
      ((E.filter Q).card:ℝ) / E.card := by
    have hl' (x : E) :
        line (fun j (x : E) => features a j (normalized x.val b)) f x = dot g (vector a x.val) :=
      he x.val
    unfold lineMass
    simp_rw [hl']
    change (∑ x : E, if Q x.val then (E.card:ℝ)⁻¹ else 0) = _
    rw [← sum_subtype E (fun x => Iff.rfl) (fun x => if Q x then (E.card:ℝ)⁻¹ else 0),
      ← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rw [heq] at hl
  rw [← le_div_iff₀ hpos,div_le_iff₀ (Nat.cast_pos.mpr hr : (0:ℝ) < r),mul_comm]
  exact hg.trans hl

end
end Erdos52.Congruence
end SourceDeterminantEscape

/- Erdos52/CharacterCoordinates.lean -/
section SourceCharacterCoordinates
/-! The image of the integer character lattice in functions on the
direction space is finitely generated and torsion-free. A basis of this
image provides integral coordinates in both directions, without taking
roots of any of the row entries. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

variable {t d r : ℕ} {S : Space t} {x : Vec t}

def pairing (v : Vec t) : Exponent t →ₗ[ℤ] ℚ where
  toFun a := form a v
  map_add' := by
    intro a b
    simp [form,add_mul,sum_add_distrib]
  map_smul' := by
    intro c a
    simp only [form,Pi.smul_apply,smul_eq_mul,Int.cast_mul,RingHom.id_apply,zsmul_eq_mul,
      mul_assoc,mul_sum]

def restrictChars (S : Space t) : Exponent t →ₗ[ℤ] (S → ℚ) where
  toFun a v := pairing v.val a
  map_add' a b := funext fun v => (pairing v.val).map_add a b
  map_smul' c a := funext fun v => (pairing v.val).map_smul c a

structure Chart (S : Space t) (d : ℕ) where
  coord : Exponent t →ₗ[ℤ] Exponent d
  onto : Function.Surjective coord
  eq : ∀ a b, coord a = coord b ↔ ∀ v ∈ S, form a v = form b v

theorem chart_exists (S : Space t) : ∃ d, Nonempty (Chart S d) := by
  let f := restrictChars S
  let _ : Module.Finite ℤ (LinearMap.range f) := Module.Finite.range f
  obtain ⟨d,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := LinearMap.range f)
  let e := b.equivFun
  refine ⟨d,⟨⟨e.toLinearMap.comp f.rangeRestrict,?_,?_⟩⟩⟩
  · intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    obtain ⟨a,ha⟩ := (show ∃ a, f a = z.val from z.property)
    exact ⟨a,congrArg e (show f.rangeRestrict a = z from Subtype.ext ha)⟩
  · intro a a'
    change e (f.rangeRestrict a) = e (f.rangeRestrict a') ↔ _
    rw [e.injective.eq_iff]
    constructor
    · intro he v hv
      exact congrFun (congrArg Subtype.val he) ⟨v,hv⟩
    · intro h
      exact Subtype.ext (funext fun v => h v.val v.property)

def axis (j : Fin t) : Exponent t := fun i => if j = i then 1 else 0

lemma axis_eval (v : Vec t) (j : Fin t) : form (axis j) v = v j := by
  simp [axis,form,ite_mul]

lemma axis_decomposition (a : Exponent t) : ∑ j, a j • axis j = a := by
  funext i
  simp [Finset.sum_apply,axis,mul_ite]

def unitChar : Col t → Exponent t
  | none => 0
  | some j => axis j

lemma unit_form (v : Vec t) (i : Col t) : form (unitChar i) v = proj v i := by
  cases i with
  | none => simp [unitChar,form,proj]
  | some j => exact axis_eval v j

lemma mono_pos (hx : Pos x) (a : Exponent t) : 0 < monomial a x :=
  prod_pos fun i _ => zpow_pos (hx i) _

lemma unit_eval (x : Vec t) (i : Col t) : monomial (unitChar i) x = col x i := by
  cases i with
  | none => simp [unitChar,monomial,col]
  | some j =>
    unfold unitChar monomial
    rw [prod_eq_single j]
    · simp [axis,col]
    · intro k _ hk
      simp [axis,Ne.symm hk]
    · simp

namespace Chart
variable (T : Chart S d)

def back (a : Exponent d) : Exponent t := Function.surjInv T.onto a

lemma coord_back (a : Exponent d) : T.coord (T.back a) = a :=
  Function.rightInverse_surjInv T.onto _

lemma distinguish {a b : Exponent d} (h : a ≠ b) : New S (T.back a - T.back b) := by
  by_contra hn
  unfold New at hn
  push Not at hn
  apply h
  rw [← T.coord_back a,← T.coord_back b,T.eq]
  intro v hv
  apply sub_eq_zero.mp
  change pairing v _ - pairing v _ = 0
  rw [← map_sub]
  exact hn v hv

def columns (D : Frame S r) (j : Fin r) := T.coord (unitChar (D.rep j))

lemma distinct (D : Frame S r) : Function.Injective (T.columns D) := by
  intro i j he
  have hf := (T.eq _ _).mp he
  have hh : D.slot (D.rep i) = D.slot (D.rep j) := by
    apply (D.same _ _).mpr
    intro v hv
    simpa only [unit_form] using hf v hv
  rwa [D.right,D.right] at hh

def point (x : Vec t) : Vec d := fun j => monomial (T.back (axis j)) x

lemma point_pos (hx : Pos x) : Pos (T.point x) := fun _ => mono_pos hx _

lemma pull_form (a : Exponent d) {v : Vec t} (hv : v ∈ S) :
    form (T.back a) v = form a (fun j => form (T.back (axis j)) v) := by
  have he : T.coord (T.back a) = T.coord (∑ j, a j • T.back (axis j)) := by
    rw [T.coord_back,map_sum]
    simp only [map_smul,T.coord_back,axis_decomposition]
  rw [(T.eq _ _).mp he v hv]
  change pairing v (∑ j, a j • T.back (axis j)) = _
  rw [map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,zsmul_eq_mul];rfl

lemma coordinates (hx : Pos x) (p : ℕ) :
    orders (T.point x) p = fun j => form (T.back (axis j)) (orders x p) :=
  funext fun _ => read_form hx _ _

lemma pull (hx : Pos x) (hS : ∀ p, orders x p ∈ S) (a : Exponent d) :
    monomial (T.back a) x = monomial a (T.point x) := by
  apply eq_of_valVec_eq_pos (mono_pos hx _) (mono_pos (T.point_pos hx) _)
  ext p
  apply Int.cast_injective (α := ℚ)
  rw [read_form hx,read_form (T.point_pos hx),T.coordinates hx,T.pull_form a (hS p)]

lemma recover (hx : Pos x) (hS : ∀ p, orders x p ∈ S) (i : Col t) :
    monomial (T.coord (unitChar i)) (T.point x) = col x i := by
  rw [← T.pull hx hS,← unit_eval]
  apply eq_of_valVec_eq_pos (mono_pos hx _) (mono_pos hx _)
  ext p
  apply Int.cast_injective (α := ℚ)
  rw [read_form hx,read_form hx]
  exact (T.eq _ _).mp (T.coord_back _) _ (hS p)

end Chart
end
end Erdos52.Congruence
end SourceCharacterCoordinates

/- Erdos52/ChartHeight.lean -/
section SourceChartHeight
/-! Bounds on heights and prime supports in a character chart, independent
of the input rows and the finite list of places. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

variable {t d : ℕ} {S : Space t} {x : Vec t} {C : ℝ} {P : Moduli}

def norm1 (a : Exponent t) : ℝ := ∑ i, |(a i:ℝ)|

lemma real_valuation (hx : Pos x) (a : Exponent t) (p : ℕ) :
    (valVec (monomial a x) p : ℝ) = ∑ i, (a i:ℝ)*(valVec (x i) p:ℝ) := by
  rw [valuation_monomial a x (fun i => (hx i).ne')]
  simp [linear,tupleValVec]

lemma mono_size (h : P.Bounded C x) (a : Exponent t) :
    P.size (monomial a x) ≤ norm1 a * (C*P.total) := by
  calc
    _ ≤ ∑ p ∈ P.places, ∑ j,
        |(a j : ℝ)| * (|(valVec (x j) p:ℝ)| * Real.logb 2 p) := by
      apply sum_le_sum
      intro p hp
      rw [real_valuation h.1]
      have hlo : 0 ≤ Real.logb 2 p :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (P.prime p hp).one_lt.le)
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hlo).trans
      rw [sum_mul]
      exact sum_le_sum fun j _ => le_of_eq (by rw [abs_mul,mul_assoc])
    _ = ∑ j, |(a j:ℝ)| * P.size (x j) := by
      rw [sum_comm]
      simp only [Moduli.size,mul_sum]
    _ ≤ _ := by
      rw [norm1,sum_mul]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h.2.2 j) (abs_nonneg _)

namespace Chart

variable (T : Chart S d)

def heightFactor := 1 + ∑ j, norm1 (T.back (axis j))

lemma factor_pos : 0 < T.heightFactor :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

lemma bounded_point (hC : 0 < C) (h : P.Bounded C x) :
    P.Bounded (T.heightFactor*C) (T.point x) := by
  refine ⟨T.point_pos h.1,?_,?_⟩
  · intro p hp
    rw [T.coordinates h.1,h.2.1 p hp]
    funext i
    simp [form]
  · intro i
    have hle : norm1 (T.back (axis i)) ≤ T.heightFactor := by
      apply le_add_of_nonneg_of_le zero_le_one
      exact single_le_sum (f := fun j => norm1 (T.back (axis j)))
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    rw [mul_assoc]
    exact (mono_size h _).trans (mul_le_mul_of_nonneg_right hle (mul_pos hC P.total_pos).le)

end Chart
end
end Erdos52.Congruence
end SourceChartHeight

/- Erdos52/LaurentInput.lean -/
section SourceLaurentInput
/-! The geometric input is the cancellation statement for a *fixed*
Laurent polynomial. Several independent batches may enter its conclusion.
This file isolates that input from all finite extraction and counting. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record Erdos52.Specialize
noncomputable section

variable {Ω A : Type} [Fintype A] {m r d : ℕ}

/-- If a polynomial vanishes on the entire Cartesian power of a set,
there is a one-block combination vanishing on the whole set. -/
lemma full_specialization (f : A → Ω → ℚ) (P : Ω → Prop)
    (G : (Fin m → A) → ℚ) (hg : G ≠ 0)
    (h : ∀ x, (∀ i, P (x i)) → block f G x = 0) :
    ∃ c : A → ℚ, c ≠ 0 ∧ ∀ x, P x → line f c x = 0 := by
  induction m with
  | zero =>
    have h1 : G default ≠ 0 :=
      fun h0 => hg (funext fun v => by rw [Subsingleton.elim v default]; exact h0)
    have ht := h Fin.elim0 (fun i => Fin.elim0 i)
    simp [block,h1] at ht
  | succ m ih =>
    by_cases hz : ∃ u : Fin m → Ω, (∀ i, P (u i)) ∧
        (fun j => block f (row G j) u) ≠ 0
    · obtain ⟨u,hu,hv⟩ := hz
      refine ⟨_,hv,fun x hx => ?_⟩
      rw [← slice]
      apply h
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => simpa only [Specialize.cons,Fin.cons_succ] using hu i
    · obtain ⟨a,ha⟩ := row_nonzero hg
      apply ih (row G a) ha
      intro u hu
      have he : (fun j => block f (row G j) u) = 0 := by
        by_contra hne
        exact hz ⟨u,hu,hne⟩
      exact congrFun he a

/-- The coefficient is part of the term in the local valuation. -/
def term (e : A → Fin r → Exponent d) (c : A → ℚ) (X : Fin r → Vec d) (a : A) :=
  c a * ∏ j, monomial (e a j) (X j)

def localGain (e : A → Fin r → Exponent d) (c : A → ℚ) (X : Fin r → Vec d)
    (P : Moduli) (p : ℕ) :=
  ∃ a, Precise p ((P.digits p:ℤ) + padicValRat p (term e c X a)) (∑ i, term e c X i)

def GoodBatch (e : A → Fin r → Exponent d) (c : A → ℚ) (P : Moduli)
    (C b : ℝ) (X : Fin r → Vec d) :=
  (∀ i, P.Bounded C (X i)) ∧ b ≤ P.measure.prob (localGain e c X P)

def products (a : Fin m → Exponent d) (u : Fin r → Fin m) (X : Fin r → Vec d) :=
  ∏ j, monomial (a (u j)) (X j)

/-- Hypothesis from Section 8. The input dimension is r*d. The output
polynomial is fixed before the moduli are chosen. Padding the support by
zero coefficients allows the same finite exponent list for each row. -/
def LaurentCancellation : Prop :=
  ∀ (d r : ℕ), 1 ≤ d → 1 ≤ r → ∀ (A : Type) [Fintype A] [Nonempty A],
    ∀ (e : A → Fin r → Exponent d) (c : A → ℚ), Function.Injective e → (∀ i, c i ≠ 0) →
    ∀ C b : ℝ, 0 < C → 0 < b →
    ∃ (l m : ℕ) (a : Fin m → Exponent d) (G : (Fin l → Fin r → Fin m) → ℚ),
      1 ≤ l ∧ Function.Injective a ∧ G ≠ 0 ∧
      ∀ (P : Moduli) (X : Fin l → Fin r → Vec d), (∀ i, GoodBatch e c P C b (X i)) →
        block (products a) G X = 0

lemma one_batch [Nonempty A] (h : LaurentCancellation) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (e : A → Fin r → Exponent d) (c : A → ℚ) (he : Function.Injective e) (hc : ∀ i, c i ≠ 0)
    {C b : ℝ} (hC : 0 < C) (hb : 0 < b) :
    ∃ (m : ℕ) (a : Fin m → Exponent d), Function.Injective a ∧
      ∀ P : Moduli, ∃ g : (Fin r → Fin m) → ℚ, g ≠ 0 ∧
        ∀ X, GoodBatch e c P C b X → block (features a) g X = 0 := by
  obtain ⟨l,m,a,G,_,hi,hne,hg⟩ := h d r hd hr A e c he hc C b hC hb
  refine ⟨m,a,hi,fun P => ?_⟩
  exact full_specialization (products a) (GoodBatch e c P C b) G hne (hg P)

end
end Erdos52.Congruence
end SourceLaurentInput

/- Erdos52/RelationSelection.lean -/
section SourceRelationSelection
/-! After fixing the previous record, the coefficients of a relation
can vary with its fiber. One common subset of monomials is chosen over
all fibers, so the next block has a fixed exponent matrix. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record Erdos52.Equation
noncomputable section

variable {t m r : ℕ} {B : Type} {S : Space t} {E : Finset (Vec t)}
    {C c : ℝ} {P : Moduli} {u : Col t → ℚ}

def Compatible (S : Space t) (E : Finset (Vec t)) (key : Vec t → B) :=
  ∀ x ∈ E, ∀ y ∈ E, key x = key y → ∀ p, orders x p - orders y p ∈ S

def ways (m : ℕ) := (univ : Finset (Fin m)).powerset.filter (fun I => 2 ≤ I.card)

structure Block (S : Space t) where
  width : ℕ
  positive : 1 ≤ width
  powers : Fin width → Exponent t
  pivot : Fin width
  fresh : New S (powers pivot)

namespace Block
variable (A : Block S)

def value (x : Vec t) : Vec A.width := vector A.powers x
def space := cut S (A.powers A.pivot)

lemma rank : Module.finrank ℚ A.space < Module.finrank ℚ S := cut_rank A.fresh

def fits (key : Vec t → B) (E : Finset (Vec t)) :=
  ∃ f : B → Vec A.width, ∀ x ∈ E, IsNonDegenerate (f (key x)) (A.value x)

lemma refine_key (key : Vec t → B) (h : Compatible S E key)
    (hp : ∀ x ∈ E, Pos x) :
    Compatible A.space E (fun x => (key x,A.value x)) := by
  intro x hx y hy he p
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  exact cut_mem (hp x hx) (hp y hy) (congrFun h2 A.pivot) (h x hx y hy h1 p)

end Block

variable {a : Fin m → Exponent t}

def toBlock (hs : Separate S a) (J : ways m) : Block S :=
  let I := J.val
  have h2 : 2 ≤ I.card := (mem_filter.mp J.property).2
  let j := I.min' (card_pos.mp (by omega))
  let L := I.erase j
  have hj : j ∈ I := min'_mem _ _
  have hl : 1 ≤ L.card := by
    have := card_erase_add_one hj
    unfold L
    omega
  let b : Fin L.card := ⟨0,hl⟩
  ⟨L.card,hl,fun v => a (idx L v) - a j,b,hs _ _ (mem_erase.mp (idx_mem L b)).1⟩

lemma eq_block (hs : Separate S a) (J : ways m) (g : B → Vec m) (key : Vec t → B)
    (hp : ∀ x ∈ E, Pos x)
    (hm : ∀ x ∈ E, Minimal (g (key x)) (vector a x) J.val) :
    (toBlock hs J).fits key E := by
  let I := J.val
  have h2 : 2 ≤ I.card := (mem_filter.mp J.property).2
  let j := I.min' (card_pos.mp (by omega))
  let L := I.erase j
  have hj : j ∈ I := min'_mem _ _
  refine ⟨fun z => firstCoeff L j (g z),?_⟩
  intro x hx
  let y := vector a x
  let b := g (key x)
  have h : Minimal b y I := hm x hx
  have hn (v : Fin m) : y v ≠ 0 := mono_ne (hp x hx) (a v)
  have hd : -(b j*y j) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (h.nz j hj) (hn j))
  have he (U : Finset (Fin m)) :
      (∑ v ∈ U, b v / (-b j) * (y v / y j)) = (∑ v ∈ U, b v*y v) / -(b j*y j) := by
    rw [sum_div]
    exact sum_congr rfl fun v _ => by rw [div_mul_div_comm,neg_mul]
  have hv : IsNonDegenerate (firstCoeff L j b) (ratios L j y) := by
    apply from_subset L (fun v => b v/(-b j)) (fun v => y v/y j)
    · rw [he,h.erase_sum hj,div_self hd]
    · intro U hU hne
      rw [he]
      apply div_ne_zero _ hd
      apply h.proper U (hU.trans (erase_subset _ _)) hne
      exact fun e => notMem_erase j I (hU (e ▸ hj))
  have hv' : (toBlock hs J).value x = ratios L j y := by
    funext v
    exact mono_sub (hp x hx) (a (idx L v)) (a j)
  rwa [hv']

lemma two_terms {b y : Vec m} {I : Finset (Fin m)}
    (h : Minimal b y I) (hn : ∀ i, y i ≠ 0) : 2 ≤ I.card := by
  obtain ⟨j,hj⟩ := h.nonempty
  have ht : (I.erase j).Nonempty := by
    by_contra he
    have hs := h.erase_sum hj
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hs
    exact (neg_ne_zero.mpr (mul_ne_zero (h.nz j hj) (hn j))) hs.symm
  have := card_pos.mpr ht
  have := card_erase_add_one hj
  omega

lemma across_fibers (key : Vec t → B) (b : ℝ) (a : Fin m → Exponent t)
    (h : ∀ z ∈ E.image key, let F := E.filter fun x => key x = z
      ∃ g : Vec m, g ≠ 0 ∧ b*F.card ≤ ((F.filter fun x => dot g (vector a x) = 0).card:ℝ)) :
    ∃ g : B → Vec m, (∀ x ∈ E, g (key x) ≠ 0) ∧ b*E.card ≤
      ((E.filter fun x => dot (g (key x)) (vector a x) = 0).card:ℝ) := by
  choose! g hg hl using h
  let U := E.filter fun x => dot (g (key x)) (vector a x) = 0
  have he := card_eq_sum_card_fiberwise (s := E) (t := E.image key) (f := key)
    (fun _ hx => mem_image_of_mem _ hx)
  have hu := card_eq_sum_card_fiberwise (s := U) (t := E.image key) (f := key)
    (fun _ hx => mem_image_of_mem _ (mem_filter.mp hx).1)
  refine ⟨g,fun x hx => hg _ (mem_image_of_mem _ hx),?_⟩
  change b*E.card ≤ (U.card:ℝ)
  rw [hu,he,Nat.cast_sum,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro z hz
  apply (hl z hz).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,hv⟩ := mem_filter.mp hx
  obtain ⟨hx,hz'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by rwa [hz']⟩,hz'⟩

end
end Erdos52.Congruence
end SourceRelationSelection

/- Erdos52/RankStep.lean -/
section SourceRankStep
/-! One rank step, uniform in the moduli, coefficients, and existing
partition. Only the space of directions determines the finite menu. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record Erdos52.Equation
noncomputable section

variable {t m r : ℕ} {B : Type} {S : Space t} {E : Finset (Vec t)}
    {C c : ℝ} {P : Moduli} {u : Col t → ℚ}

theorem choose_relation {a : Fin m → Exponent t} (sep : Separate S a)
    (key : Vec t → B) (hp : ∀ x ∈ E, Pos x) (hne : E.Nonempty)
    (g : B → Vec m) (hg : ∀ x ∈ E, g (key x) ≠ 0)
    {b : ℝ} (hb : 0 < b) (h : b*E.card ≤
      ((E.filter fun x => dot (g (key x)) (vector a x) = 0).card:ℝ)) :
    ∃ J : ways m, ∃ F ⊆ E, F.Nonempty ∧ (b/(2:ℝ)^m)*E.card ≤ (F.card:ℝ) ∧
      (toBlock sep J).fits key F := by
  let U := E.filter fun x => dot (g (key x)) (vector a x) = 0
  let R := fun x I => Minimal (g (key x)) (vector a x) I
  have hl : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hu : U.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hb hl).trans_le h))
  have hw : ((ways m).card:ℝ) ≤ (2:ℝ)^m := by
    have h0 : (ways m).card ≤ 2^m := (card_filter_le _ _).trans (by simp)
    exact_mod_cast h0
  have hcover (x : Vec t) (hx : x ∈ U) : ∃ I ∈ ways m, R x I := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨I,hI,hr⟩ := minimal_exists (hg x hx) he
    exact ⟨I,mem_filter.mpr ⟨hI,two_terms hr (fun j => mono_ne (hp x hx) (a j))⟩,hr⟩
  have hb' : 0 < b/(2:ℝ)^m*E.card := by positivity
  have hbudget : ((ways m).card:ℝ)*(b/(2:ℝ)^m*E.card) ≤ U.card := by
    apply (mul_le_mul_of_nonneg_right hw hb'.le).trans
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
    exact h
  obtain ⟨I,hI,hf⟩ := Refine.shared_choice R hu hcover hbudget
  have hsub : U.filter (fun x => R x I) ⊆ E := (filter_subset _ _).trans (filter_subset _ _)
  exact ⟨⟨I,hI⟩,_,hsub,card_pos.mp (Nat.cast_pos.mp (hb'.trans_le hf)),hf,
    eq_block sep ⟨I,hI⟩ g key (fun x hx => hp x (hsub hx)) (fun _ hx => (mem_filter.mp hx).2)⟩

theorem rank_step (escape : DeterminantEscape) (D : Frame S r) (hl : ∃ i, D.Lone i)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ (m : ℕ) (a : Fin m → Exponent t) (sep : Separate S a) (β : ℝ), 0 < β ∧
    ∀ (P : Moduli) (u : Col t → ℚ), Signed u → ∀ E : Finset (Vec t),
      E.Nonempty → Inputs P C c u E → ∀ (B : Type) (key : Vec t → B),
        Compatible S E key → ∃ J : ways m, ∃ F ⊆ E, F.Nonempty ∧
          β*E.card ≤ (F.card:ℝ) ∧ (toBlock sep J).fits key F := by
  obtain ⟨m,a,sep,hv⟩ := escape t r S D hl (C+C) (batchRate c r) (by positivity) (rate_pos hc r)
  obtain ⟨i,hi⟩ := hl
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr (Fin.pos (D.slot none))
  have hb := div_pos (rate_pos hc r) hr
  refine ⟨m,a,sep,(batchRate c r / r)/(2:ℝ)^m,by positivity,?_⟩
  intro P u hu E he hin B key hco
  obtain ⟨g,hg,hl⟩ := across_fibers (E := E) key (batchRate c r / r) a (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    let F := E.filter fun y => key y = key x
    have hf : F.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have ht : Inputs P C c u F := fun y hy => hin y (mem_filter.mp hy).1
    apply positive_relation D hi hu hc ht _ hf hv
    intro v hv w hw
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    exact hco v hv w hw (hv'.trans hw'.symm))
  exact choose_relation sep key (fun x hx => (hin x hx).1.1) he g hg hb hl

end
end Erdos52.Congruence
end SourceRankStep

/- Erdos52/CongruenceDescent.lean -/
section SourceCongruenceDescent
/-! Rank descent with a finite set of block lengths. All shapes and
the common retained fraction are fixed before the moduli and test values. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

variable {t : ℕ} {B : Type} {S : Space t} {E F : Finset (Vec t)}
    {C c : ℝ} {l : List ℕ} {key : Vec t → B}

def Legal (E : Finset (Vec t)) (key : Vec t → B) (a : Powers t l) :=
  ∀ z, Equations l (fun v => ∃ x ∈ E, key x = z ∧ eval l a x = v)

def Complete (E : Finset (Vec t)) (key : Vec t → B) (a : Powers t l) :=
  ∃ (U : Space t) (r : ℕ) (D : Frame U r), (¬ ∃ i, D.Lone i) ∧
    Compatible U E (fun x => (key x,eval l a x))

lemma legal_add (A : Block S) {a : Powers t l} (hf : A.fits key F) (hs : E ⊆ F)
    (h : Legal E (fun x => (key x,A.value x)) a) :
    Legal E key (l := A.width::l) (A.powers,a) := by
  obtain ⟨g,hg⟩ := hf
  intro z
  rw [Equations]
  refine ⟨A.positive,⟨g z,?_⟩,?_⟩
  · intro u v hw
    obtain ⟨x,hx,rfl,he⟩ := hw
    change (A.value x,eval l a x) = (u,v) at he
    rw [← (Prod.mk.inj he).1]
    exact hg x (hs hx)
  · intro u
    have hp : (fun v => ∃ x ∈ E, key x = z ∧ eval (A.width::l) (A.powers,a) x = (u,v)) =
        (fun v => ∃ x ∈ E, (key x,A.value x) = (z,u) ∧ eval l a x = v) := by
      funext v
      apply propext
      change (∃ x ∈ E, key x = z ∧ (A.value x,eval l a x) = (u,v)) ↔ _
      simp only [Prod.mk.injEq,and_assoc]
    rw [hp]
    exact h (z,u)

lemma complete_add (A : Block S) {a : Powers t l}
    (h : Complete E (fun x => (key x,A.value x)) a) :
    Complete E key (l := A.width::l) (A.powers,a) := by
  obtain ⟨U,r,D,hn,hc⟩ := h
  refine ⟨U,r,D,hn,?_⟩
  intro x hx y hy he
  change (key x,A.value x,eval l a x) = (key y,A.value y,eval l a y) at he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  obtain ⟨h2,h3⟩ := Prod.mk.inj h2
  exact hc x hx y hy (Prod.ext (Prod.ext h1 h2) h3)

lemma uniform_lower {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ f i := by
  by_cases he : Nonempty ι
  · let _ := he
    obtain ⟨i,_,hi⟩ := univ.exists_min_image f univ_nonempty
    exact ⟨f i,h i,fun j => hi j (mem_univ _)⟩
  · exact ⟨1,one_pos,fun i => (he ⟨i⟩).elim⟩

def Produces (S : Space t) (C c : ℝ) (L : Finset (List ℕ)) (ρ : ℝ) : Prop :=
  ∀ (P : Moduli) (u : Col t → ℚ), Signed u →
    ∀ E : Finset (Vec t), E.Nonempty → Inputs P C c u E →
    ∀ (B : Type) (key : Vec t → B), Compatible S E key →
    ∃ l ∈ L, ∃ (a : Powers t l) (F : Finset (Vec t)), F ⊆ E ∧ F.Nonempty ∧
      ρ*E.card ≤ (F.card:ℝ) ∧ Legal F key a ∧ Complete F key a

lemma stop {r : ℕ} (D : Frame S r) (hl : ¬ ∃ i, D.Lone i) :
    Produces S C c {[]} 1 := by
  intro P u hu E he hin B key hco
  refine ⟨[],mem_singleton_self _,(),E,Subset.rfl,he,by simp,fun _ => trivial,
    S,r,D,hl,?_⟩
  intro x hx y hy h
  exact hco x hx y hy (Prod.mk.inj h).1

lemma descend {r : ℕ} (escape : DeterminantEscape) (D : Frame S r)
    (hl : ∃ i, D.Lone i) (hC : 0 < C) (hc : 0 < c)
    (ih : ∀ A : Block S, ∃ L ρ, 0 < ρ ∧ Produces A.space C c L ρ) :
    ∃ L ρ, 0 < ρ ∧ Produces S C c L ρ := by
  obtain ⟨m,a,sep,β,hβ,hstep⟩ := rank_step escape D hl hC hc
  let A := fun J : ways m => toBlock sep J
  have hsmall : ∀ J : ways m, ∃ L ρ, 0 < ρ ∧ Produces (A J).space C c L ρ :=
    fun J => ih (A J)
  choose L ρ hρ hsub using hsmall
  obtain ⟨b,hb,hb'⟩ := uniform_lower ρ hρ
  let shapes := univ.biUnion (fun J : ways m => (L J).image (List.cons (A J).width))
  refine ⟨shapes,b*β,mul_pos hb hβ,?_⟩
  intro P u hu E he hin B key hco
  obtain ⟨J,F,hf,hne,hsize,hfits⟩ := hstep P u hu E he hin B key hco
  have hin' : Inputs P C c u F := fun x hx => hin x (hf hx)
  have hkey : Compatible S F key := fun x hx y hy => hco x (hf hx) y (hf hy)
  have hn := (A J).refine_key key hkey (fun x hx => (hin' x hx).1.1)
  obtain ⟨l,hl',a',G,hg,hg',hbig,hlegal,hcomplete⟩ :=
    hsub J P u hu F hne hin' _ _ hn
  refine ⟨(A J).width::l,mem_biUnion.mpr ⟨J,mem_univ _,mem_image_of_mem _ hl'⟩,
    ((A J).powers,a'),G,hg.trans hf,hg',?_,legal_add (A J) hfits hg hlegal,
    complete_add (A J) hcomplete⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsize hb.le).trans
    ((mul_le_mul_of_nonneg_right (hb' J) (Nat.cast_nonneg _)).trans hbig)

theorem uniform_records (escape : DeterminantEscape) (hC : 0 < C) (hc : 0 < c)
    (S : Space t) : ∃ L ρ, 0 < ρ ∧ Produces S C c L ρ := by
  suffices go : ∀ n : ℕ, ∀ U : Space t, Module.finrank ℚ U = n →
      ∃ L ρ, 0 < ρ ∧ Produces U C c L ρ from go _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU
    obtain ⟨r,⟨D⟩⟩ := exists_frame U
    by_cases hl : ∃ i, D.Lone i
    · apply descend escape D hl hC hc
      intro A
      exact ih _ (A.rank.trans_eq hU) A.space rfl
    · exact ⟨{[]},1,one_pos,stop D hl⟩

end
end Erdos52.Congruence
end SourceCongruenceDescent

/- Erdos52/SimultaneousCongruences.lean -/
section SourceSimultaneousCongruences
/-! Simultaneous congruence bound with the coefficient 2t. A single
threshold is used across all retained shapes and all choices of moduli. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record
noncomputable section

variable {t : ℕ} {l : List ℕ} {F : Finset (Vec t)} {a : Powers t l}

lemma terminal_at_root (hp : ∀ x ∈ F, Pos x) (h : Complete F (fun _ => ()) a) :
    Nonempty (Terminal F a) := by
  obtain ⟨S,r,D,hl,hc⟩ := h
  exact ⟨D.terminal hl hp (fun x hx y hy he => hc x hx y hy (Prod.ext rfl he))⟩

/-- The input rows need no upper bound on the height of their individual
entries beyond the explicit weighted support bound in Inputs. -/
def SimultaneousCongruences : Prop :=
  ∀ (t J : ℕ) (θ ζ C c : ℝ), 0 ≤ θ → 0 < ζ → 0 < C → 0 < c →
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
    ∀ N : ℕ, 1 ≤ N → ∀ E : Finset (Vec t), (∀ j, (E.image fun x => x j).card ≤ N) →
    ∀ z : Vec t, (∀ j, 0 < z j) → (∀ x ∈ E, ∀ j, mulOverlap Z n θ (x j / z j)) →
    ∀ P : Moduli, ∀ u : Col t → ℚ, Signed u → Inputs P C c u E →
    (E.card:ℝ) ≤ (N:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+ζ)

theorem simultaneous_congruences (gp : CommonPrimeSupportGeneralPosition)
    (escape : DeterminantEscape) : SimultaneousCongruences := by
  intro t J θ ζ C c ht hzeta hC hc
  obtain ⟨L,ρ,hρ,hr⟩ := uniform_records escape hC hc (⊤ : Space t)
  have hcount := fun l : List ℕ => retained_rows gp l t J ht hzeta hρ
  choose n₀ hn₀ using hcount
  refine ⟨L.sup n₀,?_⟩
  intro n hn Z hz hp hsize N hN E hE z hz' hm P u hu hin
  by_cases he : E.Nonempty
  · obtain ⟨l,hl,a,F,hF,hne,hkeep,hlegal,hterm⟩ :=
      hr P u hu E he hin Unit (fun _ => ()) (fun _ _ _ _ _ _ => Submodule.mem_top)
    obtain ⟨hterminal⟩ := terminal_at_root (fun x hx => (hin x (hF hx)).1.1) hterm
    exact hn₀ l n ((le_sup (f := n₀) hl).trans hn) Z hz hp hsize N hN E F hF
      hkeep hE z hz' hm a _ (hlegal ()) (fun x hx => ⟨x,hx,rfl,rfl⟩) hterminal
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    positivity

end
end Erdos52.Congruence
end SourceSimultaneousCongruences

/- Erdos52/LaurentCongruences.lean -/
section SourceLaurentCongruences
/-! From the fixed Laurent-polynomial cancellation hypothesis to
simultaneous congruences. The determinant, the direction space and the
list of possible record lengths are all independent of the prime set. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Record Erdos52.Specialize
noncomputable section

variable {t r d : ℕ} {S : Space t}

def sgn (σ : Equiv.Perm (Fin r)) : ℚ := (Equiv.Perm.sign σ : ℤ)

lemma sign_ne (σ : Equiv.Perm (Fin r)) : sgn σ ≠ 0 := by
  unfold sgn
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

namespace Chart
variable (T : Chart S d) (D : Frame S r)

def detPowers (σ : Equiv.Perm (Fin r)) (i : Fin r) := T.columns D (σ.symm i)

lemma detPowers_inj : Function.Injective (T.detPowers D) := by
  intro σ τ h
  have he : σ.symm = τ.symm := by
    apply Equiv.ext
    intro i
    exact T.distinct D (congrFun h i)
  exact congrArg Equiv.symm he

include T in
lemma positive_dimension (h : ∃ i, D.Lone i) : 1 ≤ d := by
  obtain ⟨i,hi⟩ := h
  by_contra! hn
  have he : T.columns D (D.slot none) = T.columns D (D.slot (some i)) := by
    funext j
    have hj := j.isLt
    omega
  exact (show (none : Col t) ≠ some i by simp) (hi none (T.distinct D he))

variable {X : Fin r → Vec t}

lemma det_term (hx : ∀ j, Pos (X j)) (hs : ∀ j p, orders (X j) p ∈ S)
    (σ : Equiv.Perm (Fin r)) :
    term (T.detPowers D) sgn (fun i => T.point (X i)) σ =
      sgn σ * ∏ j, D.matrix X (σ j) j := by
  unfold term
  congr 1
  rw [← Equiv.prod_comp σ (fun i => monomial (T.detPowers D σ i) (T.point (X i)))]
  apply prod_congr rfl
  intro j _
  rw [detPowers,Equiv.symm_apply_apply]
  exact T.recover (hx _) (hs _) (D.rep j)

lemma transfer_locus {P : Moduli} {C b : ℝ} (hc : 0 < C) (h : Locus D P C b X) :
    GoodBatch (T.detPowers D) sgn P (T.heightFactor*C) b (fun i => T.point (X i)) := by
  obtain ⟨hx,hs,hh⟩ := h
  have hp : ∀ i, Pos (X i) := fun i => (hx i).1
  have he : ∑ σ, term (T.detPowers D) sgn (fun i => T.point (X i)) σ =
      (D.matrix X).det := by
    rw [Matrix.det_apply']
    exact sum_congr rfl fun σ _ => T.det_term D hp hs σ
  refine ⟨fun j => T.bounded_point hc (hx j),hh.trans (P.measure.mono ?_)⟩
  intro p _ hg
  refine ⟨1,?_⟩
  rw [he,T.det_term D hp hs,show sgn (1 : Equiv.Perm (Fin r)) = 1 by simp [sgn],one_mul]
  exact (hg 1).2

end Chart

theorem escape_of_laurent (hl : LaurentCancellation) : DeterminantEscape := by
  intro t r S D hD C b hC hb
  obtain ⟨d,⟨T⟩⟩ := chart_exists S
  have hd := T.positive_dimension D hD
  have hr : 1 ≤ r := Fin.pos (D.slot none)
  obtain ⟨m,a,ha,hg⟩ := one_batch hl hd hr (T.detPowers D) sgn (T.detPowers_inj D)
    sign_ne (mul_pos T.factor_pos hC) hb
  refine ⟨m,fun j => T.back (a j),fun i j h => T.distinguish (ha.ne h),?_⟩
  intro P
  obtain ⟨g,hg',hgood⟩ := hg P
  refine ⟨g,hg',?_⟩
  intro X hx
  have hzero := hgood _ (T.transfer_locus D hC hx)
  apply Eq.trans _ hzero
  apply sum_congr rfl
  intro u _
  apply congrArg (g u * ·)
  apply prod_congr rfl
  exact fun j _ => T.pull (hx.1 j).1 (hx.2.1 j) (a (u j))

theorem simultaneous_of_laurent (gp : CommonPrimeSupportGeneralPosition)
    (hl : LaurentCancellation) : SimultaneousCongruences :=
  simultaneous_congruences gp (escape_of_laurent hl)

end
end Erdos52.Congruence
end SourceLaurentCongruences

/- Erdos52/WordRows.lean -/
section SourceWordRows
/-! The signs in the dyadic concatenation are fixed before any word
or output value is selected. A word gives one ordered tuple of labels. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Refine
noncomputable section

structure Layout (m t : ℕ) where
  labels : Word m → Vec t
  injective : Function.Injective labels
  entries : ∀ {F} {w}, w ∈ tuples F m → ∀ j, labels w j ∈ F
  sign : Vec t
  pm : ∀ j, sign j = 1 ∨ sign j = -1
  evaluate : ∀ (y : ℚ → ℚ) w, signed y m w = ∑ i, sign i*y (labels w i)

def doubleLayout {m t : ℕ} (L : Layout m t) : Layout (m+1) (t+t) where
  labels w := Fin.append (L.labels w.1) (L.labels w.2)
  injective := by
    intro u v h
    change Word m × Word m at u v
    change Fin.append (L.labels u.1) (L.labels u.2) = Fin.append (L.labels v.1) (L.labels v.2) at h
    apply Prod.ext
    · apply L.injective
      funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd t i)
    · apply L.injective
      funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd t i)
  entries := by
    intro F w hw j
    change w ∈ tuples F m ×ˢ tuples F m at hw
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    cases j using Fin.addCases with
    | left i => simpa only [Fin.append_left] using L.entries h1 i
    | right i => simpa only [Fin.append_right] using L.entries h2 i
  sign := Fin.append L.sign (fun j => -L.sign j)
  pm := by
    intro j
    cases j using Fin.addCases with
    | left i => simpa only [Fin.append_left] using L.pm i
    | right i =>
      rw [Fin.append_right]
      rcases L.pm i with h|h <;> simp [h]
  evaluate := by
    intro y w
    change signed y m w.1 - signed y m w.2 = _
    rw [Fin.sum_univ_add,L.evaluate,L.evaluate]
    simp only [Fin.append_left,Fin.append_right,neg_mul,sum_neg_distrib,sub_eq_add_neg]

def layout : (m : ℕ) → Layout m (2^m)
  | 0 => { labels := fun w _ => w
           injective := fun _ _ h => congrFun h ⟨0,by simp⟩
           entries := fun h _ => h
           sign := fun _ => 1
           pm := fun _ => Or.inl rfl
           evaluate := by intro y w; change y w = ∑ _ : Fin (2^0), 1*y w; simp }
  | m+1 => (show 2^m+2^m = (2:ℕ)^(m+1) by rw [pow_succ,mul_two]) ▸ doubleLayout (layout m)

variable {m t : ℕ}

def test (L : Layout m t) (q : ℚ) : Col t → ℚ
  | none => -q
  | some i => L.sign i

lemma signed_test (L : Layout m t) (q : ℚ) : Signed (test L q) := L.pm

lemma expression_eq (L : Layout m t) (x : Vec t) (q : ℚ) :
    expression (test L q) x = (∑ i, L.sign i*x i) - q := by
  rw [expression,Fintype.sum_option]
  simp only [test,col,mul_one]
  ring

lemma exact_test (L : Layout m t) {F : Finset ℚ} {y : ℚ → ℚ} {b : ℚ}
    {w : Word m} (hw : w ∈ sums F y m b) (A : ℚ) :
    ∑ j, L.sign j*(y (L.labels w j) / A) = b / A := by
  have he := (mem_filter.mp hw).2
  rw [← he,L.evaluate,sum_div]
  exact sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm

lemma close_test (L : Layout m t) {p : ℕ} {d : ℤ} (hp : p.Prime)
    {x y : Vec t} {b : ℚ} (he : ∑ j, L.sign j*y j = b)
    (hu : ∀ j, LocalUnit p (x j)) (hv : ∀ j, Precise p d (x j-y j)) :
    Success p d (test L b) x := by
  refine ⟨hu,?_⟩
  rw [expression_eq,← he,← sum_sub_distrib]
  apply Precise.sum hp
  intro i _
  rw [← mul_sub]
  exact (unit_product_iff hp (signs_unit p (L.pm i))).mpr (hv i)

end
end Erdos52.Congruence
end SourceWordRows

/- Erdos52/SparseTransfer.lean -/
section SourceSparseTransfer
/-! Turn coordinated tests on a residue fiber into a bound for each
signed value. The number of possible modulus rows is paid only once. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Congruence
open Erdos52.Path Erdos52.Refine
noncomputable section

variable {m t J n : ℕ} {θ ζ a C c : ℝ} {Z F : Finset ℚ}

def UniformCount (n J t : ℕ) (θ ζ C c : ℝ) :=
  ∀ Z : Finset ℚ, Z.Nonempty → Positive Z → Z.card ≤ n^J →
    ∀ N : ℕ, 1 ≤ N → ∀ E : Finset (Vec t), (∀ j, (E.image fun x => x j).card ≤ N) →
    ∀ z : Vec t, (∀ j, 0 < z j) → (∀ x ∈ E, ∀ j, mulOverlap Z n θ (x j/z j)) →
    ∀ P : Moduli, ∀ u : Col t → ℚ, Signed u → Inputs P C c u E →
    (E.card:ℝ) ≤ (N:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+ζ)

def closeAt (P : Moduli) (g y : ℚ → ℚ) (A : ℚ) (i : ℚ) (p : ℕ) :=
  LocalUnit p (g i) ∧ Precise p (P.digits p) (g i - y i/A)

/-- The modulus may depend on the ordered tuple, even inside one
signed-value fiber. -/
structure Fiber (Z F : Finset ℚ) (y : ℚ → ℚ) (n t : ℕ) (a θ C c : ℝ) where
  g : ℚ → ℚ
  A : ℚ
  z : ℚ
  positive : 0 < z
  inj : Set.InjOn g (↑F : Set ℚ)
  overlaps : ∀ i ∈ F, mulOverlap Z n θ (g i/z)
  rows : Finset Moduli
  few : (rows.card:ℝ) ≤ (n:ℝ)^(a/4)
  tested : ∀ x : Vec t, (∀ j, x j ∈ F) →
    ∃ P ∈ rows, P.Bounded C (g ∘ x) ∧
      c ≤ P.measure.prob (fun p => ∀ j, closeAt P g y A (x j) p)

namespace Fiber
variable {y : ℚ → ℚ} (H : Fiber Z F y n t a θ C c) (L : Layout m t)

def pack (w : Word m) : Vec t := H.g ∘ L.labels w

lemma pack_inj {b : ℚ} : Set.InjOn (H.pack L) (↑(sums F y m b) : Set (Word m)) := by
  intro u hu v hv he
  apply L.injective
  funext i
  exact H.inj (L.entries (mem_filter.mp hu).1 i) (L.entries (mem_filter.mp hv).1 i)
    (congrFun he i)

def setAt (b : ℚ) (P : Moduli) :=
  ((sums F y m b).image (H.pack L)).filter fun x =>
    P.Bounded C x ∧ c ≤ P.score (test L (b/H.A)) x

lemma covered (b : ℚ) :
    (sums F y m b).image (H.pack L) ⊆ H.rows.biUnion (H.setAt L b) := by
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  obtain ⟨P,hp,hb,hc⟩ := H.tested (L.labels w) (L.entries (mem_filter.mp hw).1)
  refine mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨mem_image_of_mem _ hw,hb,?_⟩⟩
  apply hc.trans
  apply Weights.mono
  intro p hp' h
  exact close_test L (P.prime p hp') (y := fun j => y (L.labels w j)/H.A)
    (exact_test L hw H.A) (fun j => (h j).1) (fun j => (h j).2)

lemma cap (hcount : UniformCount n J t θ ζ C c)
    (hz : Z.Nonempty) (hp : Positive Z) (hsize : Z.card ≤ n^J)
    (hf : F.Nonempty) (b : ℚ) (P : Moduli) :
    ((H.setAt L b P).card:ℝ) ≤ (F.card:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+ζ) := by
  apply hcount Z hz hp hsize F.card (card_pos.mpr hf) (H.setAt L b P) _
      (fun _ => H.z) (fun _ => H.positive) _ P (test L (b/H.A)) (signed_test _ _)
  · exact fun _ h => (mem_filter.mp h).2
  · intro j
    apply le_trans _ (card_image_le (s := F) (f := H.g))
    apply card_le_card
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    exact mem_image_of_mem _ (L.entries (mem_filter.mp hw).1 j)
  · intro x hx j
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    exact H.overlaps _ (L.entries (mem_filter.mp hw).1 j)

include H L in
lemma sum_bound (hcount : UniformCount n J t θ (a/4) C c)
    (hz : Z.Nonempty) (hp : Positive Z) (hsize : Z.card ≤ n^J)
    (hf : F.Nonempty) (hn : 0 < (n:ℝ)) (b : ℚ) :
    ((sums F y m b).card:ℝ) ≤ (F.card:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+a/2) := by
  let V := (F.card:ℝ)^(t/2)*(n:ℝ)^(2*t*θ+a/4)
  calc
    _ = (((sums F y m b).image (H.pack L)).card:ℝ) := by rw [card_image_of_injOn (H.pack_inj L)]
    _ ≤ ∑ P ∈ H.rows, ((H.setAt L b P).card:ℝ) := by
      exact_mod_cast (card_le_card (H.covered L b)).trans card_biUnion_le
    _ ≤ H.rows.card * V := by
      simpa only [sum_const,nsmul_eq_mul] using
        sum_le_sum (s := H.rows) (fun P _ => H.cap L hcount hz hp hsize hf b P)
    _ ≤ (n:ℝ)^(a/4)*V := mul_le_mul_of_nonneg_right H.few (by unfold V; positivity)
    _ = _ := by
      unfold V
      conv_rhs => rw [show 2*t*θ+a/2 = a/4 + (2*t*θ+a/4) by ring, Real.rpow_add hn]
      ring

end Fiber

lemma sparse_of_fiber {y : ℚ → ℚ} (hcount : UniformCount n J (2^(m+1)) θ (a/4) C c)
    (hz : Z.Nonempty) (hp : Positive Z) (hsize : Z.card ≤ n^J)
    (hn : 0 < (n:ℝ))
    (h : F.Nonempty → Nonempty (Fiber Z F y n (2^(m+1)) a θ C c)) :
    Sparse F y n m a θ := by
  intro b
  by_cases hf : F.Nonempty
  · obtain ⟨H⟩ := h hf
    have h0 := H.sum_bound (layout (m+1)) hcount hz hp hsize hf hn b
    rw [show (2:ℕ)^(m+1)/2 = 2^m by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]] at h0
    push_cast at h0
    exact h0
  · have h0 : (tuples F (m+1)).card = 0 := by
      rw [tuples_card,not_nonempty_iff_eq_empty.mp hf,card_empty,zero_pow (by positivity)]
    have he : (sums F y (m+1) b).card = 0 :=
      Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans_eq h0)
    rw [he,Nat.cast_zero]
    positivity

end
end Erdos52.Congruence
end SourceSparseTransfer

/- Erdos52/Direction.lean -/
section SourceDirection
/-! The predetermined test only sees the witnesses, a center, a base,
and the widths of one row. It does not use the sampled coordinate. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section

def coord (s : Bool) (v : Plane) := if s then v.1 else v.2

def ratio (s : Bool) (i : ℚ) := if s then i⁻¹ else i

def label (s : Bool) (e i : ℚ) := ratio s (i / e)

def witness (Δ : ℚ → Plane) (s : Bool) (i : ℚ) := coord s (Δ i)

def Fit (Δ : ℚ → Plane) (i : ℚ) :=
  (Δ i).2 ≠ 0 ∧ (Δ i).1 = i*(Δ i).2

variable {p n t : ℕ} {Z : Finset ℚ} {θ C : ℝ} {s : Bool} {i e b : ℚ}
  {P : Moduli} {Δ : ℚ → Plane}

lemma ratio_positive (s : Bool) (hi : 0 < i) : 0 < ratio s i := by
  cases s <;> simp [ratio,hi]

lemma ratio_injective (s : Bool) : Function.Injective (ratio s) := by
  cases s
  · exact fun _ _ h => h
  · exact inv_injective

lemma ratio_div (s : Bool) (i e : ℚ) : ratio s (i / e) = ratio s i / ratio s e := by
  cases s <;> simp [ratio,div_eq_mul_inv,mul_comm]

lemma label_overlap (s : Bool) (he : 0 < e) (hi : mulOverlap Z n θ i) :
    mulOverlap Z n θ (label s e i / (ratio s e)⁻¹) := by
  rw [label,ratio_div,div_inv_eq_mul,div_mul_cancel₀ _ (ratio_positive s he).ne']
  cases s
  · exact hi
  · exact mulOverlap_inv hi

lemma witness_ne (s : Bool) (hi : 0 < i) (h : Fit Δ i) : witness Δ s i ≠ 0 := by
  cases s
  · exact h.1
  · change (Δ i).1 ≠ 0
    rw [h.2]
    exact mul_ne_zero hi.ne' h.1

lemma opposite (s : Bool) (hi : 0 < i) (h : Fit Δ i) :
    witness Δ (!s) i = ratio s i * witness Δ s i := by
  cases s
  · exact h.2
  · change (Δ i).2 = i⁻¹ * (Δ i).1
    rw [h.2,inv_mul_cancel_left₀ hi.ne']

def Within (P : Moduli) (C : ℝ) (e i : ℚ) :=
  (∀ p, p ∉ P.places → valVec (i/e) p = 0) ∧ P.size (i/e) ≤ C*P.total

lemma bounded (s : Bool) (he : 0 < e) {x : Vec t}
    (h : ∀ j, 0 < x j ∧ Within P C e (x j)) : P.Bounded C (label s e ∘ x) := by
  refine ⟨fun j => ratio_positive s (div_pos (h j).1 he),?_,?_⟩
  · intro p hp
    funext j
    change (valVec (ratio s (x j / e)) p : ℚ) = 0
    cases s
    · change (valVec (x j / e) p : ℚ) = 0
      rw [(h j).2.1 p hp,Int.cast_zero]
    · change (valVec (x j / e)⁻¹ p : ℚ) = 0
      rw [valVec_inv,Finsupp.neg_apply,(h j).2.1 p hp,neg_zero,Int.cast_zero]
  · intro j
    cases s
    · exact (h j).2.2
    · change P.size (x j / e)⁻¹ ≤ C*P.total
      simpa only [Moduli.size,valVec_inv,Finsupp.neg_apply,Int.cast_neg,abs_neg] using (h j).2.2

def Rule (Δ : ℚ → Plane) (s : Bool) (e b : ℚ) (x : Vec t) (P : Moduli) (p : ℕ) :=
  ∀ j, padicValRat p (x j) = padicValRat p e ∧
    Precise p (padicValRat p (witness Δ s b) + P.digits p)
      (witness Δ s (x j) - witness Δ s b)

lemma unit_label (s : Bool) (hp : p.Prime) (hi : 0 < i) (he : 0 < e)
    (h : padicValRat p i = padicValRat p e) : LocalUnit p (label s e i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨(ratio_positive s (div_pos hi he)).ne',?_⟩
  cases s
  · change padicValRat p (i/e) = 0
    rw [padicValRat.div hi.ne' he.ne',h,sub_self]
  · change padicValRat p (i/e)⁻¹ = 0
    rw [padicValRat.inv,padicValRat.div hi.ne' he.ne',h,sub_self,neg_zero]

lemma Precise_quotient {z u : ℚ} {d : ℤ} (hp : p.Prime) (hu : u ≠ 0)
    (h : Precise p (padicValRat p u + d) z) : Precise p d (z/u) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hz : z = 0
  · rw [hz,zero_div]; exact Precise.zero _ _
  right
  rw [padicValRat.div hz hu]
  have := h.resolve_left hz
  omega

lemma rule_close (hp : p.Prime) (he : 0 < e) (hb : witness Δ s b ≠ 0)
    (hi : 0 < i) (hf : Fit Δ i) (hv : padicValRat p i = padicValRat p e)
    (hz : Precise p (padicValRat p (witness Δ s b) + P.digits p)
      (witness Δ s i - witness Δ s b)) :
    closeAt P (label s e) (witness Δ (!s)) (ratio s e * witness Δ s b) i p := by
  have hu := unit_label s hp hi he hv
  refine ⟨hu,?_⟩
  rw [opposite s hi hf,show ratio s i * witness Δ s i / (ratio s e * witness Δ s b) =
      label s e i * (witness Δ s i / witness Δ s b) by rw [label,ratio_div,div_mul_div_comm]]
  rw [show label s e i - label s e i * (witness Δ s i / witness Δ s b) =
      label s e i * (-(witness Δ s i - witness Δ s b) / witness Δ s b) by
        rw [neg_sub,sub_div,div_self hb,mul_sub,mul_one]]
  exact (unit_product_iff hp hu).mpr (Precise_quotient hp hb hz.neg)

end
end Erdos52.Sample
end SourceDirection
