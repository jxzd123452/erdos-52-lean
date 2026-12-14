import V9
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.NumberTheory.Height.NumberField

/- Erdos52/TiltedTerms.lean -/
section PortTiltedTerms
open Finset
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section
variable {I A : Type} [Fintype A] {e : A → I → ℤ}


/-! The operator X_j ∂/∂X_j − b_j kills the monomial with exponent b.
For a fixed target a, choose a separating coordinate for each other
exponent. All the resulting polynomials still contain the target term.
Dividing the new polynomial by the old one gives the logarithmic
Jacobian for the chart with one coordinate replaced by F / X_j^b_j. -/

structure Selector (e : A → I → ℤ) where
  pick : A → A → I
  apart : ∀ a b, a ≠ b → e a (pick a b) ≠ e b (pick a b)

omit [Fintype A] in
lemma selector [Nonempty I] (he : Function.Injective e) : Nonempty (Selector e) := by
  have sep (a b : A) : ∃ j, a ≠ b → e a j ≠ e b j := by
    by_cases h : a = b
    · exact ⟨Classical.arbitrary _,fun h' => (h' h).elim⟩
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp (mt (@he a b) h)
      exact ⟨j,fun _ => hj⟩
  choose f hf using sep
  exact ⟨⟨f,hf⟩⟩

namespace Selector
variable (s : Selector e)

def factor (a b i : A) : ℤ :=
  if a = b then 1 else e i (s.pick a b) - e b (s.pick a b)

def mult (a : A) (S : Finset A) (i : A) : ℚ :=
  ∏ b ∈ S, (s.factor a b i : ℚ)

def stage (t : A → ℚ) (a : A) (S : Finset A) := ∑ i, s.mult a S i * t i

omit [Fintype A] in
lemma mult_ne (a : A) (S : Finset A) : s.mult a S a ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro b _
  have hh : s.factor a b a ≠ 0 := by
    unfold factor
    split
    · exact one_ne_zero
    · next h => exact sub_ne_zero.mpr (s.apart a b h)
  exact Int.cast_ne_zero.mpr hh

omit [Fintype A] in
lemma eliminated (a i : A) {S : Finset A} (hi : i ∈ S) (h : a ≠ i) :
    s.mult a S i = 0 := by
  apply prod_eq_zero hi
  simp [factor,h]

lemma start (t : A → ℚ) (a : A) : s.stage t a ∅ = ∑ i, t i := by
  simp [stage,mult]

lemma finish (t : A → ℚ) (a : A) : s.stage t a univ = s.mult a univ a * t a := by
  unfold stage
  rw [sum_eq_single a]
  · intro i hi h
    rw [s.eliminated a i hi (Ne.symm h),zero_mul]
  · simp

lemma step (t : A → ℚ) (a b : A) (S : Finset A) (hb : b ∉ S) (hne : a ≠ b) :
    s.stage t a (insert b S) = ∑ i,
      ((e i (s.pick a b):ℚ) - (e b (s.pick a b):ℚ)) * (s.mult a S i * t i) := by
  apply sum_congr rfl
  intro i _
  simp only [mult,prod_insert hb,factor,ite_eq_right hne,Int.cast_sub,mul_assoc]

def gain (t : A → ℚ) (p : ℕ) (a : A) (S : Finset A) (b : A) : ℤ :=
  padicValRat p (s.stage t a S) - padicValRat p (s.stage t a (insert b S))

def options (t : A → ℚ) (p : ℕ) :=
  insert (0:ℤ) ((univ : Finset (A × Finset A × A)).image
    (fun z => s.gain t p z.1 z.2.1 z.2.2))

def peak (t : A → ℚ) (p : ℕ) := (s.options t p).max' (insert_nonempty _ _)

lemma peak_nn (t : A → ℚ) (p : ℕ) : 0 ≤ s.peak t p :=
  le_max' _ _ (mem_insert_self _ _)

lemma le_peak (t : A → ℚ) (p : ℕ) (a : A) (S : Finset A) (b : A) :
    s.gain t p a S b ≤ s.peak t p :=
  le_max' (s.options t p) _ (mem_insert_of_mem (mem_image.mpr ⟨(a,S,b),mem_univ _,rfl⟩))

lemma walk (t : A → ℚ) (p : ℕ) (a : A) (S : Finset A) :
    padicValRat p (∑ i, t i) ≤ padicValRat p (s.stage t a S) + S.card * s.peak t p := by
  induction S using Finset.induction_on with
  | empty => simp [start]
  | @insert b S hb ih =>
    rw [card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have hh := s.le_peak t p a S b
    unfold gain at hh
    omega

lemma pointwise {t : A → ℚ} (ht : ∀ i, t i ≠ 0) (hs : ∑ i, t i ≠ 0)
    {p : ℕ} (hp : Nat.Prime p) (d : ℕ) (a : A)
    (h : Precise p ((d:ℤ) + padicValRat p (t a)) (∑ i, t i)) :
    (d:ℤ) ≤ Fintype.card A * s.peak t p + valVec (s.mult a univ a) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h1 := s.walk t p a univ
  rw [s.finish,padicValRat.mul (s.mult_ne _ _) (ht a),card_univ] at h1
  rw [valVec_apply_prime _ hp]
  have h2 := h.resolve_left hs
  omega

end Selector

end
end Erdos52.Jacobian
end PortTiltedTerms

/- Erdos52/TiltedCost.lean -/
section PortTiltedCost
open Finset
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section
variable {I A : Type} [Fintype A] {e : A → I → ℤ}


/-! The factors introduced by the separating operators have a fixed
total arithmetic cost. The local lower bounds therefore sum to a bound
uniform over every modulus and every list of test points. -/

namespace Selector
variable (s : Selector e)

def defect (a : A) (p : ℕ) :=
  |(valVec (s.mult a univ a) p:ℝ)| * Real.logb 2 p

def overhead :=
  ∑ a, ∑ p ∈ (valVec (s.mult a univ a)).support, s.defect a p

def bill (P : Moduli) (t : A → ℚ) :=
  ∑ p ∈ P.places, (s.peak t p:ℝ)*Real.logb 2 p

lemma defect_nn (a : A) (p : ℕ) : 0 ≤ s.defect a p := by
  by_cases hp : Nat.Prime p
  · exact mul_nonneg (abs_nonneg _)
      (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (show (1:ℝ) ≤ p by exact_mod_cast hp.one_lt.le))
  · simp [defect,valVec_apply,hp]

lemma overhead_nn : 0 ≤ s.overhead :=
  sum_nonneg fun a _ => sum_nonneg fun p _ => s.defect_nn a p

lemma defects_le (P : Moduli) : (∑ p ∈ P.places, ∑ a, s.defect a p) ≤ s.overhead := by
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  let U := (valVec (s.mult a univ a)).support
  calc
    _ ≤ ∑ p ∈ U ∪ P.places, s.defect a p :=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun p _ _ => s.defect_nn a p)
    _ = ∑ p ∈ U, s.defect a p := by
      symm
      apply sum_subset subset_union_left
      intro p _ hp
      have h0 : valVec (s.mult a univ a) p = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hp)
      simp [defect,h0]

lemma local_cost (P : Moduli) (t : A → ℚ) (ht : ∀ i, t i ≠ 0) (hf : ∑ i, t i ≠ 0)
    {p : ℕ} (hp : p ∈ P.places) :
    (if ∃ a, Precise p ((P.digits p:ℤ) + padicValRat p (t a)) (∑ i, t i)
      then P.wt p else 0) ≤
      (Fintype.card A:ℝ)*((s.peak t p:ℝ)*Real.logb 2 p) + ∑ a, s.defect a p := by
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ p by exact_mod_cast (P.prime p hp).one_lt.le)
  split
  · next hh =>
    obtain ⟨a,h⟩ := hh
    have hu := Int.cast_le (R := ℝ) |>.mpr (s.pointwise ht hf (P.prime p hp) _ a h)
    push_cast at hu
    have hd : s.defect a p ≤ ∑ j, s.defect j p :=
      single_le_sum (f := fun j => s.defect j p) (fun j _ => s.defect_nn j p) (mem_univ a)
    unfold Moduli.wt
    apply le_trans (mul_le_mul_of_nonneg_right hu hl)
    rw [add_mul,mul_assoc]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_abs_self _) hl).trans hd)
  · have hnn : (0:ℝ) ≤ s.peak t p := by exact_mod_cast s.peak_nn t p
    exact add_nonneg (by positivity) (sum_nonneg fun a _ => s.defect_nn _ _)

lemma lower (P : Moduli) (t : A → ℚ) (ht : ∀ i, t i ≠ 0) (hf : ∑ i, t i ≠ 0)
    (b : ℝ) (h : b ≤ P.measure.prob (fun p =>
      ∃ a, Precise p ((P.digits p:ℤ) + padicValRat p (t a)) (∑ i, t i))) :
    b * P.total ≤ Fintype.card A * s.bill P t + s.overhead := by
  apply (mul_le_mul_of_nonneg_right h P.total_pos.le).trans
  unfold Weights.prob bill
  rw [sum_mul]
  apply le_trans _ ((add_le_add le_rfl (s.defects_le P)))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have he := s.local_cost P t ht hf hp
  simp only [Moduli.measure,ite_mul,div_mul_cancel₀ _ P.total_pos.ne',zero_mul]
  split_ifs at * <;> assumption

end Selector

end
end Erdos52.Jacobian
end PortTiltedCost

/- Erdos52/TiltedAmplification.lean -/
section PortTiltedAmplification
open Finset
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section
variable {I A : Type} [Fintype A] {e : A → I → ℤ}


/-! A positive proportion of cancellation on every row of a long tuple
forces the sum of the maximal local logarithmic gains to exceed twice
the common modulus weight, provided the original sums are all nonzero. -/

variable {r d : ℕ}

def flatten (f : A → Fin r → Exponent d) (a : A) (i : Fin r × Fin d) := f a i.1 i.2

omit [Fintype A] in
lemma flatten_inj {f : A → Fin r → Exponent d} (h : Function.Injective f) :
    Function.Injective (flatten f) := by
  intro a a' he
  apply h
  funext j k
  exact congrFun he (j,k)

namespace Selector
variable (s : Selector e)

lemma amplify [Nonempty A] {b : ℝ} (hb : 0 < b) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ M : ℝ, ∀ (P : Moduli) (t : Fin l → A → ℚ), M ≤ P.total →
    (∀ i, b * P.total ≤ Fintype.card A * s.bill P (t i) + s.overhead) →
    2 * P.total < ∑ i, s.bill P (t i) := by
  let n := (Fintype.card A : ℝ)
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨l,hl⟩ := exists_nat_gt (4 * n / b)
  have hl' := (div_lt_iff₀ hb).mp hl
  have hpos : 0 < (l:ℝ) := lt_trans (by positivity) hl
  refine ⟨l,Nat.cast_pos.mp hpos, 2*s.overhead/b,?_⟩
  intro P t hM ht
  have hW := P.total_pos
  have hm := (div_le_iff₀ hb).mp hM
  have hlower : ∀ i, b * P.total / 2 ≤ n * s.bill P (t i) := by
    intro i
    have hi : b * P.total ≤ n * s.bill P (t i) + s.overhead := ht i
    linarith only [hi,hm]
  have hs := sum_le_sum (s := univ) (fun i _ => hlower i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hs
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith only [mul_lt_mul_of_pos_right hl' hW,hs]

lemma maximizer (t : A → ℚ) (p : ℕ) :
    s.peak t p = 0 ∨ ∃ (a b : A) (S : Finset A), b ∉ S ∧ a ≠ b ∧
      s.peak t p = s.gain t p a S b := by
  by_cases hz : s.peak t p = 0
  · exact Or.inl hz
  right
  have h := max'_mem (s.options t p) (insert_nonempty _ _)
  change s.peak t p ∈ s.options t p at h
  obtain ⟨⟨a,S,b⟩,_,he⟩ := mem_image.mp ((mem_insert.mp h).resolve_left hz)
  change s.gain t p a S b = s.peak t p at he
  have hb : b ∉ S := by
    intro h'
    exact hz (he.symm.trans (by simp [gain,insert_eq_of_mem h']))
  refine ⟨a,b,S,hb,?_,he.symm⟩
  rintro rfl
  apply hz
  rw [← he]
  have hh : s.stage t a (insert a S) = s.stage t a S := by
    apply sum_congr rfl
    intro i _
    simp [mult,prod_insert hb,factor]
  rw [gain,hh,sub_self]

end Selector

lemma batch_amplify [Nonempty A] {f : A → Fin r → Exponent d} (s : Selector (flatten f))
    {c : A → ℚ} (hc : ∀ i, c i ≠ 0) (C : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ l : ℕ, 1 ≤ l ∧ ∃ M : ℝ, ∀ (P : Moduli) (X : Fin l → Fin r → Vec d),
      M ≤ P.total → (∀ i, GoodBatch f c P C b (X i)) →
      (∀ i, ∑ a, term f c (X i) a ≠ 0) →
      2 * P.total < ∑ i, s.bill P (term f c (X i)) := by
  obtain ⟨l,hl,M,h⟩ := s.amplify hb
  refine ⟨l,hl,M,fun P X hW hg hn => h P _ hW fun i => ?_⟩
  apply s.lower P _ _ (hn i) b (hg i).2
  intro a
  exact mul_ne_zero (hc a) (prod_ne_zero_iff.mpr (fun j _ =>
    mono_ne ((hg i).1 j).1 _))

end
end Erdos52.Jacobian
end PortTiltedAmplification

/- Erdos52/PolynomialBatches.lean -/
section PortPolynomialBatches
open Finset
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section


/-! Encode a polynomial in all coordinates of all batches in the
coefficient-tensor format of the specialization lemma. Zero padding is
allowed but the list of exponent vectors itself is injective. -/

open Erdos52.Record Erdos52.Specialize
variable {l r d : ℕ}
abbrev Slots (l r d : ℕ) := Fin l × Fin r × Fin d
abbrev Rows (l r d : ℕ) := Fin l → Fin r → Vec d

def coords (x : Rows l r d) (i : Slots l r d) : ℚ := x i.1 i.2.1 i.2.2
def exponent (v : Slots l r d →₀ ℕ) (i : Fin l) (j : Fin r) : Exponent d :=
  fun k => v (i,j,k)

lemma encode (F : MvPolynomial (Slots l r d) ℚ) (hF : F ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Exponent d) (G : (Fin l → Fin r → Fin m) → ℚ),
      Function.Injective a ∧ G ≠ 0 ∧
      ∀ x : Rows l r d, block (products a) G x = MvPolynomial.eval (coords x) F := by
  let V := ↥F.support
  let D := (univ : Finset (V × Fin l × Fin r)).image
    (fun z => exponent z.1.val z.2.1 z.2.2)
  let ι := Fintype.equivFin ↥D
  let a : Fin (Fintype.card ↥D) → Exponent d := fun t => (ι.symm t).val
  have ha : Function.Injective a := Subtype.val_injective.comp ι.symm.injective
  have mem (v : V) (i : Fin l) (j : Fin r) : exponent v.val i j ∈ D :=
    mem_image.mpr ⟨(v,i,j),mem_univ _,rfl⟩
  let u := fun (v : V) i j => ι ⟨exponent v.val i j,mem v i j⟩
  have hu (v : V) (i : Fin l) (j : Fin r) : a (u v i j) = exponent v.val i j := by
    simp [a,u]
  have hi : Function.Injective u := by
    intro v w he
    apply Subtype.ext
    ext ⟨i,j,k⟩
    have h : exponent v.val i j = exponent w.val i j := by rw [← hu,← hu,he]
    exact Int.ofNat_inj.mp (congrFun h k)
  let G := Function.extend u (fun v => F.coeff v.val) (fun _ => 0)
  have hg (v : V) : G (u v) = F.coeff v.val := hi.extend_apply _ _ v
  refine ⟨_,a,G,ha,?_,?_⟩
  · intro hz
    obtain ⟨v,hv⟩ := MvPolynomial.support_nonempty.mpr hF
    exact MvPolynomial.mem_support_iff.mp hv ((hg ⟨v,hv⟩).symm.trans (congrFun hz _))
  intro x
  symm
  rw [MvPolynomial.eval_eq,Finset.sum_subtype F.support (fun _ => Iff.rfl)]
  unfold block
  apply Fintype.sum_of_injective u hi
  · intro v hv
    rw [show G v = 0 from Function.extend_apply' _ _ _ hv,zero_mul]
  intro v
  rw [hg]
  congr 1
  change (∏ i ∈ v.val.support, coords x i ^ v.val i) = _
  have hh := Finsupp.prod_fintype v.val (fun i n => coords x i ^ n) (fun i => pow_zero _)
  change (∏ i ∈ v.val.support, coords x i ^ v.val i) = _ at hh
  rw [hh,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [Fintype.prod_prod_type]
  simp [products,hu,monomial,exponent,coords]

end
end Erdos52.Jacobian
end PortPolynomialBatches

/- Erdos52/GenericBatches.lean -/
section PortGenericBatches
open Finset
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section


/-! If the admissible tuples have no polynomial relation, choose a
generic tuple in an ultraproduct of rational points. Every finite set
of nonvanishing conditions is enforced by one product polynomial. -/

open Filter MvPolynomial
variable {I S : Type}

abbrev Tests (I : Type) := Finset (MvPolynomial I ℚ)
def generic (I : Type) := Ultrafilter.of (atTop : Filter (Tests I))

def germCoords (u : Ultrafilter S) (X : S → I → ℚ) (i : I) : Germ (u : Filter S) ℚ :=
  (fun s => X s i : S → ℚ)

lemma avoid (X : S → I → ℚ)
    (h : ∀ F : MvPolynomial I ℚ, F ≠ 0 → ∃ s, eval (X s) F ≠ 0) :
    ∃ y : Tests I → S, ∀ F : MvPolynomial I ℚ, F ≠ 0 →
      ∀ᶠ t in (generic I : Filter (Tests I)), eval (X (y t)) F ≠ 0 := by
  let product (t : Tests I) := ∏ F ∈ t.erase 0, F
  have hp (t : Tests I) : product t ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ hF => (mem_erase.mp hF).1
  choose y hy using fun t => h _ (hp t)
  refine ⟨y,fun F hF => ?_⟩
  apply Eventually.filter_mono (Ultrafilter.of_le atTop)
  filter_upwards [eventually_ge_atTop ({F} : Tests I)] with t ht
  have hs := hy t
  unfold product at hs
  rw [map_prod] at hs
  exact prod_ne_zero_iff.mp hs _ (mem_erase.mpr ⟨hF,ht (mem_singleton_self _)⟩)

lemma avoids_values (u : Ultrafilter S) (X : S → I → ℚ)
    (h : ∀ F : MvPolynomial I ℚ, F ≠ 0 → ∀ᶠ s in (u : Filter S), eval (X s) F ≠ 0)
    (i : I) (q : ℚ) : ∀ᶠ s in (u : Filter S), X s i ≠ q := by
  have hn : MvPolynomial.X i - C q ≠ (0 : MvPolynomial I ℚ) := by
    intro hz
    have := congrArg (eval fun _ => q+1) hz
    simp at this
  simpa only [map_sub,eval_X,eval_C,sub_ne_zero] using h _ hn

lemma aeval_germ (u : Ultrafilter S) (X : S → I → ℚ) (F : MvPolynomial I ℚ) :
    aeval (germCoords u X) F =
      ((fun s => eval (X s) F : S → ℚ) : Germ (u : Filter S) ℚ) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C,eval_C]
    have he : algebraMap ℚ (Germ (u : Filter S) ℚ) =
        (Germ.coeRingHom (u : Filter S)).comp (Pi.constRingHom S ℚ) := Subsingleton.elim _ _
    rw [he]
    rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul,aeval_X,eval_X,hp]
    rfl

lemma independent (u : Ultrafilter S) (X : S → I → ℚ)
    (h : ∀ F : MvPolynomial I ℚ, F ≠ 0 → ∀ᶠ s in (u : Filter S), eval (X s) F ≠ 0) :
    AlgebraicIndependent ℚ (germCoords u X) := by
  apply algebraicIndependent_iff.mpr
  intro F hf
  rw [aeval_germ,← Germ.coe_zero] at hf
  by_contra hn
  obtain ⟨s,hs,he⟩ := ((h F hn).and (Germ.coe_eq.mp hf)).exists
  exact hs he

end
end Erdos52.Jacobian
end PortGenericBatches

/- Erdos52/PrimeFactorHeight.lean -/
section PortPrimeFactorHeight
open Finset
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section


/-! The rational coordinates reconstructed from their prime exponents
have the usual logarithmic Weil height bounded by the weighted L¹ norm. -/

open Erdos52.Record
variable {d : ℕ} {C : ℝ}

lemma prime_entry {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    valVec (p:ℚ) q = if p = q then 1 else 0 := by
  rw [valVec_apply_prime _ hq]
  split
  · next h => subst q; exact padicValRat.self hp.one_lt
  · next h =>
    have hn : ¬ q ∣ p := fun hd => h ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hn]
    rfl

lemma prime_product (x : ℚ) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    valVec (∏ p ∈ S, (p:ℚ) ^ (valVec x p)) = ∑ p ∈ S, valVec x p • valVec (p:ℚ) := by
  induction S using Finset.induction_on with
  | empty => simp [valVec_one]
  | @insert a s ha ih =>
    have has := hp a (mem_insert_self _ _)
    have hs : ∀ p ∈ s, Nat.Prime p := fun p h => hp p (mem_insert_of_mem h)
    have hn : (a:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr has.ne_zero
    rw [prod_insert ha,sum_insert ha,valVec_mul (zpow_ne_zero _ hn)
      (prod_ne_zero_iff.mpr (fun p h => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hs p h).ne_zero))),
      valuation_zpow hn,ih hs]

lemma reconstruct {x : ℚ} (hx : 0 < x) {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : ∀ q, q ∉ S → valVec x q = 0) :
    x = ∏ p ∈ S, (p:ℚ) ^ (valVec x p) := by
  apply eq_of_valVec_eq_pos hx (prod_pos (fun p h => zpow_pos
    (Nat.cast_pos.mpr (hp p h).pos) _))
  rw [prime_product x S hp]
  ext q
  rw [Finset.sum_apply']
  simp only [Finsupp.smul_apply,smul_eq_mul]
  by_cases hq : q ∈ S
  · rw [sum_eq_single_of_mem q hq]
    · rw [prime_entry (hp q hq) (hp q hq),ite_eq_left rfl,mul_one]
    · intro p h hne
      rw [prime_entry (hp p h) (hp q hq),ite_eq_right hne,mul_zero]
  rw [hs q hq]
  symm
  apply sum_eq_zero
  intro p h
  have hne : p ≠ q := fun he => hq (he ▸ h)
  by_cases hq' : q.Prime
  · rw [prime_entry (hp p h) hq',ite_eq_right hne,mul_zero]
  · simp [valVec_apply,hq']

lemma height_bound {x : Vec d} {P : Moduli} (hb : P.Bounded C x) (k : Fin d) :
    Height.logHeight₁ (x k) ≤ (C * Real.log 2) * P.total := by
  have he : x k = ∏ p ∈ P.places, (p:ℚ) ^ (valVec (x k) p) := by
    apply reconstruct (hb.1 k) P.prime
    intro p h
    have hh := congrFun (hb.2.1 p h) k
    change (valVec (x k) p : ℚ) = 0 at hh
    exact_mod_cast hh
  calc
    _ = Height.logHeight₁ (∏ p ∈ P.places, (p:ℚ) ^ (valVec (x k) p)) :=
      congrArg Height.logHeight₁ he
    _ ≤ ∑ p ∈ P.places, Height.logHeight₁ ((p:ℚ) ^ (valVec (x k) p)) :=
      Height.logHeight₁_prod_le _ _
    _ = P.size (x k) * Real.log 2 := by
      rw [Moduli.size,sum_mul]
      apply sum_congr rfl
      intro p h
      let _ : NeZero p := ⟨(P.prime _ h).ne_zero⟩
      rw [Height.logHeight₁_zpow,Rat.logHeight₁_natCast,Nat.cast_natAbs,Int.cast_abs,Real.logb,
        mul_assoc,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (hb.2.2 k) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
      exact hh.trans_eq (by ring)

end
end Erdos52.Jacobian
end PortPrimeFactorHeight

/- Erdos52/GenericUpper.lean -/
section PortGenericUpper
open Finset
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section


/-! On generic tuples of admissible points, it is enough to bound the
sum of the largest gains by twice the *one* common weight. This is an
upper-bound problem on independent variables. No cancellation condition
is included in its hypotheses. -/

open Filter MvPolynomial
variable {l r d : ℕ} {S : Type}

lemma large_weight (u : Ultrafilter S) (P : S → Moduli) (X : S → Rows l r d)
    (k : Slots l r d) {C : ℝ} (hC : 0 < C)
    (hb : ∀ t i j, (P t).Bounded C (X t i j))
    (hn : ∀ q : ℚ, ∀ᶠ t in (u : Filter S), coords (X t) k ≠ q) :
    Tendsto (fun t => (P t).total) (u : Filter S) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  let U := {q : ℚ | Height.logHeight₁ q ≤ (C * Real.log 2) * M}
  have hf : U.Finite := Northcott.finite_le (h := Height.logHeight₁ (K := ℚ)) _
  let _ : Fintype U := hf.fintype
  have hv : ∀ᶠ t in (u : Filter S), ∀ q : U, coords (X t) k ≠ q.val :=
    eventually_all.mpr fun q => hn q.val
  filter_upwards [hv] with t ht
  by_contra! h
  have hx : coords (X t) k ∈ U :=
    (height_bound (hb t k.1 k.2.1) k.2.2).trans
      (mul_le_mul_of_nonneg_left h.le (mul_pos hC (Real.log_pos (by norm_num))).le)
  exact ht ⟨_,hx⟩ rfl

def GenericUpper : Prop :=
  ∀ (l r d : ℕ) (A : Type) [Fintype A] [Nonempty A] (f : A → Fin r → Exponent d)
    (s : Selector (flatten f)) (c : A → ℚ), (∀ a, c a ≠ 0) →
  ∀ (S : Type) (u : Ultrafilter S) (P : S → Moduli) (X : S → Rows l r d)
    (C : ℝ), 0 < C → (∀ t i j, (P t).Bounded C (X t i j)) →
    Tendsto (fun t => (P t).total) (u : Filter S) atTop →
    AlgebraicIndependent ℚ (germCoords u fun t => coords (X t)) →
    ∀ᶠ t in (u : Filter S),
      (∀ i, (∑ a, term f c (X t i) a) ≠ 0) ∧
      (∑ i, s.bill (P t) (term f c (X t i))) ≤ 2 * (P t).total

theorem laurent_of_generic_upper (upper : GenericUpper) : LaurentCancellation := by
  intro d r hd hr A inst ne f c hf hc C b hC hb
  let j : Fin r := ⟨0,hr⟩
  let k : Fin d := ⟨0,hd⟩
  let _ : Nonempty (Fin r × Fin d) := ⟨(j,k)⟩
  obtain ⟨s⟩ := selector (flatten_inj hf)
  obtain ⟨l,hl,M,hlow⟩ := batch_amplify s hc C hb
  let T := {z : Moduli × Rows l r d // ∀ i, GoodBatch f c z.1 C b (z.2 i)}
  let X (t : T) := t.val.2
  let P (t : T) := t.val.1
  let xs (t : T) := coords (X t)
  by_cases h : ∀ F : MvPolynomial (Slots l r d) ℚ, F ≠ 0 → ∃ t : T, eval (xs t) F ≠ 0
  · obtain ⟨y,hy⟩ := avoid xs h
    let u := generic (Slots l r d)
    let W := P ∘ y
    let Y := X ∘ y
    let i : Fin l := ⟨0,hl⟩
    have hbnd : ∀ t i j, (W t).Bounded C (Y t i j) := fun t i j => ((y t).property i).1 j
    have hlim := large_weight u W Y (i,j,k) hC hbnd (avoids_values u (xs ∘ y) hy _)
    have hup := upper l r d A f s c hc _ u W Y C hC hbnd hlim (independent u (xs ∘ y) hy)
    obtain ⟨t,⟨hzero,hhi⟩,hM⟩ := (hup.and (hlim.eventually (eventually_ge_atTop M))).exists
    exact False.elim ((hlow _ _ hM (y t).property hzero).not_ge hhi)
  · push Not at h
    obtain ⟨F,hF,hzero⟩ := h
    obtain ⟨m,a,G,hi,hg,he⟩ := encode F hF
    refine ⟨l,m,a,G,hl,hi,hg,fun W Y hgood => ?_⟩
    rw [he]
    exact hzero ⟨(W,Y),hgood⟩

end
end Erdos52.Jacobian
end PortGenericUpper
