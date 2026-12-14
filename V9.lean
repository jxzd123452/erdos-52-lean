module

public import V9Entropy

@[expose] public section

/-! Sampling and conditional sum-product. Answer.lean discharges both arithmetic inputs. Adapted from the v11 V9 module. -/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3


/- Erdos52/Readings.lean -/
section SourceReadings
/-! A reading is reduction of one coordinate modulo one additive
subgroup per selected row. Thresholds may be negative. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section

structure Row where
  P : Moduli
  p : ℕ
  mem : p ∈ P.places

lemma Row.prime (r : Row) : r.p.Prime := r.P.prime _ r.mem

def Row.width (r : Row) := (r.P.digits r.p : ℤ)

abbrev Rows := ℕ → Row

variable {t n m J : ℕ} {C c a θ : ℝ} {E D F Z : Finset ℚ} {Δ : ℚ → Plane}
    {I : Finset ℕ} {T : Rows} {s : Bool} {u : ℕ → ℤ} {e : ℚ}

def ker (T : Rows) (I : Finset ℕ) (s : Bool) (u : ℕ → ℤ) : AddSubgroup Plane where
  carrier := {v | ∀ l ∈ I, Precise (T l).p (u l) (coord s v)}
  zero_mem' := fun l _ => by simp [coord,Precise]
  add_mem' := by
    intro v w hv hw l hl
    rw [show coord s (v+w) = coord s v + coord s w by cases s <;> rfl]
    exact Precise.add (T l).prime (hv l hl) (hw l hl)
  neg_mem' := by
    intro v hv l hl
    rw [show coord s (-v) = -coord s v by cases s <;> rfl]
    exact (hv l hl).neg

def Low (Δ : ℚ → Plane) (T : Rows) (I : Finset ℕ) (s : Bool) (u : ℕ → ℤ) (i : ℚ) :=
  ∀ l ∈ I, padicValRat (T l).p (witness Δ s i) + (T l).width ≤ u l

def read (Δ : ℚ → Plane) (T : Rows) (E : Finset ℚ) (I : Finset ℕ)
    (s : Bool) (u : ℕ → ℤ) : Test Plane ℚ where
  ker := ker T I s u
  low := E.filter (Low Δ T I s u)

/-- All tests are on the original labels. Neither a residue class nor
a signed value appears in this transfer property. -/
def Transfer (Δ : ℚ → Plane) (T : Rows) (E : Finset ℚ) (I : Finset ℕ) (t : ℕ) (c : ℝ) :=
  ∀ s : Bool, ∀ e ∈ E, ∀ b ∈ E, ∀ x : Vec t, (∀ j, x j ∈ E) →
    (∀ l ∈ I, Rule Δ s e b x (T l).P (T l).p) →
    ∃ l ∈ I, c ≤ (T l).P.measure.prob (Rule Δ s e b x (T l).P)

def Record (T : Rows) (I : Finset ℕ) (C : ℝ) (e : ℚ) (D : Finset ℚ) :=
  ∀ i ∈ D, ∀ l ∈ I, Within (T l).P C e i ∧
    padicValRat (T l).p i = padicValRat (T l).p e

lemma hit {b i : ℚ} (h : Low Δ T I s u b)
    (heq : Δ i - Δ b ∈ ker T I s u) (l : ℕ) (hl : l ∈ I) :
    Precise (T l).p (padicValRat (T l).p (witness Δ s b) + (T l).P.digits (T l).p)
      (witness Δ s i - witness Δ s b) := by
  have hz : Precise (T l).p (u l) (coord s (Δ i - Δ b)) := heq l hl
  rw [show coord s (Δ i - Δ b) = witness Δ s i - witness Δ s b by cases s <;> rfl] at hz
  exact hz.imp_right (fun hv => (h l hl).trans hv)

lemma has_fiber (hmul : ∀ i ∈ E, mulOverlap Z n θ i) (hfit : ∀ i ∈ E, Fit Δ i)
    (hf : F.Nonempty) (hsub : F ⊆ E) (he : e ∈ E) (hr : Record T I C e F)
    (hlo : ∀ i ∈ F, Low Δ T I s u i)
    (hsame : ∀ i ∈ F, ∀ b ∈ F, Δ i - Δ b ∈ ker T I s u)
    (hI : (I.card:ℝ) ≤ (n:ℝ)^(a/4)) (ht : Transfer Δ T E I t c) :
    Nonempty (Fiber Z F (witness Δ (!s)) n t a θ C c) := by
  obtain ⟨b,hb⟩ := hf
  have he' := (hmul e he).1
  have hb' := witness_ne s (hmul b (hsub hb)).1 (hfit b (hsub hb))
  refine ⟨⟨label s e,ratio s e * witness Δ s b,(ratio s e)⁻¹,
    inv_pos.mpr (ratio_positive s he'),?_,fun i hi => label_overlap s he' (hmul i (hsub hi)),
    I.image (fun l => (T l).P),(Nat.cast_le.mpr card_image_le).trans hI,?_⟩⟩
  · intro i _ j _ h
    exact (div_left_inj' he'.ne').mp (ratio_injective s h)
  · intro x hx
    have hxe (j : Fin t) := hsub (hx j)
    obtain ⟨l,hl,hs⟩ := ht s e he b (hsub hb) x hxe
      (fun l hl j => ⟨(hr _ (hx j) l hl).2,
        hit (hlo b hb) (hsame _ (hx j) b hb) l hl⟩)
    refine ⟨(T l).P,mem_image_of_mem _ hl,bounded s he'
      (fun j => ⟨(hmul _ (hxe j)).1,(hr _ (hx j) l hl).1⟩),hs.trans ?_⟩
    apply Weights.mono
    intro p hp h j
    exact rule_close ((T l).P.prime _ hp) he' hb' (hmul _ (hxe j)).1 (hfit _ (hxe j))
      (h j).1 (h j).2

end
end Erdos52.Sample
end SourceReadings

/- Erdos52/OnlineChoice.lean -/
section SourceOnlineChoice
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section


/-! A deterministic online choice of the sampled prime. Each test
accrues a multiplicative penalty for a hit of low predicted mass.
The sum of all penalties grows by at most a factor of two per row. -/

abbrev TestRule := Moduli → ℕ → Prop
abbrev Policy := List Row → (P : Moduli) → {p : ℕ // p ∈ P.places}

def history (T : Rows) : ℕ → List Row
  | 0 => []
  | i+1 => T i :: history T i

def Follows (g : Policy) (T : Rows) (m : ℕ) :=
  ∀ i < m, (T i).p = (g (history T i) (T i).P).val

namespace Online
variable {R : Finset TestRule} {L : ℝ} {P : Moduli} {m : ℕ} {T : Rows}

def rare (L : ℝ) (u : TestRule) (P : Moduli) (p : ℕ) :=
  u P p ∧ P.measure.prob (u P) < L⁻¹

def hits (L : ℝ) (u : TestRule) : List Row → ℕ
  | [] => 0
  | r :: h => hits L u h + if rare L u r.P r.p then 1 else 0

def cost (R : Finset TestRule) (L : ℝ) (h : List Row) :=
  ∑ u ∈ R, L^(hits L u h)

def mass (R : Finset TestRule) (L : ℝ) (h : List Row) (P : Moduli) (p : ℕ) :=
  ∑ u ∈ R, if rare L u P p then L^(hits L u h) else 0

lemma rare_prob (hL : 0 < L) (u : TestRule) (P : Moduli) :
    P.measure.prob (rare L u P) ≤ L⁻¹ := by
  by_cases ht : P.measure.prob (u P) < L⁻¹
  · exact (P.measure.mono fun _ _ h => h.1).trans ht.le
  · have he : rare L u P = fun _ => False := by funext; simp [rare,ht]
    rw [he]
    simp [Weights.prob,hL.le]

lemma choose_one (R : Finset TestRule) (hL : 0 < L) (h : List Row) (P : Moduli) :
    ∃ p ∈ P.places, mass R L h P p ≤ L⁻¹ * cost R L h := by
  have he : (∑ p ∈ P.places, P.measure.w p * mass R L h P p) ≤
      ∑ p ∈ P.places, P.measure.w p * (L⁻¹ * cost R L h) := by
    conv_rhs => rw [← sum_mul,show (∑ p ∈ P.places, P.measure.w p) = 1 from P.measure.total,one_mul]
    unfold mass cost
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro u _
    apply le_trans _ (mul_le_mul_of_nonneg_right (rare_prob hL u P)
      (pow_nonneg hL.le (hits L u h)))
    unfold Weights.prob
    rw [sum_mul]
    apply sum_le_sum
    intro p _
    split <;> simp
  obtain ⟨p,hp,hle⟩ := exists_le_of_sum_le P.some_place he
  exact ⟨p,hp,le_of_mul_le_mul_left hle (div_pos (P.wt_pos p hp) P.total_pos)⟩

def choose (R : Finset TestRule) (hL : 0 < L) : Policy :=
  fun h P => ⟨(choose_one R hL h P).choose,(choose_one R hL h P).choose_spec.1⟩

lemma cost_step (hL : 0 < L) (h : List Row) (r : Row)
    (hsel : r.p = (choose R hL h r.P).val) :
    cost R L (r :: h) ≤ 2 * cost R L h := by
  have hmass : mass R L h r.P r.p ≤ L⁻¹ * cost R L h := by
    rw [hsel]
    exact (choose_one R hL h r.P).choose_spec.2
  calc
    _ ≤ cost R L h + L * mass R L h r.P r.p := by
      unfold cost mass
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro u _
      rw [hits]
      split
      · rw [pow_succ']
        exact le_add_of_nonneg_left (by positivity)
      · simp
    _ ≤ cost R L h + L*(L⁻¹ * cost R L h) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hL.le)
    _ = _ := by rw [mul_inv_cancel_left₀ hL.ne',two_mul]

lemma cost_bound (hL : 0 < L) (hf : Follows (choose R hL) T m) :
    cost R L (history T m) ≤ 2^m * (R.card:ℝ) := by
  induction m with
  | zero => simp [cost,history,hits]
  | succ i ih =>
    rw [history,pow_succ',mul_assoc]
    exact (cost_step hL _ _ (hf i (by omega))).trans (mul_le_mul_of_nonneg_left
      (ih (fun j hj => hf j (by omega))) (by norm_num))

end Online

end
end Erdos52.Sample
end SourceOnlineChoice

/- Erdos52/OnlineTransfer.lean -/
section SourceOnlineTransfer
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section


/-! Every sequence of moduli may be chosen adaptively. The policy has
the transfer property along all resulting paths, for all large row sets. -/

namespace Online
variable {R : Finset TestRule} {L : ℝ} {m t n q : ℕ} {T : Rows}
    {E : Finset ℚ} {Δ : ℚ → Plane} {I : Finset ℕ}

lemma count_hits (T : Rows) (u : TestRule) (L : ℝ) (m : ℕ) :
    hits L u (history T m) =
      ((range m).filter fun i => rare L u (T i).P (T i).p).card := by
  rw [card_filter]
  induction m with
  | zero => simp [history,hits]
  | succ m ih => rw [sum_range_succ,history,hits,ih]

lemma force (hL : 1 ≤ L) (hL' : 0 < L)
    (hf : Follows (choose R hL') T m) (hbig : 2^m * (R.card:ℝ) < L^q)
    (hI : I ⊆ range m) (hi : q ≤ I.card) {u : TestRule} (hu : u ∈ R)
    (h : ∀ l ∈ I, u (T l).P (T l).p) :
    ∃ l ∈ I, L⁻¹ ≤ (T l).P.measure.prob (u (T l).P) := by
  by_contra! hz
  have he : q ≤ hits L u (history T m) := by
    rw [count_hits]
    exact hi.trans (card_le_card fun i hmem => mem_filter.mpr
      ⟨hI hmem,h i hmem,hz i hmem⟩)
  have ht : L^hits L u (history T m) ≤ cost R L (history T m) :=
    single_le_sum (f := fun v => L^hits L v (history T m))
      (fun _ _ => by positivity) hu
  exact hbig.not_ge ((pow_le_pow_right₀ hL he).trans (ht.trans (cost_bound hL' hf)))

def tests (E : Finset ℚ) (Δ : ℚ → Plane) (t : ℕ) : Finset TestRule :=
  (univ : Finset (Bool × E × E × (Fin t → E))).image fun a =>
    Rule Δ a.1 a.2.1.val a.2.2.1.val (fun j => (a.2.2.2 j).val)

lemma member {s : Bool} {e b : ℚ} {x : Vec t} (he : e ∈ E) (hb : b ∈ E)
    (hx : ∀ j, x j ∈ E) :
    Rule Δ s e b x ∈ tests E Δ t := by
  exact mem_image.mpr ⟨(s,⟨e,he⟩,⟨b,hb⟩,fun j => ⟨x j,hx j⟩),mem_univ _,rfl⟩

lemma size (hn : 2 ≤ n) (he : E.card ≤ n) :
    (tests E Δ t).card ≤ n^(t+3) := by
  unfold tests
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_coe]
  calc
    _ ≤ n*(n*(n*n^t)) := by gcongr
    _ = _ := by ring

theorem simultaneous (hn : 2 ≤ n) (he : E.card ≤ n) (hL : 1 ≤ L)
    (hL' : 0 < L) (hf : Follows (choose (tests E Δ t) hL') T m)
    (hbig : 2^m * (n:ℝ)^(t+3) < L^q) (hI : I ⊆ range m) (hi : q ≤ I.card) :
    Transfer Δ T E I t L⁻¹ := by
  have hs : ((tests E Δ t).card:ℝ) ≤ (n:ℝ)^(t+3) := by exact_mod_cast size hn he
  intro s e he b hb x hx
  exact force hL hL' hf ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt hbig)
    hI hi (member he hb hx)

end Online

end
end Erdos52.Sample
end SourceOnlineTransfer

/- Erdos52/Profiles.lean -/
section SourceProfiles
/-! Bound the number of valuation records of any list of primes on both
witness coordinates. The base of the exponential is fixed before the
primes are known. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
open Refine
noncomputable section

variable {n J : ℕ} {a η α : ℝ} {T U E : Finset ℚ} {Δ : ℚ → Plane}

def traceAt (Δ : ℚ → Plane) (P : List ℕ) (i : ℚ) :=
  (pattern P (Δ i).1,pattern P (Δ i).2)

def Profiles (E : Finset ℚ) (Δ : ℚ → Plane) (n : ℕ) (a D : ℝ) : Prop :=
  ∀ P : List ℕ, (∀ p ∈ P, Nat.Prime p) →
    ((E.image (traceAt Δ P)).card:ℝ) ≤ D^P.length * (n:ℝ)^a

lemma one_estimate (hα : 0 < α) (hn : 1 ≤ (n:ℝ)) {P : List ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (ht : T.Nonempty) (hts : T.card ≤ n^J)
    (h : ∀ x ∈ E, x ≠ 0 ∧ addOverlap T n η x) :
    ((E.image (pattern P)).card:ℝ) ≤ (base α)^P.length * (n:ℝ)^(2*(J*α+η)) := by
  have hn0 : (0:ℝ) < n := by linarith
  have hb : 0 ≤ base α := by unfold base; have := factor_pos hα; positivity
  have hz : (T.card:ℝ)^α ≤ (n:ℝ)^((J:ℝ)*α) := by
    rw [Real.rpow_natCast_mul hn0.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hts) hα.le
  apply (pattern_count hα hn0 hp ht h).trans
  rw [mul_add,two_mul,two_mul,Real.rpow_add hn0,Real.rpow_add hn0,Real.rpow_add hn0 η]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [pow_two]
  gcongr

theorem profiles (hα : 0 < α) (hn : 1 ≤ (n:ℝ)) (hgap : 4*(J*α+η) ≤ a)
    (ht : T.Nonempty) (hu : U.Nonempty) (hts : T.card ≤ n^J) (hus : U.card ≤ n^J)
    (h : ∀ i ∈ E, (Δ i).1 ≠ 0 ∧ (Δ i).2 ≠ 0 ∧
      addOverlap T n η (Δ i).1 ∧ addOverlap U n η (Δ i).2) :
    Profiles E Δ n a (base α ^ 2) := by
  intro P hp
  let A := E.image fun i => (Δ i).1
  let B := E.image fun i => (Δ i).2
  have h1 := one_estimate (E := A) (η := η) hα hn hp ht hts (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨(h i hi).1,(h i hi).2.2.1⟩)
  have h2 := one_estimate (E := B) (η := η) hα hn hp hu hus (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨(h i hi).2.1,(h i hi).2.2.2⟩)
  have hsub : E.image (traceAt Δ P) ⊆ A.image (pattern P) ×ˢ B.image (pattern P) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_image_of_mem (fun i => (Δ i).1) hi),
      mem_image_of_mem _ (mem_image_of_mem (fun i => (Δ i).2) hi)⟩
  have hh : ((E.image (traceAt Δ P)).card:ℝ) ≤
      ((A.image (pattern P)).card:ℝ) * (B.image (pattern P)).card := by
    rw [← Nat.cast_mul,← card_product]
    exact Nat.cast_le.mpr (card_le_card hsub)
  have hn0 : (0:ℝ) < n := by linarith
  have hb : 0 ≤ base α := by unfold base; have := factor_pos hα; positivity
  apply (hh.trans (mul_le_mul h1 h2 (by positivity) (by positivity))).trans
  rw [mul_mul_mul_comm,← pow_two,← pow_mul, mul_comm P.length, pow_mul,
    ← Real.rpow_add hn0]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)

end
end Erdos52.Digits
end SourceProfiles

/- Erdos52/ProfileCost.lean -/
section SourceProfileCost
/-! A weighted sum over sublists of the selected prime list. Reading a
specified valuation pair splits this cost exactly over the corresponding
fibers. Repeated primes are allowed. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
open Refine
noncomputable section

def reading (Δ : ℚ → Plane) (p : ℕ) (i : ℚ) :=
  (padicValRat p (Δ i).1,padicValRat p (Δ i).2)

def part (F : Finset ℚ) (f : ℚ → ℤ × ℤ) (v : ℤ × ℤ) :=
  F.filter fun i => f i = v

def cost (Δ : ℚ → Plane) (s : ℝ) (E : Finset ℚ) :
    List ℕ → List ℕ → ℝ
  | Q, [] => (E.image (traceAt Δ Q)).card
  | Q, p::P => cost Δ s E Q P + s * cost Δ s E (Q ++ [p]) P

variable {s D a : ℝ} {Δ : ℚ → Plane} {E F : Finset ℚ} {n : ℕ}

lemma cost_nonneg (hs : 0 ≤ s) (Δ : ℚ → Plane) (E : Finset ℚ) (Q P : List ℕ) :
    0 ≤ cost Δ s E Q P := by
  induction P generalizing Q with
  | nil => rw [cost]; positivity
  | cons p P ih => rw [cost]; exact add_nonneg (ih Q) (mul_nonneg hs (ih _))

lemma cost_mono (hs : 0 ≤ s) (h : F ⊆ E) (Δ : ℚ → Plane) (Q P : List ℕ) :
    cost Δ s F Q P ≤ cost Δ s E Q P := by
  induction P generalizing Q with
  | nil =>
    rw [cost,cost]
    exact Nat.cast_le.mpr (card_le_card (image_mono _ h))
  | cons p P ih =>
    rw [cost,cost]
    exact add_le_add (ih Q) (mul_le_mul_of_nonneg_left (ih _) hs)

lemma cost_bound (hs : 0 ≤ s) (h : Profiles E Δ n a D)
    (Q P : List ℕ) (hq : ∀ p ∈ Q, Nat.Prime p) (hp : ∀ p ∈ P, Nat.Prime p) :
    cost Δ s E Q P ≤ D^Q.length * (n:ℝ)^a * (1+s*D)^P.length := by
  induction P generalizing Q with
  | nil => simpa [cost] using h Q hq
  | cons p P ih =>
    have ht : ∀ p ∈ P, Nat.Prime p := fun _ hh => hp _ (List.mem_cons_of_mem _ hh)
    have hq' : ∀ v ∈ Q ++ [p], Nat.Prime v := by
      intro v hv
      rcases List.mem_append.mp hv with h|h
      · exact hq v h
      · rw [List.mem_singleton.mp h]
        exact hp _ List.mem_cons_self
    rw [cost]
    apply (add_le_add (ih Q hq ht) (mul_le_mul_of_nonneg_left (ih _ hq' ht) hs)).trans
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add,pow_succ]
    exact le_of_eq (by ring)

def tag (v : ℤ × ℤ) (u : List ℤ × List ℤ) := (v.1::u.1,v.2::u.2)

def front (u : List ℤ × List ℤ) := (u.1.headD 0,u.2.headD 0)

lemma trace_cons (Δ : ℚ → Plane) (p : ℕ) (Q : List ℕ) (i : ℚ) :
    traceAt Δ (p::Q) i = tag (reading Δ p i) (traceAt Δ Q i) := rfl

lemma part_trace (Δ : ℚ → Plane) (p : ℕ) (E : Finset ℚ) (Q : List ℕ) (v : ℤ × ℤ) :
    ((part E (reading Δ p) v).image (traceAt Δ Q)).card =
    ((E.image (traceAt Δ (p::Q))).filter fun u => front u = v).card := by
  have hi : Function.Injective (tag v) := by
    rintro ⟨x,y⟩ ⟨u,w⟩ h
    simpa [tag] using h
  rw [← card_image_of_injective _ hi,image_image]
  congr 1
  ext u
  constructor
  · intro hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,by rw [trace_cons,he]; rfl⟩,rfl⟩
  · intro hu
    obtain ⟨hu,hv⟩ := mem_filter.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    change reading Δ p i = v at hv
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hv⟩,by rw [trace_cons,hv]; rfl⟩

lemma cost_split (Δ : ℚ → Plane) (s : ℝ) (E : Finset ℚ) (p : ℕ) (Q P : List ℕ) :
    (∑ v ∈ E.image (reading Δ p), cost Δ s (part E (reading Δ p) v) Q P) =
      cost Δ s E (p::Q) P := by
  induction P generalizing Q with
  | nil =>
    simp only [cost,part_trace]
    rw [← Nat.cast_sum]
    congr 1
    symm
    apply card_eq_sum_card_fiberwise
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_image_of_mem (reading Δ p) hi
  | cons q P ih =>
    simp only [cost,sum_add_distrib,← mul_sum,ih]
    rfl

end
end Erdos52.Digits
end SourceProfileCost

/- Erdos52/Palette.lean -/
section SourcePalette
/-! A deterministic small-alphabet selection lemma. Either the heavy
values capture most of the mass, or one light fiber is favorable when
measured against the square of its remaining projection cost. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Digits
open Refine
noncomputable section

variable {s D a : ℝ} {Δ : ℚ → Plane} {E : Finset ℚ} {n K : ℕ}

lemma take_light {N x c d : ℝ} (hs : 0 < s) (hN : 0 < N) (_hd : 0 ≤ d)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hl : x ≤ s^4*N) (hf : N*s^2*c ≤ x*d) :
    N*c^2 ≤ x*d^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < s^4*N by positivity)
  calc
    _ = (N*s^2*c)^2 := by ring
    _ ≤ (x*d)^2 := pow_le_pow_left₀ (by positivity) hf 2
    _ = x*(x*d^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)

lemma choose_group (hs : 0 < s) (hs' : s < 1) (hk : 1 ≤ (K:ℝ)*s^4)
    (he : E.Nonempty) (f : ℚ → ℤ × ℤ) (C : Finset ℚ → ℝ)
    (hn : ∀ F, 0 ≤ C F) (hm : ∀ F ⊆ E, C F ≤ C E) :
    ∃ F ⊆ E, F.Nonempty ∧ (F.image f).card ≤ K ∧
      (1-s)*E.card*(C F)^2 ≤ F.card * (C E + s * ∑ v ∈ E.image f, C (part E f v))^2 := by
  let V := E.image f
  let N : ℝ := E.card
  let w := fun v => ((part E f v).card:ℝ)
  let d := C E + s * ∑ v ∈ V, C (part E f v)
  have hN : 0 < N := Nat.cast_pos.mpr (card_pos.mpr he)
  have hc : C E ≤ d := le_add_of_nonneg_right (mul_nonneg hs.le (sum_nonneg (fun _ _ => hn _)))
  have hd : 0 ≤ d := (hn _).trans hc
  have hsum : ∑ v ∈ V, w v = N := by
    unfold w N part
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise (f := f) (s := E) (t := V)
      (fun _ h => mem_image_of_mem _ h)).symm
  let H := V.filter fun v => s^4*N ≤ w v
  have hw (v : ℤ × ℤ) : 0 ≤ w v := Nat.cast_nonneg _
  have hh : (H.card:ℝ)*(s^4*N) ≤ ∑ v ∈ H, w v := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ h => (mem_filter.mp h).2
  have hle : (∑ v ∈ H, w v) ≤ N := by
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hw _)).trans_eq hsum
  have hsize : H.card ≤ K := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ (by positivity : 0 < s^4*N)
    exact (hh.trans hle).trans (by rw [← mul_assoc]; exact le_mul_of_one_le_left hN.le hk)
  by_cases hg : (1-s)*N ≤ ∑ v ∈ H, w v
  · let F := E.filter fun i => f i ∈ H
    have hF : (1-s)*N ≤ F.card := by
      apply hg.trans
      unfold w part
      rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    have hne : F.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos (sub_pos.mpr hs') hN).trans_le hF))
    have hsub : F.image f ⊆ H := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hi).2
    refine ⟨F,filter_subset _ _,hne,(card_le_card hsub).trans hsize,?_⟩
    exact mul_le_mul hF (pow_le_pow_left₀ (hn _) ((hm F (filter_subset _ _)).trans hc) 2)
      (sq_nonneg _) (Nat.cast_nonneg _)
  · let L := V \ H
    have hl : s*N < ∑ v ∈ L, w v := by
      have ht : (∑ v ∈ L, w v) + ∑ v ∈ H, w v = N :=
        (sum_sdiff (show H ⊆ V from filter_subset _ _)).trans hsum
      linarith
    have hne : L.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty.mp hem,sum_empty] at hl
      exact (mul_pos hs hN).not_gt hl
    have hv : ∃ v ∈ L, N*s^2*C (part E f v) ≤ w v*d := by
      by_contra! h
      have hl' := sum_lt_sum_of_nonempty hne h
      rw [← sum_mul,← mul_sum] at hl'
      have hsub : (∑ v ∈ L, C (part E f v)) ≤ ∑ v ∈ V, C (part E f v) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => hn _)
      have hbound : s*(∑ v ∈ L, C (part E f v)) ≤ d :=
        (mul_le_mul_of_nonneg_left hsub hs.le).trans (le_add_of_nonneg_left (hn _))
      linarith [mul_le_mul_of_nonneg_left hbound (mul_pos hs hN).le,
        mul_le_mul_of_nonneg_right hl.le hd]
    obtain ⟨v,hv,ht⟩ := hv
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hv
    have hsmall : w v ≤ s^4*N := le_of_not_ge (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
    obtain ⟨i,hi,heq⟩ := mem_image.mp hi
    have hsub : (part E f v).image f ⊆ {v} := by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact mem_singleton.mpr (mem_filter.mp hx).2
    have hk1 : 1 ≤ K := by
      by_contra! h
      rw [show K = 0 by omega] at hk
      norm_num at hk
    refine ⟨part E f v,filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,heq⟩⟩,
      (card_le_card hsub).trans (by simpa using hk1),?_⟩
    apply le_trans _ (take_light hs hN hd (hn _) (hw _) hsmall ht)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hN.le (by linarith)) (sq_nonneg _)

theorem select_palette (hs : 0 < s) (hs' : s < 1) (hk : 1 ≤ (K:ℝ)*s^4)
    (Δ : ℚ → Plane) (P : List ℕ) (he : E.Nonempty) :
    ∃ F ⊆ E, F.Nonempty ∧ (∀ p ∈ P, (F.image (reading Δ p)).card ≤ K) ∧
      (1-s)^P.length*E.card ≤ F.card*(cost Δ s E [] P)^2 := by
  induction P generalizing E with
  | nil =>
    refine ⟨E,Subset.rfl,he,by simp,?_⟩
    have hc : (1:ℝ) ≤ cost Δ s E [] [] := by
      rw [cost]
      exact_mod_cast (show 1 ≤ (E.image (traceAt Δ [])).card from card_pos.mpr (he.image _))
    simpa only [List.length_nil,pow_zero,one_mul] using
      le_mul_of_one_le_right (Nat.cast_nonneg E.card : (0:ℝ) ≤ _)
        (one_le_pow₀ (n := 2) hc)
  | cons p P ih =>
    obtain ⟨F,hf,hne,hk',hg⟩ := choose_group hs hs' hk he (reading Δ p)
      (fun A => cost Δ s A [] P) (fun _ => cost_nonneg hs.le _ _ _ _)
      (fun _ h => cost_mono hs.le h _ _ _)
    rw [cost_split] at hg
    obtain ⟨A,ha,hne',hv,hl⟩ := ih hne
    refine ⟨A,ha.trans hf,hne',?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with heq|h'
      · subst q
        exact (card_le_card (image_mono _ ha)).trans hk'
      · exact hv q h'
    · have hF : (0:ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr hne)
      have hs0 : 0 < 1-s := sub_pos.mpr hs'
      apply le_of_mul_le_mul_right _ hF
      rw [List.length_cons,pow_succ,cost]
      have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ (1-s)*E.card by positivity)
      have h2 := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg A.card : (0:ℝ) ≤ _)
      simp only [List.nil_append] at *
      linarith

end
end Erdos52.Digits
end SourcePalette

/- Erdos52/SeparatedPairs.lean -/
section SourceSeparatedPairs
/-! A sufficient local separation condition. These counts do not involve
the auxiliary translation sets or their cardinalities. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Refine
noncomputable section

variable {Δ : ℚ → Plane} {R : Finset (Test Plane ℚ)} {W E : Finset ℚ}
    {Q M A : ℝ} {k : ℕ}

def high (Δ : ℚ → Plane) (F : Finset ℚ) (r : Test Plane ℚ) :=
  F.filter fun i => Δ i ∈ r.ker

def separated (Δ : ℚ → Plane) (F : Finset ℚ) (r : Test Plane ℚ) : ℝ :=
  ((F ∩ r.low).card:ℝ) * (high Δ F r).card

def ManyPairs (Δ : ℚ → Plane) (R : Finset (Test Plane ℚ)) (F : Finset ℚ) : Prop :=
  (F.card:ℝ)^2 ≤ 8 * ∑ r ∈ R, separated Δ F r

lemma useful_test (hM : 0 < M) (hc : 8*(R.card:ℝ) ≤ M) (hw : (0:ℝ) < W.card)
    (h : ManyPairs Δ R W) :
    ∃ r ∈ R, (W.card:ℝ) ≤ M*(W ∩ r.low).card ∧ (W.card:ℝ) ≤ M*(high Δ W r).card := by
  unfold ManyPairs at h
  have hr : R.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
    nlinarith
  obtain ⟨r,hr,hmax⟩ := R.exists_max_image (separated Δ W) hr
  have hmax' := sum_le_sum (s := R) hmax
  rw [sum_const,nsmul_eq_mul] at hmax'
  have hh : (W.card:ℝ)^2 ≤ M*separated Δ W r := by
    calc
      _ ≤ 8*((R.card:ℝ)*separated Δ W r) := h.trans (by gcongr)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (by unfold separated; positivity)
  have h1 : ((W ∩ r.low).card:ℝ) ≤ W.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have h2 : ((high Δ W r).card:ℝ) ≤ W.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  unfold separated at hh
  refine ⟨r,hr,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hw
    rw [← pow_two,mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hM.le)
  · apply le_of_mul_le_mul_right _ hw
    rw [← pow_two,mul_assoc,mul_comm ((high Δ W r).card:ℝ)]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) hM.le)

def SeparatedBlocks (Δ : ℚ → Plane) (E : Finset ℚ) (R : Finset (Test Plane ℚ))
    (Q M : ℝ) (k : ℕ) : Prop :=
  ∀ F ⊆ E, Q^49 ≤ (F.card:ℝ) → ∃ (W : Finset ℚ) (A : ℝ), W ⊆ F ∧
    M*Q^46 ≤ A ∧ M^k*A ≤ (W.card:ℝ) ∧
    ∀ D ⊆ W, A ≤ (D.card:ℝ) → ManyPairs Δ R D

theorem cuts_of_pairs (hQ : 0 < Q) (hM : 1 ≤ M) (hc : 8*(R.card:ℝ) ≤ M)
    (h : SeparatedBlocks Δ E R Q M k) : Blocks Δ E R Q k := by
  intro F hf hl
  obtain ⟨W,A,hs,hA,hW,hD⟩ := h F hf hl
  have hM' : 0 < M := by linarith
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA
  refine ⟨W,A,M,hs,ha.le,hM,hW,?_⟩
  intro D hd he
  obtain ⟨r,hr,h1,h2⟩ := useful_test hM' hc (ha.trans_le he) (hD D hd he)
  exact ⟨r,hr,le_of_mul_le_mul_left (hA.trans (he.trans h1)) hM',h2⟩

/-- A finite obstruction for candidate quotient labels. The signed
count on each record and the pair separation are independent inputs. -/
theorem no_table {T U : Finset ℚ} {n J m : ℕ} {η θ a : ℝ}
    (ht : T.Nonempty) (hu : U.Nonempty) (hts : T.card ≤ n^J) (hus : U.card ≤ n^J)
    (hn : 1 < (n:ℝ)) (hk : 2*J < a*(k:ℝ)) (hQ : 4 ≤ (n:ℝ)^a)
    (hq : 2 ≤ (n:ℝ)^(a-2*η)) (he : ((n:ℝ)^a)^50 ≤ (E.card:ℝ))
    (h : ∀ i ∈ E, addOverlap T n η (Δ i).1 ∧ addOverlap U n η (Δ i).2)
    (hm : 1 ≤ M) (hc : 8*(R.card:ℝ) ≤ M) (hs : M^k ≤ (n:ℝ)^a)
    (hgap : (J:ℝ)+(2*2^(m+1)*θ+a/2)+2^(m+1)*η ≤ 2^m*a)
    (hlo : ∀ r ∈ R, r.low ⊆ E) (hsum : ∀ r ∈ R, SparseRead Δ r n m a θ) :
    ¬ SeparatedBlocks Δ E R ((n:ℝ)^a) M k := by
  have hthin := thin_of_sparse hn.le ht hu hts hus hgap
    (fun r hr i hi => h i (hlo r hr hi)) hsum
  have hcount : (R.card:ℝ) ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) R.card]
  exact fun hb => obstruction ht hu hts hus hn hk hQ hq he h hm hcount hs hthin
    (cuts_of_pairs (by linarith) hm hc hb)

end
end Erdos52.Refine
end SourceSeparatedPairs

/- Erdos52/Intersection.lean -/
section SourceIntersection
/-! An alternative reduction of Estimate I to a statement that only
mentions popular dilations, bounded valuation profiles, and residue tests.
It has no additive auxiliary sets in its hypotheses. The extraction of
the tests is a remaining arithmetic input. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Refine Digits

def ResidueExtraction : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/100 →
    ∀ θ : ℝ, 0 < θ → θ ≤ a/1000 → ∀ J : ℕ, 1 ≤ J →
    ∀ D : ℝ, 0 < D → ∀ k m : ℕ, 1 ≤ k →
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z E : Finset ℚ,
      Z.Nonempty → Positive Z → Z.card ≤ n^J → (n:ℝ)^(100*a) < E.card →
      (∀ i ∈ E, mulOverlap Z n θ i) →
      ∀ Δ : ℚ → Plane, (∀ i ∈ E, (Δ i).2 ≠ 0 ∧ (Δ i).1 = i*(Δ i).2) →
        Profiles E Δ n a D →
      ∃ (F : Finset ℚ) (R : Finset (Test Plane ℚ)) (M : ℝ),
        F ⊆ E ∧ ((n:ℝ)^a)^50 ≤ (F.card:ℝ) ∧ 1 ≤ M ∧ 8*R.card ≤ M ∧
        M^k ≤ (n:ℝ)^a ∧ (∀ r ∈ R, r.low ⊆ F) ∧
        (∀ r ∈ R, SparseRead Δ r n m a θ) ∧ SeparatedBlocks Δ F R ((n:ℝ)^a) M k

lemma Refine.lengths {a θ η : ℝ} (ha : 0 < a) (ht : θ ≤ a/1000) (he : η ≤ a/100)
    (J : ℕ) : ∃ k m : ℕ, 1 ≤ k ∧ 2*(J:ℝ) < a*(k:ℝ) ∧
      (J:ℝ)+(2*2^(m+1)*θ+a/2)+2^(m+1)*η ≤ 2^m*a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(J:ℝ)/a)
  have h := (div_lt_iff₀ ha).mp hk
  have hk' : 1 ≤ k := Nat.cast_pos.mp ((by positivity : 0 ≤ 2*(J:ℝ)/a).trans_lt hk)
  have hc : 0 < a - 4*θ - 2*η := by linarith
  obtain ⟨m,hm⟩ := exists_nat_ge (((J:ℝ)+a/2)/(a-4*θ-2*η))
  have hm' : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hh := (div_le_iff₀ hc).mp (hm.trans hm')
  refine ⟨k,m,hk',by linarith,?_⟩
  rw [pow_succ]
  linarith

set_option maxHeartbeats 800000 in
theorem intersection_of_extraction (hex : ResidueExtraction) : IntersectionEstimate := by
  intro δ hd hd1 η θ _ hη ht hθ J hJ
  let a := δ/100
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1/100 := by unfold a; linarith
  have ht' : θ ≤ a/1000 := by unfold a; linarith
  have he' : η ≤ a/100 := by unfold a; linarith
  let α := a/(8*J)
  have hJ0 : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have hα : 0 < α := by unfold α; positivity
  have hgap : 4*(J*α+η) ≤ a := by
    have h : α*(8*(J:ℝ)) = a := div_mul_cancel₀ _ (by positivity)
    linarith
  have hd' : 0 < base α ^ 2 := by unfold base; have := factor_pos hα; positivity
  obtain ⟨k,m,hk,hk',hs⟩ := Refine.lengths ha ht' he' J
  obtain ⟨N,hN⟩ := hex a ha ha1 θ ht ht' J hJ _ hd' k m hk
  obtain ⟨P,hP⟩ := Parameters.eventually_large (by norm_num : (0:ℝ) ≤ 4) ha
  obtain ⟨Q,hQ⟩ := Parameters.eventually_large (by norm_num : (0:ℝ) ≤ 2)
    (show 0 < a-2*η by linarith)
  refine ⟨N+P+Q+2,?_⟩
  intro n hn Z hz hp hz' U V hu hv hu' hv' E hE
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  by_contra! hlarge
  have hlarge' : (n:ℝ)^(100*a) < E.card := by
    rwa [show 100*a = δ by unfold a;ring]
  have hol (i : ℚ) (hi : i ∈ E) := (hE i hi).2
  choose! b hb hb' hb'' using hol
  let Δ := fun i : ℚ => (i*b i,b i)
  have hprof : Profiles E Δ n a (base α ^ 2) :=
    profiles (Δ := Δ) (E := E) hα hn1.le hgap hu hv hu' hv' (fun i hi =>
      ⟨mul_ne_zero (hE i hi).1.1.ne' (hb i hi),hb i hi,hb'' i hi,hb' i hi⟩)
  obtain ⟨F,R,M,hf,hsize,hm,hc,hmk,hlo,hsum,hpair⟩ :=
    hN n (by omega) Z E hz hp hz' hlarge' (fun i hi => (hE i hi).1) Δ
      (fun i hi => ⟨hb i hi,rfl⟩) hprof
  exact no_table (Δ := Δ) (R := R) hu hv hu' hv' hn1 hk' (hP n (by omega)) (hQ n (by omega)) hsize
    (fun i hi => ⟨hb'' i (hf hi),hb' i (hf hi)⟩) hm hc hmk hs hlo hsum hpair

theorem integer_sum_product_of_extraction_and_cover
    (hex : ResidueExtraction) (gp : CommonPrimeSupportGeneralPosition) : IntegerSumProduct :=
  integer_sum_product_of_intersection_and_cover (intersection_of_extraction hex) gp

end Erdos52
end SourceIntersection

/- Erdos52/SmallAlphabet.lean -/
section SourceSmallAlphabet
/-! Uniform alphabet size for any list of at most B log₂ n primes.
This is the only property of the witnesses needed at the entry to the
sampling and congruence portion of the argument. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Refine
namespace Digits
noncomputable section

variable {a B D s : ℝ} {n K : ℕ} {Δ : ℚ → Plane} {E : Finset ℚ}

def Alphabet (E : Finset ℚ) (Δ : ℚ → Plane) (n : ℕ) (a B : ℝ) (K : ℕ) : Prop :=
  ∀ F ⊆ E, F.Nonempty → ∀ P : List ℕ,
    (∀ p ∈ P, Nat.Prime p) → (P.length:ℝ) ≤ B*Real.logb 2 n →
    ∃ A ⊆ F, (F.card:ℝ) ≤ A.card * (n:ℝ)^(3*a) ∧
      ∀ p ∈ P, (A.image (reading Δ p)).card ≤ K

lemma choose_price (ha : 0 < a) (hb : 0 < B) (hd : 0 < D) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (1+s*D)^2 ≤ (1-s)*(2:ℝ)^(a/B) := by
  let r := (2:ℝ)^(a/B)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have hr0 : 0 < r := by linarith
  let s := min (1/2) ((r-1)/(D^2+2*D+r))
  have hs : 0 < s := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hs' : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht := (le_div_iff₀ (by positivity : 0 < D^2+2*D+r)).mp
    (show s ≤ (r-1)/(D^2+2*D+r) from min_le_right _ _)
  refine ⟨s,hs,hs',?_⟩
  change (1+s*D)^2 ≤ (1-s)*r
  linarith [mul_le_mul_of_nonneg_right (show s^2 ≤ s by nlinarith) (sq_nonneg D)]

lemma price_power {l : ℕ} (ha : 0 < a) (hb : 0 < B) (hn : 1 ≤ (n:ℝ))
    (hl : (l:ℝ) ≤ B*Real.logb 2 n) :
    ((2:ℝ)^(a/B))^l ≤ (n:ℝ)^a := by
  have hn0 : (0:ℝ) < n := by linarith
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mp
  rw [Real.logb_rpow (by norm_num) (by norm_num),Real.logb_rpow_eq_mul_logb_of_pos hn0]
  exact (mul_le_mul_of_nonneg_left hl (div_pos ha hb).le).trans
    (le_of_eq (by rw [← mul_assoc,div_mul_cancel₀ _ hb.ne']))

lemma palette_bound (ha : 0 < a) (hb : 0 < B) (_hd : 0 < D)
    (hs : 0 < s) (hs' : s < 1) (hk : 1 ≤ (K:ℝ)*s^4)
    (hc : (1+s*D)^2 ≤ (1-s)*(2:ℝ)^(a/B)) (hn : 1 ≤ (n:ℝ))
    (hp : Profiles E Δ n a D) : Alphabet E Δ n a B K := by
  intro F hf hne P hprime hl
  have hp' : Profiles F Δ n a D := fun P hh =>
    (Nat.cast_le.mpr (card_le_card (image_mono _ hf))).trans (hp P hh)
  obtain ⟨A,hA,_,hv,hlow⟩ := select_palette hs hs' hk Δ P hne
  refine ⟨A,hA,?_,hv⟩
  have hcost := cost_bound hs.le hp' [] P (by simp) hprime
  rw [List.length_nil,pow_zero,one_mul] at hcost
  have hprice : ((1+s*D)^P.length)^2 ≤ (1-s)^P.length*(n:ℝ)^a := by
    rw [← pow_mul,mul_comm P.length,pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) hc P.length).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (price_power ha hb hn hl)
      (pow_nonneg (sub_pos.mpr hs').le _)
  have hcost' := pow_le_pow_left₀ (cost_nonneg hs.le Δ F [] P) hcost 2
  rw [mul_pow] at hcost'
  have hh := hcost'.trans (mul_le_mul_of_nonneg_left hprice (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (pow_pos (sub_pos.mpr hs') P.length)
  apply (hlow.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))).trans
  have hn0 : (0:ℝ) < n := by linarith
  rw [show 3*a = a+a+a by ring,Real.rpow_add hn0,Real.rpow_add hn0]
  exact le_of_eq (by ring)

theorem alphabet_uniform (ha : 0 < a) (hb : 0 < B) (hd : 0 < D) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ n : ℕ, 1 ≤ (n:ℝ) → ∀ E Δ, Profiles E Δ n a D →
      Alphabet E Δ n a B K := by
  obtain ⟨s,hs,hs',hc⟩ := choose_price ha hb hd
  obtain ⟨k,hk⟩ := exists_nat_ge (1/s^4)
  refine ⟨k+2,by omega,?_⟩
  have hk' : 1 ≤ ((k+2:ℕ):ℝ)*s^4 := by
    rw [← div_le_iff₀ (by positivity)]
    exact hk.trans (Nat.cast_le.mpr (by omega))
  exact fun _ hn _ _ hp => palette_bound ha hb hd hs hs' hk' hc hn hp

end
end Digits
open Digits

/-- A version of the remaining input with the alphabet constant chosen
after the allowed number of prime readings has been fixed. -/
def BoundedAlphabetExtraction : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/100 →
    ∀ θ : ℝ, 0 < θ → θ ≤ a/1000 → ∀ J : ℕ, 1 ≤ J →
    ∀ k m : ℕ, 1 ≤ k → ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ, 2 ≤ K →
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z E : Finset ℚ,
      Z.Nonempty → Positive Z → Z.card ≤ n^J → (n:ℝ)^(100*a) < E.card →
      (∀ i ∈ E, mulOverlap Z n θ i) →
      ∀ Δ : ℚ → Plane, (∀ i ∈ E, (Δ i).2 ≠ 0 ∧ (Δ i).1 = i*(Δ i).2) →
        Alphabet E Δ n a B K →
      ∃ (F : Finset ℚ) (R : Finset (Test Plane ℚ)) (M : ℝ),
        F ⊆ E ∧ ((n:ℝ)^a)^50 ≤ (F.card:ℝ) ∧ 1 ≤ M ∧ 8*R.card ≤ M ∧
        M^k ≤ (n:ℝ)^a ∧ (∀ r ∈ R, r.low ⊆ F) ∧
        (∀ r ∈ R, SparseRead Δ r n m a θ) ∧ SeparatedBlocks Δ F R ((n:ℝ)^a) M k

theorem extraction_of_alphabet (hex : BoundedAlphabetExtraction) : ResidueExtraction := by
  intro a ha ha' θ ht ht' J hJ D hd k m hk
  obtain ⟨B,hB,h⟩ := hex a ha ha' θ ht ht' J hJ k m hk
  obtain ⟨K,hK,hk'⟩ := alphabet_uniform ha hB hd
  obtain ⟨N,hN⟩ := h K hK
  refine ⟨N+1,?_⟩
  intro n hn Z E hz hp hsize he hmul Δ heq hprof
  exact hN n (by omega) Z E hz hp hsize he hmul Δ heq
    (hk' n (by exact_mod_cast (show 1 ≤ n by omega)) E Δ hprof)

theorem integer_sum_product_of_alphabet_and_cover
    (hex : BoundedAlphabetExtraction) (gp : CommonPrimeSupportGeneralPosition) :
    IntegerSumProduct :=
  integer_sum_product_of_extraction_and_cover (extraction_of_alphabet hex) gp

end Erdos52
end SourceSmallAlphabet

/- Erdos52/LowReading.lean -/
section SourceLowReading
/-! Pass from exact sampled exponents on each class to a simultaneous
signed count on every fiber. The center may lie outside the fiber. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence
noncomputable section
variable {n m J t : ℕ} {C c a θ : ℝ} {E D F L Z : Finset ℚ} {Δ : ℚ → Plane}
    {I : Finset ℕ} {T : Rows} {s : Bool} {u : ℕ → ℤ} {e : ℚ}

def Covered (E L : Finset ℚ) (T : Rows) (I : Finset ℕ) (C Q : ℝ) :=
  ∃ W : Finset (Finset ℚ), (W.card:ℝ) ≤ Q^5 ∧ L ⊆ W.biUnion id ∧
    ∀ D ∈ W, D ⊆ E ∧ ∃ e ∈ E, Record T I C e D

lemma Covered.sub {Q : ℝ} (h : Covered E L T I C Q) : L ⊆ E := by
  obtain ⟨W,_,hw,hr⟩ := h
  intro i hi
  obtain ⟨D,hD,hi⟩ := mem_biUnion.mp (hw hi)
  exact (hr D hD).1 hi

lemma sparse_read (hcount : UniformCount n J (2^(m+1)) θ (a/4) C c)
    (hn : 0 < (n:ℝ)) (hz : Z.Nonempty) (hp : Positive Z) (hsize : Z.card ≤ n^J)
    (hmul : ∀ i ∈ E, mulOverlap Z n θ i) (hfit : ∀ i ∈ E, Fit Δ i)
    (hI : (I.card:ℝ) ≤ (n:ℝ)^(a/4)) (ht : Transfer Δ T E I (2^(m+1)) c)
    (hcover : Covered E L T I C ((n:ℝ)^a)) (s : Bool) (u : ℕ → ℤ) :
    SparseRead Δ (read Δ T L I s u) n m a θ := by
  let r := read Δ T L I s u
  obtain ⟨W,hW,hw,hr⟩ := hcover
  refine ⟨W.image (fun D => D ∩ r.low),(Nat.cast_le.mpr card_image_le).trans hW,?_,?_⟩
  · intro i hi
    obtain ⟨D,hD,h⟩ := mem_biUnion.mp (hw (mem_filter.mp hi).1)
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hD,mem_inter.mpr ⟨h,hi⟩⟩
  · intro V hV
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hV
    refine ⟨inter_subset_right,?_⟩
    intro z
    let F := (D ∩ r.low).filter fun i => QuotientAddGroup.mk (Δ i) = z
    obtain ⟨hsub,e,he,hrec⟩ := hr _ hD
    have hd : F ⊆ D := (filter_subset _ _).trans inter_subset_left
    have hl : F ⊆ r.low := (filter_subset _ _).trans inter_subset_right
    have h : Sparse F (witness Δ (!s)) n m a θ := by
      apply sparse_of_fiber hcount hz hp hsize hn
      intro hf
      apply has_fiber hmul hfit hf (hd.trans hsub) he
        (fun i hi => hrec i (hd hi)) (fun i hi => (mem_filter.mp (hl hi)).2) _ hI ht
      intro i hi b hb
      exact QuotientAddGroup.eq_iff_sub_mem.mp
        ((mem_filter.mp hi).2.trans (mem_filter.mp hb).2.symm)
    cases s
    · exact Or.inl h
    · exact Or.inr h

def Sampled (E : Finset ℚ) (Δ : ℚ → Plane) (r : Test Plane ℚ) (n t : ℕ)
    (a C c : ℝ) :=
  ∃ (T : Rows) (I : Finset ℕ) (L : Finset ℚ) (s : Bool) (u : ℕ → ℤ),
    (I.card:ℝ) ≤ (n:ℝ)^(a/4) ∧ Transfer Δ T E I t c ∧
    Covered E L T I C ((n:ℝ)^a) ∧ r = read Δ T L I s u

lemma Sampled.low {r : Test Plane ℚ} (h : Sampled E Δ r n t a C c) : r.low ⊆ E := by
  obtain ⟨T,I,L,s,u,_,_,h,rfl⟩ := h
  exact (filter_subset _ _).trans h.sub

end
end Erdos52.Sample
end SourceLowReading

/- Erdos52/Sampling.lean -/
section SourceSampling
/-! Composing the geometric and sampling inputs. In this formulation
the sampling condition has no conclusion about additive fibers, tuple
counts, or the distribution of signed sums. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Refine Congruence Sample Digits

def SamplingExtraction : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/100 →
    ∀ θ : ℝ, 0 < θ → θ ≤ a/1000 → ∀ J : ℕ, 1 ≤ J →
    ∀ k t : ℕ, 1 ≤ k → ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ, 2 ≤ K →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ Z E : Finset ℚ,
      Z.Nonempty → Positive Z → Z.card ≤ n^J → (n:ℝ)^(100*a) < E.card →
      (∀ i ∈ E, mulOverlap Z n θ i) →
      ∀ Δ : ℚ → Plane, (∀ i ∈ E, Fit Δ i) → Alphabet E Δ n a B K →
      ∃ (F : Finset ℚ) (R : Finset (Test Plane ℚ)) (M : ℝ),
        F ⊆ E ∧ ((n:ℝ)^a)^50 ≤ (F.card:ℝ) ∧ 1 ≤ M ∧ 8*R.card ≤ M ∧
        M^k ≤ (n:ℝ)^a ∧ (∀ r ∈ R, Sampled F Δ r n t a C c) ∧
        SeparatedBlocks Δ F R ((n:ℝ)^a) M k

theorem alphabet_of_sampling (hs : SamplingExtraction) (hc : SimultaneousCongruences) :
    BoundedAlphabetExtraction := by
  intro a ha ha' θ ht ht' J hJ k m hk
  obtain ⟨B,hB,h⟩ := hs a ha ha' θ ht ht' J hJ k (2^(m+1)) hk
  refine ⟨B,hB,?_⟩
  intro K hK
  obtain ⟨C,c,hC,hc',N,hN⟩ := h K hK
  obtain ⟨N',hN'⟩ := hc (2^(m+1)) J θ (a/4) C c ht.le (by positivity) hC hc'
  refine ⟨N+N'+1,?_⟩
  intro n hn Z E hz hp hsize he hmul Δ heq hal
  obtain ⟨F,R,M,hf,hcard,hm,hr,hpow,hread,hsep⟩ :=
    hN n (by omega) Z E hz hp hsize he hmul Δ heq hal
  refine ⟨F,R,M,hf,hcard,hm,hr,hpow,fun r h => (hread r h).low,?_,hsep⟩
  intro r h
  obtain ⟨T,I,L,s,u,hI,htr,hcov,rfl⟩ := hread r h
  exact sparse_read (hN' n (by omega)) (by exact_mod_cast (show 0 < n by omega))
    hz hp hsize (fun i hi => hmul i (hf hi)) (fun i hi => heq i (hf hi)) hI htr hcov s u

theorem integer_sum_product_of_sampling_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : SamplingExtraction) : IntegerSumProduct :=
  integer_sum_product_of_alphabet_and_cover
    (alphabet_of_sampling hs (simultaneous_of_laurent gp hl)) gp

end Erdos52
end SourceSampling

/- Erdos52/BlockTable.lean -/
section SourceBlockTable
/-! A block description of the sampling lemma. An identifier at depth
j encodes the entire response prefix before block j. Only the first
disagreement and the all-agreement cases are needed. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Digits
noncomputable section

structure Table where
  row : Rows
  block : ℕ → Finset ℕ
  key : ℕ → ℚ → ℕ
  q : ℕ

variable {E F W : Finset ℚ} {Δ : ℚ → Plane} {d t j n : ℕ} {C c B a β : ℝ}

namespace Table
variable (H : Table)

def entry (l : ℕ) (i : ℚ) := padicValRat (H.row l).p i

def Agree (j : ℕ) (i b : ℚ) :=
  ∀ l ∈ H.block j, |H.entry l i - H.entry l b| ≤ 4*((H.row l).width-1)

def indices (d : ℕ) := (range d).biUnion H.block

structure Valid (Δ : ℚ → Plane) (E : Finset ℚ) (d t : ℕ) (C c : ℝ) : Prop where
  start : ∀ i ∈ E, ∀ b ∈ E, H.key 0 i = H.key 0 b
  finish : Set.InjOn (H.key d) (↑E : Set ℚ)
  step : ∀ j < d, ∀ i ∈ E, ∀ b ∈ E, H.key j i = H.key j b →
    H.Agree j i b → H.key (j+1) i = H.key (j+1) b
  residual : ∀ j < d, ∀ i ∈ E, ∀ b ∈ E, H.key j i = H.key j b →
    (∀ l ∈ H.block j, H.entry l i = H.entry l b) →
    ∀ l ∈ H.block j, Within (H.row l).P C b i
  tests : ∀ j < d, ∀ I ⊆ H.block j, H.q ≤ I.card → Transfer Δ H.row E I t c

structure Budget (d n : ℕ) (B a β : ℝ) : Prop where
  pos : 0 < H.q
  short : (H.q:ℝ) ≤ β*Real.logb 2 n
  size : ∀ j < d, (d:ℝ)*(H.block j).card ≤ B*Real.logb 2 n
  few : ∀ j < d, ((H.block j).card:ℝ) ≤ (n:ℝ)^(a/4)

variable {H}

lemma Valid.restrict (h : H.Valid Δ E d t C c) (hf : F ⊆ E) :
    H.Valid Δ F d t C c := by
  refine ⟨fun i hi b hb => h.start i (hf hi) b (hf hb),
    fun _ hi _ hb => h.finish (hf hi) (hf hb),
    fun j hj i hi b hb => h.step j hj i (hf hi) b (hf hb),
    fun j hj i hi b hb => h.residual j hj i (hf hi) b (hf hb),?_⟩
  intro j hj I hI hq s e he b hb x hx
  exact h.tests j hj I hI hq s e (hf he) b (hf hb) x (fun v => hf (hx v))

lemma Budget.length (h : H.Budget d n B a β) (hd : 0 < d) :
    ((H.indices d).card:ℝ) ≤ B*Real.logb 2 n := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ) < d)
  calc
    _ ≤ (d:ℝ)*∑ j ∈ range d, ((H.block j).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) (by positivity)
    _ ≤ ∑ _j ∈ range d, B*Real.logb 2 n := by
      rw [mul_sum]
      exact sum_le_sum fun j hj => h.size j (mem_range.mp hj)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

lemma width_pos (r : Row) : 0 < r.width := by
  unfold Row.width
  exact_mod_cast r.P.positive _ r.mem

end Table
end
end Erdos52.Sample
end SourceBlockTable

/- Erdos52/SmallCodes.lean -/
section SourceSmallCodes
/-! Sparse subsets of a common alphabet. The same bound pays for
a reading and for the exception positions of a pair of responses. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
noncomputable section
variable {α : Type} {x n L δ r : ℝ} {q k : ℕ}

def codes (S : Finset α) (q : ℕ) := S.powerset.filter fun A => A.card ≤ q

lemma codes_cost (S : Finset α) (q : ℕ) (hx : 0 < x) (hx' : x ≤ 1) :
    ((codes S q).card:ℝ) ≤ (x+1)^S.card * (x⁻¹)^q := by
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hx q),← nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ A ∈ codes S q, x^A.card := sum_le_sum (fun A hA =>
      pow_le_pow_of_le_one hx.le hx' (mem_filter.mp hA).2)
    _ ≤ ∑ A ∈ S.powerset, x^A.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by simpa using sum_pow_mul_eq_add_pow x 1 S

lemma price (hn : 1 < n) (hr : 0 ≤ r) (hx : 0 ≤ x) (hb : x ≤ (2:ℝ)^r)
    (hk : (k:ℝ) ≤ L*Real.logb 2 n) : x^k ≤ n^(r*L) := by
  calc
    _ ≤ ((2:ℝ)^r)^k := pow_le_pow_left₀ hx hb _
    _ = (2:ℝ)^(r*k) := (Real.rpow_mul_natCast (by norm_num) r k).symm
    _ ≤ (2:ℝ)^(r*(L*Real.logb 2 n)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hk hr)
    _ = _ := by
      rw [show r*(L*Real.logb 2 n) = Real.logb 2 n * (r*L) by ring,
        Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_logb (by norm_num)
          (by norm_num) (by linarith : 0 < n)]

lemma powerset_price (S : Finset α) (hn : 1 < n) (h : (S.card:ℝ) ≤ L*Real.logb 2 n) :
    (S.powerset.card:ℝ) ≤ n^L := by
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  simpa using price hn (le_of_lt (by norm_num : (0:ℝ) < 1)) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num) h

lemma cheap_codes (hL : 0 < L) (hd : 0 < δ) :
    ∃ β : ℝ, 0 < β ∧ ∀ n : ℝ, 1 < n → ∀ S : Finset α,
    (S.card:ℝ) ≤ L*Real.logb 2 n → ∀ q : ℕ, (q:ℝ) ≤ β*Real.logb 2 n →
    ((codes S (4*q)).card:ℝ) ≤ n^δ := by
  let r := δ/(2*L)
  have hr : 0 < r := by unfold r; positivity
  let x := min (1/2) ((2:ℝ)^r-1)
  have hx : 0 < x := lt_min (by norm_num) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr))
  have hx1 : x < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hx2 : x+1 ≤ (2:ℝ)^r := (le_sub_iff_add_le).mp (min_le_right _ _)
  let u := Real.logb 2 x⁻¹
  have hu : 0 < u := Real.logb_pos (by norm_num) (one_lt_inv₀ hx |>.mpr hx1)
  let β := δ/(8*u)
  refine ⟨β,by unfold β; positivity,?_⟩
  intro n hn S hS q hq
  have h₁ := price hn hr.le (by positivity) hx2 hS
  have h₂ := price hn hu.le (by positivity : 0 ≤ x⁻¹)
    (Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (inv_pos.mpr hx)).ge
    (show ((4*q:ℕ):ℝ) ≤ (4*β)*Real.logb 2 n by push_cast; linarith)
  change (x⁻¹)^(4*q) ≤ n^(u*(4*β)) at h₂
  apply (codes_cost S (4*q) hx hx1.le).trans
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add (by linarith : 0 < n)]
  congr 1
  unfold r β
  field_simp
  ring

end
end Erdos52.Sample
end SourceSmallCodes

/- Erdos52/Tokens.lean -/
section SourceTokens
/-! One token stores the index of a row and the observed pair of
witness valuations. A set of tokens remembers its domain as well. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


abbrev Token := ℕ × ℤ × ℤ

def slot (H : Table) (Δ : ℚ → Plane) (i : ℚ) (l : ℕ) : Token :=
  (l,reading Δ (H.row l).p i)

def tokens (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (j : ℕ) : Finset Token :=
  (H.block j).biUnion fun l => F.image fun i => H.slot Δ i l

def code (H : Table) (Δ : ℚ → Plane) (i : ℚ) (I : Finset ℕ) := I.image (H.slot Δ i)

def domain (A : Finset Token) := A.image Prod.fst

def threshold (A : Finset Token) (s : Bool) (l : ℕ) :=
  ∑ v ∈ A, if v.1 = l then (if s then v.2.1 else v.2.2) else 0

lemma slot_inj (H : Table) (Δ : ℚ → Plane) (i : ℚ) : Function.Injective (H.slot Δ i) :=
  fun _ _ h => congrArg Prod.fst h

lemma code_domain (H : Table) (Δ : ℚ → Plane) (i : ℚ) (I : Finset ℕ) :
    domain (H.code Δ i I) = I := by
  rw [domain,code,image_image]
  change I.image id = I
  rw [image_id]

lemma code_threshold (H : Table) (Δ : ℚ → Plane) (i : ℚ) (s : Bool) {l : ℕ} (hl : l ∈ I) :
    threshold (H.code Δ i I) s l = padicValRat (H.row l).p (witness Δ s i) := by
  unfold threshold code
  rw [sum_image (H.slot_inj Δ i).injOn]
  cases s <;> simp [slot,reading,witness,coord,hl]

lemma code_sub (H : Table) (Δ : ℚ → Plane) (hi : i ∈ F) (hI : I ⊆ H.block j) :
    H.code Δ i I ⊆ H.tokens Δ F j := by
  intro v hv
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
  exact mem_biUnion.mpr ⟨l,hI hl,mem_image_of_mem _ hi⟩

lemma code_eq {I' : Finset ℕ} (h : H.code Δ i I = H.code Δ b I') :
    I = I' ∧ ∀ l ∈ I, reading Δ (H.row l).p i = reading Δ (H.row l).p b := by
  refine ⟨by simpa only [code_domain] using congrArg domain h,?_⟩
  intro l hl
  have hv : H.slot Δ i l ∈ H.code Δ b I' := h ▸ mem_image_of_mem _ hl
  obtain ⟨l',_,he⟩ := mem_image.mp hv
  have he' : l' = l := congrArg Prod.fst he
  subst l'
  exact congrArg Prod.snd he.symm

lemma entry_diff (H : Table) (hi : 0 < i) (hf : Fit Δ i) (l : ℕ) :
    H.entry l i = padicValRat (H.row l).p (Δ i).1 - padicValRat (H.row l).p (Δ i).2 := by
  let _ : Fact (H.row l).p.Prime := ⟨(H.row l).prime⟩
  rw [hf.2,padicValRat.mul hi.ne' hf.1,add_sub_cancel_right]
  rfl

lemma equal_entry (hi : 0 < i) (hf : Fit Δ i) (hb : 0 < b) (hg : Fit Δ b)
    {l : ℕ} (h : reading Δ (H.row l).p i = reading Δ (H.row l).p b) :
    H.entry l i = H.entry l b := by
  rw [H.entry_diff hi hf l,H.entry_diff hb hg l]
  exact congrArg (fun z : ℤ × ℤ => z.1 - z.2) h

def Limited (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (d K : ℕ) :=
  ∀ l ∈ H.indices d, (F.image (reading Δ (H.row l).p)).card ≤ K

lemma token_count (h : H.Limited Δ F d K) (hj : j < d) :
    (H.tokens Δ F j).card ≤ (H.block j).card*K := by
  unfold tokens
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro l hl
  have h' := h l (mem_biUnion.mpr ⟨j,mem_range.mpr hj,hl⟩)
  apply le_trans _ (card_image_le.trans h' : ((F.image (reading Δ (H.row l).p)).image
    (fun z => (l,z))).card ≤ K)
  rw [image_image]
  exact le_rfl

structure Cheap (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (d : ℕ) (Q U : ℝ) : Prop where
  full : ∀ j < d, ((H.tokens Δ F j).powerset.card:ℝ) ≤ Q
  few : ∀ j < d, ((codes (H.tokens Δ F j) (4*H.q)).card:ℝ) ≤ U

end
end Erdos52.Sample.Table
end SourceTokens

/- Erdos52/LargePrefixes.lean -/
section SourceLargePrefixes
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! Keep entire large prefix classes. Even after splitting into exact
records, the class count is paid for by two powers of the size gap. -/
def cell {α : Type} [DecidableEq α] (W : Finset ℚ) (f : ℚ → α) (u : α) :=
  W.filter fun i => f i = u

def heavy (H : Table) (F : Finset ℚ) (j : ℕ) (Q : ℝ) :=
  (F.image (H.key j)).filter fun v => Q^48 ≤ ((cell F (H.key j) v).card:ℝ)

def pool (H : Table) (F : Finset ℚ) (j : ℕ) (Q : ℝ) :=
  F.filter fun i => H.key j i ∈ H.heavy F j Q

lemma in_pool (hw : W ⊆ F) (hsize : Q^48 ≤ (W.card:ℝ))
    (hkey : ∀ i ∈ W, ∀ b ∈ W, H.key j i = H.key j b) : W ⊆ H.pool F j Q := by
  intro i hi
  refine mem_filter.mpr ⟨hw hi,mem_filter.mpr ⟨mem_image_of_mem _ (hw hi),hsize.trans ?_⟩⟩
  apply Nat.cast_le.mpr
  exact card_le_card fun b hb => mem_filter.mpr ⟨hw hb,hkey b hb i hi⟩

lemma heavy_bound (H : Table) (j : ℕ) (hQ : 2 ≤ Q) (hf : (F.card:ℝ) ≤ 2*Q^50) :
    ((H.heavy F j Q).card:ℝ) ≤ Q^3 := by
  have h0 : 0 < Q := by linarith
  apply le_of_mul_le_mul_right _ (pow_pos h0 48)
  calc
    _ = ∑ _ ∈ H.heavy F j Q, Q^48 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ H.heavy F j Q, ((cell F (H.key j) v).card:ℝ) :=
      sum_le_sum fun v hv => (mem_filter.mp hv).2
    _ ≤ (F.card:ℝ) := by
      unfold cell
      rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (card_filter_le _ _)
    _ ≤ 2*Q^50 := hf
    _ ≤ Q*Q^50 := by gcongr
    _ = Q^3*Q^48 := by ring

def serial (H : Table) (Δ : ℚ → Plane) (j : ℕ) (i : ℚ) :=
  (H.key j i,H.code Δ i (H.block j))

lemma serial_bound (hQ : 2 ≤ Q) (hf : (F.card:ℝ) ≤ 2*Q^50)
    (hc : H.Cheap Δ F d Q U) (hj : j < d) :
    (((H.pool F j Q).image (H.serial Δ j)).card:ℝ) ≤ Q^5 := by
  have h0 : 1 ≤ Q := by linarith
  have hs : (H.pool F j Q).image (H.serial Δ j) ⊆
      H.heavy F j Q ×ˢ (H.tokens Δ F j).powerset := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨hi,hkey⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨hkey,mem_powerset.mpr (H.code_sub Δ hi (Subset.refl _))⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  rw [card_product,Nat.cast_mul] at h
  apply h.trans
  have h' : 0 ≤ Q := by linarith
  apply (mul_le_mul (H.heavy_bound j hQ hf) (hc.full j hj) (by positivity)
    (by positivity)).trans
  rw [← pow_succ]
  exact pow_le_pow_right₀ h0 (by decide)

lemma covered (hQ : 2 ≤ Q) (hf : (F.card:ℝ) ≤ 2*Q^50)
    (hp : Positive F) (hfit : ∀ i ∈ F, Fit Δ i) (hv : H.Valid Δ F d t C c)
    (hc : H.Cheap Δ F d Q U) (hj : j < d) (hI : I ⊆ H.block j) :
    Covered F (H.pool F j Q) H.row I C Q := by
  let L := H.pool F j Q
  let f := H.serial Δ j
  refine ⟨(L.image f).image (cell L f),(Nat.cast_le.mpr card_image_le).trans
    (serial_bound hQ hf hc hj),?_,?_⟩
  · intro i hi
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_image_of_mem f hi),mem_filter.mpr ⟨hi,rfl⟩⟩
  · intro D hD
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hD
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv'
    have he' := (mem_filter.mp he).1
    refine ⟨(filter_subset _ _).trans (filter_subset _ _),e,he',?_⟩
    intro i hi l hl
    obtain ⟨hi,heq⟩ := mem_filter.mp hi
    have hi' := (mem_filter.mp hi).1
    have hk := Prod.mk.inj heq
    have hval (u : ℕ) (hu : u ∈ H.block j) : H.entry u i = H.entry u e :=
      equal_entry (hp i hi') (hfit i hi') (hp e he') (hfit e he') ((code_eq hk.2).2 u hu)
    exact ⟨hv.residual j hj i hi' e he' hk.1 hval l (hI hl),hval l (hI hl)⟩

end
end Erdos52.Sample.Table
end SourceLargePrefixes

/- Erdos52/BlockReadings.lean -/
section SourceBlockReadings
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! Enumerate thresholds by actual witness data. The cost of choosing
both the row set and every threshold is paid by a single sparse code. -/

def selections (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (j : ℕ) :=
  (codes (H.tokens Δ F j) (4*H.q)).filter fun A =>
    domain A ⊆ H.block j ∧ H.q ≤ (domain A).card

def make (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (j : ℕ) (Q : ℝ)
    (v : Finset Token × Bool) :=
  Sample.read Δ H.row (H.pool F j Q) (domain v.1) v.2 (threshold v.1 v.2)

def book (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ) (d : ℕ) (Q : ℝ) :=
  (range d).biUnion fun j =>
    ((H.selections Δ F j) ×ˢ (univ : Finset Bool)).image (H.make Δ F j Q)

lemma book_size (hc : H.Cheap Δ F d Q U) :
    ((H.book Δ F d Q).card:ℝ) ≤ d*(U*2) := by
  unfold book
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  conv_rhs => rw [← card_range d,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  have h := (Nat.cast_le (α := ℝ)).mpr (card_filter_le (codes (H.tokens Δ F j) (4*H.q))
    (fun A => domain A ⊆ H.block j ∧ H.q ≤ (domain A).card))
  have h' : ((H.selections Δ F j).card:ℝ) ≤ U := h.trans (hc.few j (mem_range.mp hj))
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_product,Nat.cast_mul,card_univ,Fintype.card_bool,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right h' (by norm_num)

lemma book_sampled (hQ : 2 ≤ (n:ℝ)^a) (hf : (F.card:ℝ) ≤ 2*((n:ℝ)^a)^50)
    (hp : Positive F) (hfit : ∀ i ∈ F, Fit Δ i) (hv : H.Valid Δ F d t C c)
    (hb : H.Budget d n B a β) (hc : H.Cheap Δ F d ((n:ℝ)^a) U) :
    ∀ r ∈ H.book Δ F d ((n:ℝ)^a), Sampled F Δ r n t a C c := by
  intro r hr
  obtain ⟨j,hj,hr⟩ := mem_biUnion.mp hr
  obtain ⟨⟨A,s⟩,h,rfl⟩ := mem_image.mp hr
  obtain ⟨hI,hq⟩ := (mem_filter.mp (mem_product.mp h).1).2
  have hj' := mem_range.mp hj
  exact ⟨H.row,domain A,_,s,threshold A s,
    (Nat.cast_le.mpr (card_le_card hI)).trans (hb.few j hj'),
    hv.tests j hj' _ hI hq,covered hQ hf hp hfit hv hc hj' hI,rfl⟩

def Splits (Δ : ℚ → Plane) (R : Finset (Test Plane ℚ)) (i b : ℚ) :=
  ∃ r ∈ R, i ∈ r.low ∧ Δ b ∈ r.ker

def gap (H : Table) (Δ : ℚ → Plane) (j : ℕ) (s : Bool) (i b : ℚ) :=
  (H.block j).filter fun l =>
    padicValRat (H.row l).p (witness Δ s i) + (H.row l).width ≤
      padicValRat (H.row l).p (witness Δ s b)

lemma split_gap (hj : j < d) (hi : i ∈ H.pool F j Q) (hb : b ∈ F) (s : Bool)
    (hg : H.q ≤ (H.gap Δ j s i b).card) : Splits Δ (H.book Δ F d Q) i b := by
  obtain ⟨I,hI,hsize⟩ := exists_subset_card_eq hg
  have hI' : I ⊆ H.block j := hI.trans (filter_subset _ _)
  let A := H.code Δ b I
  have hdom : domain A = I := H.code_domain Δ b I
  have hA : A ∈ H.selections Δ F j := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (H.code_sub Δ hb hI'),?_⟩,?_⟩
    · exact card_image_le.trans (by omega)
    · rw [hdom,hsize]
      exact ⟨hI',le_rfl⟩
  refine ⟨H.make Δ F j Q (A,s),mem_biUnion.mpr ⟨j,mem_range.mpr hj,
    mem_image_of_mem _ (mem_product.mpr ⟨hA,mem_univ s⟩)⟩,mem_filter.mpr ⟨hi,?_⟩,?_⟩
  · intro l hl
    have hl' : l ∈ I := hdom ▸ (show l ∈ domain A from hl)
    change _ ≤ threshold (H.code Δ b I) s l
    rw [H.code_threshold Δ b s hl']
    exact (mem_filter.mp (hI hl')).2
  · intro l hl
    have hl' : l ∈ I := hdom ▸ (show l ∈ domain A from hl)
    right
    change threshold (H.code Δ b I) s l ≤ _
    rw [H.code_threshold Δ b s hl']
    exact le_rfl

end
end Erdos52.Sample.Table
end SourceBlockReadings

/- Erdos52/NearCode.lean -/
section SourceNearCode
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! Two candidates with the same exceptions have the same next prefix.
This avoids having to choose nearest points in a moving grid. -/

def exceptional (H : Table) (Δ : ℚ → Plane) (j : ℕ) (i b : ℚ) :=
  (H.gap Δ j true i b ∪ H.gap Δ j true b i) ∪
  (H.gap Δ j false i b ∪ H.gap Δ j false b i)

def nearCode (H : Table) (Δ : ℚ → Plane) (j : ℕ) (b i : ℚ) :=
  H.code Δ i (H.exceptional Δ j i b)

lemma exception_sub : H.exceptional Δ j i b ⊆ H.block j :=
  union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (union_subset (filter_subset _ _) (filter_subset _ _))

def Miss (Δ : ℚ → Plane) (R : Finset (Test Plane ℚ)) (i b : ℚ) :=
  ¬Splits Δ R i b ∧ ¬Splits Δ R b i

lemma small_miss (hj : j < d) (hi : i ∈ H.pool F j Q) (hb : b ∈ H.pool F j Q)
    (h : Miss Δ (H.book Δ F d Q) i b) :
    H.nearCode Δ j b i ∈ codes (H.tokens Δ F j) (4*H.q) := by
  have h₁ (s : Bool) : (H.gap Δ j s i b).card < H.q :=
    lt_of_not_ge fun hq => h.1 (split_gap hj hi (mem_filter.mp hb).1 s hq)
  have h₂ (s : Bool) : (H.gap Δ j s b i).card < H.q :=
    lt_of_not_ge fun hq => h.2 (split_gap hj hb (mem_filter.mp hi).1 s hq)
  refine mem_filter.mpr ⟨mem_powerset.mpr (H.code_sub Δ (mem_filter.mp hi).1 exception_sub),?_⟩
  apply card_image_le.trans
  unfold exceptional
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans
  have := h₁ true
  have := h₁ false
  have := h₂ true
  have := h₂ false
  omega

lemma close_entry (hi : 0 < i) (hfi : Fit Δ i) (hb : 0 < b) (hfb : Fit Δ b)
    {l : ℕ} (hl : l ∈ H.block j) (hn : l ∉ H.exceptional Δ j i b) :
    |H.entry l i - H.entry l b| ≤ 2*((H.row l).width-1) := by
  simp only [exceptional,mem_union,gap,mem_filter,hl,true_and,not_or,not_le,
    witness,coord,ite_true,Bool.false_eq_true,ite_false] at hn
  rw [H.entry_diff hi hfi l,H.entry_diff hb hfb l,abs_le]
  omega

lemma near_agree {v : ℚ} (hp : Positive F) (hf : ∀ i ∈ F, Fit Δ i)
    (hi : i ∈ F) (hv : v ∈ F) (hb : b ∈ F)
    (h : H.nearCode Δ j b i = H.nearCode Δ j b v) : H.Agree j i v := by
  obtain ⟨he,he'⟩ := code_eq h
  intro l hl
  by_cases hx : l ∈ H.exceptional Δ j i b
  · rw [equal_entry (hp i hi) (hf i hi) (hp v hv) (hf v hv) (he' l hx),sub_self,abs_zero]
    have := width_pos (H.row l)
    omega
  · have hx' : l ∉ H.exceptional Δ j v b := he ▸ hx
    have h₁ := abs_le.mp (close_entry (hp i hi) (hf i hi) (hp b hb) (hf b hb) hl hx)
    have h₂ := abs_le.mp (close_entry (hp v hv) (hf v hv) (hp b hb) (hf b hb) hl hx')
    rw [abs_le]
    omega

end
end Erdos52.Sample.Table
end SourceNearCode

/- Erdos52/RichBlock.lean -/
section SourceRichBlock
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! If every block admitted a frequent next prefix, following those
prefixes would leave more than one label at the injective final key. -/

def Flat (H : Table) (W : Finset ℚ) (j : ℕ) (P : ℝ) :=
  ∀ v, P*((cell W (H.key (j+1)) v).card:ℝ) ≤ W.card

def Fixed (H : Table) (W : Finset ℚ) (j : ℕ) :=
  ∀ i ∈ W, ∀ b ∈ W, H.key j i = H.key j b

lemma rich_block (hv : H.Valid Δ F d t C c)
    (hQ : 2 ≤ Q) (hP : 1 ≤ P) (hpow : P^d ≤ Q) (he : E ⊆ F)
    (hsize : Q^49 ≤ (E.card:ℝ)) :
    ∃ j < d, ∃ W ⊆ E, Q^48 ≤ (W.card:ℝ) ∧ H.Fixed W j ∧ H.Flat W j P := by
  have hq : 0 < Q := by linarith
  have hp : 0 < P := by linarith
  by_contra h
  have follow (j : ℕ) (hj : j ≤ d) :
      ∃ W ⊆ E, Q^49 ≤ P^j*(W.card:ℝ) ∧ H.Fixed W j := by
    induction j with
    | zero =>
      exact ⟨E,Subset.refl _,by simpa using hsize,
        fun i hi b hb => hv.start i (he hi) b (he hb)⟩
    | succ j ih =>
      obtain ⟨W,hw,hs,hk⟩ := ih (by omega)
      have hw' : Q^48 ≤ (W.card:ℝ) := by
        apply le_of_mul_le_mul_left _ hq
        rw [← pow_succ']
        exact hs.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ hP (show j ≤ d by omega)).trans hpow) (by positivity))
      have hnf : ¬ H.Flat W j P := fun ht => h ⟨j,hj,W,hw,hw',hk,ht⟩
      unfold Flat at hnf
      obtain ⟨v,hv'⟩ := not_forall.mp hnf
      refine ⟨cell W (H.key (j+1)) v,(filter_subset _ _).trans hw,?_,?_⟩
      · rw [pow_succ P j,mul_assoc]
        exact hs.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hv') (by positivity))
      · intro i hi b hb
        exact (mem_filter.mp hi).2.trans (mem_filter.mp hb).2.symm
  obtain ⟨W,hw,hs,hk⟩ := follow d le_rfl
  have h1 : W.card ≤ 1 := card_le_one.mpr fun i hi b hb =>
    hv.finish (he (hw hi)) (he (hw hb)) (hk i hi b hb)
  have hlu : Q^49 ≤ Q := hs.trans (by
    simpa using mul_le_mul hpow (show (W.card:ℝ) ≤ 1 by exact_mod_cast h1)
      (Nat.cast_nonneg _) hq.le)
  have h2 := pow_lt_pow_right₀ (show 1 < Q by linarith) (show 1 < 49 by decide)
  rw [pow_one] at h2
  exact h2.not_ge hlu

end
end Erdos52.Sample.Table
end SourceRichBlock

/- Erdos52/PairCount.lean -/
section SourcePairCount
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! A sparse exception record and the initial prefix determine the
next prefix. A dispersion bound then controls all unseparated pairs. -/

variable {R : Finset (Test Plane ℚ)}

def misses (Δ : ℚ → Plane) (R : Finset (Test Plane ℚ)) (D : Finset ℚ) (b : ℚ) :=
  D.filter fun i => Miss Δ R i b

lemma flat_bound {α : Type} [DecidableEq α] {V : Finset ℚ}
    (hV : V ⊆ W) (f : ℚ → α) (S : Finset α) (hs : (S.card:ℝ) ≤ U)
    (hf : ∀ i ∈ V, f i ∈ S) (hP : 0 ≤ P) (hflat : H.Flat W j P)
    (hk : ∀ i ∈ V, ∀ v ∈ V, f i = f v → H.key (j+1) i = H.key (j+1) v) :
    P*(V.card:ℝ) ≤ U*W.card := by
  calc
    _ = ∑ u ∈ S, P*((cell V f u).card:ℝ) := by
      unfold cell
      rw [← mul_sum,← Nat.cast_sum,← card_eq_sum_card_fiberwise (s := V) (t := S) (f := f)
        (fun i hi => hf i hi)]
    _ ≤ ∑ _u ∈ S, (W.card:ℝ) := by
      apply sum_le_sum
      intro u _
      by_cases h : (cell V f u).Nonempty
      · obtain ⟨i,hi⟩ := h
        apply le_trans _ (hflat (H.key (j+1) i))
        apply mul_le_mul_of_nonneg_left _ hP
        apply Nat.cast_le.mpr
        apply card_le_card
        intro v hv
        obtain ⟨hv,he⟩ := mem_filter.mp hv
        obtain ⟨hi,he'⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hV hv,hk v hv i hi (he.trans he'.symm)⟩
      · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero]
        exact Nat.cast_nonneg _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)

lemma miss_count (hp : Positive F) (hf : ∀ i ∈ F, Fit Δ i) (hv : H.Valid Δ F d t C c)
    (hc : H.Cheap Δ F d Q U) (hj : j < d) (hw : W ⊆ F) (hs : Q^48 ≤ (W.card:ℝ))
    (hk : H.Fixed W j) (hflat : H.Flat W j P) (hP : 0 ≤ P) (hd : D ⊆ W) (hb : b ∈ D) :
    P*((misses Δ (H.book Δ F d Q) D b).card:ℝ) ≤ U*W.card := by
  have hl := in_pool hw hs hk
  refine flat_bound ((filter_subset _ _).trans hd) (H.nearCode Δ j b)
    _ (hc.few j hj) (fun i hi => small_miss hj (hl (hd (mem_filter.mp hi).1))
      (hl (hd hb)) (mem_filter.mp hi).2) hP hflat ?_
  intro i hi v hv' he
  have hi' := hd (mem_filter.mp hi).1
  have hv'' := hd (mem_filter.mp hv').1
  exact hv.step j hj i (hw hi') v (hw hv'') (hk i hi' v hv'')
    (near_agree hp hf (hw hi') (hw hv'') (hw (hd hb)) he)

def splitPairs (Δ : ℚ → Plane) (D : Finset ℚ) (r : Test Plane ℚ) :=
  ((D ∩ r.low) ×ˢ (high Δ D r)) ∪ ((high Δ D r) ×ˢ (D ∩ r.low))

lemma many_of_misses (h : ∀ b ∈ D, 2*((misses Δ R D b).card:ℝ) ≤ D.card) :
    ManyPairs Δ R D := by
  let A := R.biUnion (splitPairs Δ D)
  let B := D.biUnion fun b => (misses Δ R D b) ×ˢ ({b} : Finset ℚ)
  have hsub : D ×ˢ D ⊆ A ∪ B := by
    rintro ⟨i,b⟩ hmem
    obtain ⟨hi,hb⟩ := mem_product.mp hmem
    by_cases hs : Splits Δ R i b
    · obtain ⟨r,hr,hl,ht⟩ := hs
      exact mem_union_left _ (mem_biUnion.mpr ⟨r,hr,mem_union_left _
        (mem_product.mpr ⟨mem_inter.mpr ⟨hi,hl⟩,mem_filter.mpr ⟨hb,ht⟩⟩)⟩)
    by_cases hs' : Splits Δ R b i
    · obtain ⟨r,hr,hl,ht⟩ := hs'
      exact mem_union_left _ (mem_biUnion.mpr ⟨r,hr,mem_union_right _
        (mem_product.mpr ⟨mem_filter.mpr ⟨hi,ht⟩,mem_inter.mpr ⟨hb,hl⟩⟩)⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,hb,mem_product.mpr
      ⟨mem_filter.mpr ⟨hi,hs,hs'⟩,mem_singleton_self _⟩⟩)
  have hA : (A.card:ℝ) ≤ 2 * ∑ r ∈ R, separated Δ D r := by
    unfold A
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro r _
    unfold splitPairs separated
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    exact le_of_eq (by ring)
  have hB : 2*(B.card:ℝ) ≤ (D.card:ℝ)^2 := by
    unfold B
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le)
      (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [Nat.cast_sum,mul_sum,sq,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    rw [card_product,card_singleton,mul_one]
    exact h b hb
  have hi := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
  rw [card_product,Nat.cast_mul,Nat.cast_add] at hi
  unfold ManyPairs
  nlinarith [Nat.cast_nonneg (α := ℝ) A.card]

end
end Erdos52.Sample.Table
end SourcePairCount

/- Erdos52/SeparatedTable.lean -/
section SourceSeparatedTable
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! Each large subset admits a block with many separated pairs in every
subsequent restriction of relative density at least M^(-k). -/

lemma step_cost (hd : 1 ≤ d) (hm : 1 ≤ M) (hs : (M^(k+1))^d ≤ Q) :
    M^(k+1) ≤ Q := by
  have h : 1 ≤ M^(k+1) := one_le_pow₀ hm
  exact (by simpa using pow_le_pow_right₀ h hd : M^(k+1) ≤ (M^(k+1))^d).trans hs

theorem separated_table (hp : Positive F) (hf : ∀ i ∈ F, Fit Δ i)
    (hv : H.Valid Δ F d t C c) (hc : H.Cheap Δ F d Q U)
    (hd : 1 ≤ d) (hQ : 2 ≤ Q) (hm : 1 ≤ M) (hu : 2*U ≤ M)
    (hscale : (M^(k+1))^d ≤ Q) :
    SeparatedBlocks Δ F (H.book Δ F d Q) Q M k := by
  have hm' : 0 < M := by linarith
  have hq : 1 ≤ Q := by linarith
  have h0 : 0 < Q := by linarith
  intro E he hs
  obtain ⟨j,hj,W,hw,hsize,hkey,hflat⟩ :=
    rich_block hv hQ (one_le_pow₀ hm) hscale he hs
  refine ⟨W,W.card/M^k,hw,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ = M^(k+1)*Q^46 := by rw [pow_succ]; ring
      _ ≤ Q*Q^46 := mul_le_mul_of_nonneg_right (step_cost hd hm hscale) (by positivity)
      _ ≤ Q^48 := by rw [← pow_succ']; exact pow_le_pow_right₀ hq (by decide)
      _ ≤ _ := hsize
  · exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  intro D hD hbig
  have hbig' := (div_le_iff₀ (by positivity : 0 < M^k)).mp hbig
  apply many_of_misses
  intro b hb
  let X : ℝ := (misses Δ (H.book Δ F d Q) D b).card
  have h₁ : M^(k+1)*X ≤ U*W.card :=
    miss_count hp hf hv hc hj (hw.trans he) hsize hkey hflat (by positivity) hD hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < M^(k+1))
  calc
    _ = 2*(M^(k+1)*X) := by unfold X; ring
    _ ≤ 2*(U*W.card) := by linarith
    _ = 2*U*W.card := by ring
    _ ≤ M*W.card := mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ M*(D.card*M^k) := mul_le_mul_of_nonneg_left hbig' hm'.le
    _ = _ := by rw [pow_succ]; ring

lemma scale_ok (hd : 1 ≤ d) (hu : 16*(d:ℝ) ≤ U) :
    1 ≤ U^2 ∧ 8*(d*(U*2)) ≤ U^2 ∧ 2*U ≤ U^2 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hu' : 2 ≤ U := by linarith
  exact ⟨one_le_pow₀ (by linarith),by nlinarith,by nlinarith⟩

def Extracted (E : Finset ℚ) (Δ : ℚ → Plane) (n t k : ℕ) (a C c : ℝ) :=
  ∃ (F : Finset ℚ) (R : Finset (Test Plane ℚ)) (M : ℝ),
    F ⊆ E ∧ ((n:ℝ)^a)^50 ≤ (F.card:ℝ) ∧ 1 ≤ M ∧ 8*R.card ≤ M ∧
    M^k ≤ (n:ℝ)^a ∧ (∀ r ∈ R, Sampled F Δ r n t a C c) ∧
    SeparatedBlocks Δ F R ((n:ℝ)^a) M k

theorem extract (he : F ⊆ E) (hsize : ((n:ℝ)^a)^50 ≤ (F.card:ℝ))
    (hf : (F.card:ℝ) ≤ 2*((n:ℝ)^a)^50)
    (hp : Positive F) (hfit : ∀ i ∈ F, Fit Δ i) (hv : H.Valid Δ F d t C c)
    (hb : H.Budget d n B a β) (hc : H.Cheap Δ F d ((n:ℝ)^a) U)
    (hd : 1 ≤ d) (hQ : 2 ≤ (n:ℝ)^a) (hu : 16*(d:ℝ) ≤ U)
    (hscale : ((U^2)^(k+1))^d ≤ (n:ℝ)^a) : Extracted E Δ n t k a C c := by
  obtain ⟨hm,hs,hu'⟩ := scale_ok hd hu
  exact ⟨F,H.book Δ F d ((n:ℝ)^a),U^2,he,hsize,hm,
    (mul_le_mul_of_nonneg_left (book_size hc) (by norm_num)).trans hs,
    (pow_le_pow_right₀ hm (Nat.le_succ _)).trans (step_cost hd hm hscale),
    book_sampled hQ hf hp hfit hv hb hc,
    separated_table hp hfit hv hc hd hQ hm hu' hscale⟩

end
end Erdos52.Sample.Table
end SourceSeparatedTable

/- Erdos52/TableScales.lean -/
section SourceTableScales
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Table
open Refine Congruence Digits
noncomputable section

variable {H : Table} {Δ : ℚ → Plane} {F W D E : Finset ℚ} {I : Finset ℕ}
    {i b : ℚ} {j n K k d t : ℕ} {a B C c Q M U P β : ℝ}


/-! The number of blocks is chosen after K. The threshold for transferring
tests is fixed before seeing the table or choosing a bounded alphabet. -/

lemma trim {x : ℝ} (hx : 1 ≤ x) (he : x ≤ (E.card:ℝ)) :
    ∃ F ⊆ E, x ≤ (F.card:ℝ) ∧ (F.card:ℝ) ≤ 2*x := by
  obtain ⟨F,hf,hs⟩ := exists_subset_card_eq (Nat.ceil_le.mpr he)
  refine ⟨F,hf,?_⟩
  rw [hs]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le.trans (by linarith)⟩

lemma limit_labels (hd : 1 ≤ d) (hn : 1 < (n:ℝ)) (ha : 0 < a)
    (hb : H.Budget d n B a β) (he : E ⊆ F)
    (hs : ((n:ℝ)^a)^60 ≤ (E.card:ℝ)) (hal : Alphabet F Δ n a B K) :
    ∃ W ⊆ E, ((n:ℝ)^a)^50 ≤ (W.card:ℝ) ∧ (W.card:ℝ) ≤ 2*((n:ℝ)^a)^50 ∧
      H.Limited Δ W d K := by
  let L := (H.indices d).toList.map fun l => (H.row l).p
  have hn0 : (0:ℝ) < n := by linarith
  have he' : E.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hs))
  have hp (p : ℕ) (h : p ∈ L) : Nat.Prime p := by
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
    exact (H.row l).prime
  obtain ⟨V,hV,hcost,hlim⟩ := hal E he he' L hp
    (by simpa only [L,List.length_map,length_toList] using hb.length hd)
  have hQ := (Real.one_lt_rpow hn ha).le
  have hv : ((n:ℝ)^a)^50 ≤ (V.card:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)^(3*a))
    apply le_trans _ (hs.trans hcost)
    rw [show (3:ℝ)*a = a*((3:ℕ):ℝ) by push_cast;ring,Real.rpow_mul_natCast hn0.le a 3,← pow_add]
    exact pow_le_pow_right₀ hQ (by decide)
  obtain ⟨W,hw,hs',hc⟩ := trim (one_le_pow₀ hQ) hv
  refine ⟨W,hw.trans hV,hs',hc,?_⟩
  intro l hl
  exact (card_le_card (image_mono _ hw)).trans
    (hlim (H.row l).p (List.mem_map.mpr ⟨l,mem_toList.mpr hl,rfl⟩))

lemma token_length (_ha : 0 < a) (hn : 1 < (n:ℝ)) (hd : 1 ≤ d)
    (hcost : (K:ℝ)*B ≤ a*d) (hb : H.Budget d n B a β)
    (hl : H.Limited Δ F d K) (hj : j < d) :
    ((H.tokens Δ F j).card:ℝ) ≤ a*Real.logb 2 n := by
  have hL := Real.logb_pos (by norm_num : (1:ℝ) < 2) hn
  have hh := Nat.cast_le (α := ℝ) |>.mpr (token_count hl hj)
  rw [Nat.cast_mul] at hh
  apply hh.trans
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ) < d)
  calc
    _ = (K:ℝ)*(d*(H.block j).card) := by ring
    _ ≤ (K:ℝ)*(B*Real.logb 2 n) := mul_le_mul_of_nonneg_left (hb.size j hj) (by positivity)
    _ = (K:ℝ)*B*Real.logb 2 n := by ring
    _ ≤ a*d*Real.logb 2 n := mul_le_mul_of_nonneg_right hcost hL.le
    _ = _ := by ring

lemma select_scales (ha : 0 < a) (hB : 0 < B) (hK : 2 ≤ K) (k : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N,
    1 < (n:ℝ) ∧ 2 ≤ (n:ℝ)^a ∧ ∃ U : ℝ, 16*d ≤ U ∧
      ((U^2)^(k+1))^d ≤ (n:ℝ)^a ∧
      ∀ (H : Table) (Δ : ℚ → Plane) (F : Finset ℚ),
        H.Budget d n B a β → H.Limited Δ F d K → H.Cheap Δ F d ((n:ℝ)^a) U := by
  obtain ⟨d,h⟩ := exists_nat_gt ((K:ℝ)*B/a)
  have hd : 1 ≤ d := Nat.cast_pos.mp (lt_trans (by positivity) h)
  have hprice : (K:ℝ)*B ≤ a*d := by rw [mul_comm a];exact ((div_lt_iff₀ ha).mp h).le
  let r := 2*((k+1)*d)
  have hr : 0 < r := by unfold r;positivity
  let δ := a/(r:ℝ)
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨β,hβ,hc⟩ := cheap_codes (α := Token) ha hδ
  obtain ⟨N,hN⟩ := Parameters.eventually_large (by positivity : (0:ℝ) ≤ 16*d) hδ
  obtain ⟨M,hM⟩ := Parameters.eventually_large (by norm_num : (0:ℝ) ≤ 2) ha
  refine ⟨d,hd,β,hβ,N+M+2,?_⟩
  intro n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  refine ⟨hn',hM n (by omega),(n:ℝ)^δ,hN n (by omega),?_,?_⟩
  · rw [← pow_mul,← pow_mul,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
    change (n:ℝ)^(δ*r) ≤ (n:ℝ)^a
    rw [show δ*r = a by exact div_mul_cancel₀ _ (by positivity : (r:ℝ) ≠ 0)]
  · intro H Δ F hb hl
    have hlen := fun j hj => token_length ha hn' hd hprice hb hl (j := j) hj
    exact ⟨fun j hj => powerset_price _ hn' (hlen j hj),
      fun j hj => hc _ hn' _ (hlen j hj) _ hb.short⟩

end
end Erdos52.Sample.Table
end SourceTableScales

/- Erdos52/TableSampling.lean -/
section SourceTableSampling
/-! The only remaining sampling input here is a table with prefix
properties. It involves no valuation alphabet, threshold menu, separated
pairs, low fibers or estimates for signed sums. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Refine Congruence Sample Digits

def BlockSampling : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/100 →
    ∀ θ : ℝ, 0 < θ → θ ≤ a/1000 → ∀ J : ℕ, 1 ≤ J →
    ∃ B : ℝ, 0 < B ∧ ∀ d t : ℕ, 1 ≤ d → ∀ β : ℝ, 0 < β →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ Z E : Finset ℚ,
      Z.Nonempty → Positive Z → Z.card ≤ n^J →
      (n:ℝ)^(100*a) ≤ E.card → E.card ≤ n →
      (∀ i ∈ E, mulOverlap Z n θ i) → ∀ Δ : ℚ → Plane,
      ∃ (F : Finset ℚ) (H : Sample.Table), F ⊆ E ∧ ((n:ℝ)^a)^60 ≤ (F.card:ℝ) ∧
        H.Budget d n B a β ∧ H.Valid Δ F d t C c

theorem sampling_of_blocks (h : BlockSampling) : SamplingExtraction := by
  intro a ha ha' θ ht ht' J hJ k t _hk
  obtain ⟨B,hB,h⟩ := h a ha ha' θ ht ht' J hJ
  refine ⟨B,hB,?_⟩
  intro K hK
  obtain ⟨d,hd,β,hβ,M,hM⟩ := Sample.Table.select_scales ha hB hK k
  obtain ⟨C,c,hC,hc,N,hN⟩ := h d t hd β hβ
  refine ⟨C,c,hC,hc,M+N,?_⟩
  intro n hn Z E hz hp hsize he hmul Δ hfit hal
  obtain ⟨hn',hq,U,hu,hscale,hcheap⟩ := hM n (by omega)
  have hh : (n:ℝ)^(100*a) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn'.le (show 100*a ≤ 1 by linarith)
  obtain ⟨E',he',hs⟩ := exists_subset_card_eq (Nat.ceil_le.mpr he.le)
  have hcard : (n:ℝ)^(100*a) ≤ E'.card := by rw [hs]; exact Nat.le_ceil _
  have hcard' : E'.card ≤ n := by rw [hs]; exact Nat.ceil_le.mpr hh
  obtain ⟨V,H,hv,hbig,hb,hvalid⟩ :=
    hN n (by omega) Z E' hz hp hsize hcard hcard' (fun i hi => hmul i (he' hi)) Δ
  obtain ⟨F,hF,hlo,hhi,hl⟩ :=
    Sample.Table.limit_labels hd hn' ha hb (hv.trans he') hbig hal
  have hf := hF.trans (hv.trans he')
  exact Sample.Table.extract hf hlo hhi (fun i hi => (hmul i (hf hi)).1)
    (fun i hi => hfit i (hf hi)) (hvalid.restrict hF) hb (hcheap H Δ F hb hl) hd hq hu hscale

theorem integer_sum_product_of_blocks_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : BlockSampling) : IntegerSumProduct :=
  integer_sum_product_of_sampling_and_geometry gp hl (sampling_of_blocks hs)

end Erdos52
end SourceTableSampling

/- Erdos52/PolicyScales.lean -/
section SourcePolicyScales
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section


/-! A single penalty base works for every path of the stated length.
The choice is independent of the label set and the row moduli. -/

namespace Online
variable {a B β : ℝ} {t n m : ℕ}

lemma eventually_log (x : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, x ≤ Real.logb 2 n := by
  obtain ⟨N,h⟩ := exists_nat_ge ((2:ℝ)^x)
  refine ⟨N,fun n hn => ?_⟩
  have h' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity) (h.trans (Nat.cast_le.mpr hn))
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h'

lemma eventually_few (ha : 0 < a) (hb : 0 < B) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m:ℝ) ≤ B*Real.logb 2 n → (m:ℝ) ≤ (n:ℝ)^(a/4) := by
  let x := (2:ℝ)^((a/8)/B) - 1
  have hx : 0 < x := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))
  obtain ⟨N,hN⟩ := Parameters.eventually_large (inv_pos.mpr hx).le
    (by positivity : 0 < a/8)
  refine ⟨N+1,?_⟩
  intro n hn m hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have h₁ : (m:ℝ)*x ≤ (n:ℝ)^(a/8) := by
    apply le_trans _ (Digits.price_power (by positivity : 0 < a/8) hb hn' hm)
    have h := one_add_mul_le_pow (by linarith : -2 ≤ x) m
    rw [show 1+x = (2:ℝ)^((a/8)/B) by unfold x;ring] at h
    linarith
  calc
    _ = x⁻¹ * (m*x) := by field_simp
    _ ≤ (n:ℝ)^(a/8)*(n:ℝ)^(a/8) :=
      mul_le_mul (hN n (by omega)) h₁ (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn0,show a/8+a/8=a/4 by ring]

lemma penalty (hb : 0 < B) (hβ : 0 < β) (t : ℕ) :
    ∃ L : ℝ, 1 < L ∧ ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n ∧
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ β*Real.logb 2 n ∧
        ∀ m : ℕ, (m:ℝ) ≤ B*Real.logb 2 n → 2^m * (n:ℝ)^(t+3) < L^q := by
  let r := (B+(t:ℝ)+4)*2/β
  have hr : 0 < r := by unfold r;positivity
  obtain ⟨N,hN⟩ := eventually_log (2/β)
  refine ⟨(2:ℝ)^r,Real.one_lt_rpow (by norm_num) hr,N+2,?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  let w := Real.logb 2 n
  let q := ⌈β*w/2⌉₊
  have hw : 0 < w := Real.logb_pos (by norm_num) hn'
  have hw' : 2 ≤ w*β := (div_le_iff₀ hβ).mp (hN n (by omega))
  have hq : β*w/2 ≤ (q:ℝ) := Nat.le_ceil _
  refine ⟨hn2,q,Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hq),?_,?_⟩
  · have hq' : (q:ℝ) < β*w/2+1 := Nat.ceil_lt_add_one (by positivity)
    change (q:ℝ) ≤ β*w
    linarith
  intro m hm
  have hbase : (2:ℝ)^m ≤ (n:ℝ)^B := by
    simpa using price hn' (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2) (by norm_num) hm
  calc
    _ ≤ (n:ℝ)^B * (n:ℝ)^(t+3) := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = (n:ℝ)^(B+((t:ℝ)+3)) := by
      rw [Real.rpow_add hn0]
      norm_cast
    _ < (n:ℝ)^(B+(t:ℝ)+4) := Real.rpow_lt_rpow_of_exponent_lt hn' (by linarith)
    _ = (2:ℝ)^(r*(β*w/2)) := by
      rw [show r*(β*w/2) = Real.logb 2 n * (B+(t:ℝ)+4) by unfold r w;field_simp,
        Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb (by norm_num) (by norm_num) hn0]
    _ ≤ (2:ℝ)^(r*(q:ℝ)) := Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (mul_le_mul_of_nonneg_left hq hr.le)
    _ = _ := Real.rpow_mul_natCast (by norm_num) _ _

end Online

end
end Erdos52.Sample
end SourcePolicyScales

/- Erdos52/TraceBlocks.lean -/
section SourceTraceBlocks
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Path
noncomputable section


/-! Deterministic grouping of a sequence of elementary responses. The
last block may be short or empty, and the final key is still injective. -/

structure Trace where
  row : Rows
  key : ℕ → ℚ → ℕ
  len : ℕ

namespace Trace

variable {S : Trace} {F : Finset ℚ} {i b : ℚ} {C c a β B : ℝ} {j d n q t : ℕ}
    {Δ : ℚ → Plane}

def entry (S : Trace) (l : ℕ) (i : ℚ) := padicValRat (S.row l).p i

structure Regular (S : Trace) (F : Finset ℚ) (C : ℝ) : Prop where
  start : ∀ i ∈ F, ∀ b ∈ F, S.key 0 i = S.key 0 b
  finish : Set.InjOn (S.key S.len) (↑F : Set ℚ)
  step : ∀ l < S.len, ∀ i ∈ F, ∀ b ∈ F, S.key l i = S.key l b →
    |S.entry l i - S.entry l b| ≤ 4*((S.row l).width-1) → S.key (l+1) i = S.key (l+1) b
  control : ∀ l < S.len, ∀ i ∈ F, ∀ b ∈ F, S.key l i = S.key l b →
    Within (S.row l).P C b i

def depth (S : Trace) (d j : ℕ) := min S.len (j*(S.len/d+1))

def group (S : Trace) (d q : ℕ) : Table where
  row := S.row
  block j := Ico (S.depth d j) (S.depth d (j+1))
  key j := S.key (S.depth d j)
  q := q

lemma end_depth (S : Trace) (hd : 1 ≤ d) : S.depth d d = S.len := by
  unfold depth
  have := Nat.mod_add_div S.len d
  have := Nat.mod_lt S.len hd
  rw [Nat.mul_add,Nat.mul_one,min_eq_left (by omega)]

lemma sub (S : Trace) (d q j : ℕ) : (S.group d q).block j ⊆ range S.len := by
  intro l hl
  exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hl).2 (min_le_left _ _))

lemma length (S : Trace) (d q j : ℕ) :
    ((S.group d q).block j).card ≤ S.len/d+1 := by
  unfold group depth
  simp only [Nat.card_Ico,Nat.succ_mul]
  generalize S.len/d = m
  omega

lemma propagate (hv : S.Regular F C) (hi : i ∈ F) (hb : b ∈ F)
    (hk : S.key (S.depth d j) i = S.key (S.depth d j) b)
    (h : (S.group d q).Agree j i b) (l : ℕ)
    (h₁ : S.depth d j ≤ l) (h₂ : l ≤ S.depth d (j+1)) :
    S.key l i = S.key l b := by
  induction l, h₁ using Nat.le_induction with
  | base => exact hk
  | succ l h₁ ih =>
    have hl : l ∈ (S.group d q).block j := mem_Ico.mpr ⟨h₁,h₂⟩
    exact hv.step l (mem_range.mp (S.sub d q j hl)) i hi b hb (ih (by omega)) (h l hl)

theorem valid (hv : S.Regular F C) (hd : 1 ≤ d)
    (ht : ∀ I ⊆ range S.len, q ≤ I.card → Transfer Δ S.row F I t c) :
    (S.group d q).Valid Δ F d t C c := by
  constructor
  · simpa [group,depth] using hv.start
  · simpa only [group,S.end_depth hd] using hv.finish
  · intro j _ i hi b hb hk h
    apply propagate hv hi hb hk h _ _ le_rfl
    exact min_le_min_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · intro j _ i hi b hb hk h l hl
    have hag : (S.group d q).Agree j i b := by
      intro u hu
      rw [h u hu,sub_self,abs_zero]
      have := Table.width_pos ((S.group d q).row u)
      omega
    obtain ⟨hl₁,hl₂⟩ := mem_Ico.mp hl
    exact hv.control l (mem_range.mp (S.sub d q j hl)) i hi b hb
      (propagate hv hi hb hk hag l hl₁ hl₂.le)
  · exact fun j _ I hI hq => ht I (hI.trans (S.sub d q j)) hq

lemma budget (hm : (S.len:ℝ) ≤ B*Real.logb 2 n) (hd : (d:ℝ) ≤ Real.logb 2 n)
    (hs : (S.len:ℝ) ≤ (n:ℝ)^(a/4)) (hq : 0 < q) (hq' : (q:ℝ) ≤ β*Real.logb 2 n) :
    (S.group d q).Budget d n (B+1) a β := by
  refine ⟨hq,hq',?_,fun j _ => (Nat.cast_le.mpr (card_le_card (S.sub d q j))).trans
    (by rwa [card_range])⟩
  intro j _
  have h : d*((S.group d q).block j).card ≤ S.len+d := by
    apply (Nat.mul_le_mul_left _ (S.length d q j)).trans
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le S.len d) _
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_add] at h'
  linarith

end Trace

end
end Erdos52.Sample
end SourceTraceBlocks

/- Erdos52/RowSampling.lean -/
section SourceRowSampling
/-! A row-by-row sampling theorem suffices. It only mentions the
original popular ratios and a policy choosing a place after the current
widths have been set. No additive witnesses enter this statement. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Sample Congruence

def RowSampling : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/100 →
    ∀ θ : ℝ, 0 < θ → θ ≤ a/1000 → ∀ J : ℕ, 1 ≤ J →
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ Z E : Finset ℚ,
      Z.Nonempty → Positive Z → Z.card ≤ n^J →
      (n:ℝ)^(100*a) ≤ E.card → E.card ≤ n →
      (∀ i ∈ E, mulOverlap Z n θ i) → ∀ g : Policy,
      ∃ (F : Finset ℚ) (S : Sample.Trace), F ⊆ E ∧ ((n:ℝ)^a)^60 ≤ (F.card:ℝ) ∧
        (S.len:ℝ) ≤ B*Real.logb 2 n ∧ Follows g S.row S.len ∧ S.Regular F C

theorem blocks_of_rows (h : RowSampling) : BlockSampling := by
  intro a ha ha' θ ht ht' J hJ
  obtain ⟨B,C,hB,hC,N,hN⟩ := h a ha ha' θ ht ht' J hJ
  refine ⟨B+1,by positivity,?_⟩
  intro d t hd β hβ
  obtain ⟨L,hL,M,hM⟩ := Online.penalty hB hβ t
  obtain ⟨A,hA⟩ := Online.eventually_log d
  obtain ⟨D,hD⟩ := Online.eventually_few ha hB
  have hL' : 0 < L := by linarith
  refine ⟨C,L⁻¹,hC,by positivity,M+N+A+D,?_⟩
  intro n hn Z E hz hp hsize he he' hmul Δ
  obtain ⟨hn',q,hq,hq',hprice⟩ := hM n (by omega)
  let g := Online.choose (Online.tests E Δ t) hL'
  obtain ⟨F,S,hf,hs,hlen,hg,hv⟩ :=
    hN n (by omega) Z E hz hp hsize he he' hmul g
  refine ⟨F,S.group d q,hf,hs,
    Sample.Trace.budget hlen (hA n (by omega)) (hD n (by omega) _ hlen) hq hq',?_⟩
  apply Sample.Trace.valid hv hd
  intro I hI hq s e he b hb x hx
  exact Online.simultaneous hn' he' hL.le hL' hg (hprice _ hlen) hI hq
    s e (hf he) b (hf hb) x (fun j => hf (hx j))

theorem integer_sum_product_of_rows_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : RowSampling) : IntegerSumProduct :=
  integer_sum_product_of_blocks_and_geometry gp hl (blocks_of_rows hs)

end Erdos52
end SourceRowSampling

/- Erdos52/PrizePruning.lean -/
section SourcePrizePruning
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! At a split paid for by auxiliary information, one can choose one
answer per old key while preserving the discounted total prize. -/

abbrev Key := ℚ → ℕ

variable {F : Finset ℚ} {w : ℚ → ℝ} {u v : Key} {p : ℕ → ℕ → ℝ}

def consistent (F : Finset ℚ) (u v : Key) :=
  ∀ i ∈ F, ∀ j ∈ F, u i = u j → v i = v j

lemma one_answer (hn : ∀ i ∈ F, 0 ≤ w i)
    (hp : ∀ x y, 0 ≤ p x y)
    (hs : ∀ x, ∑ y ∈ F.image v, p x y ≤ 1) (x : ℕ) :
    ∃ y : ℕ, (∑ i ∈ F, if u i = x then w i * p x (v i) else 0) ≤
      ∑ i ∈ F, if u i = x ∧ v i = y then w i else 0 := by
  by_cases hf : F.Nonempty
  · let mass := fun y => ∑ i ∈ F, if u i = x ∧ v i = y then w i else 0
    obtain ⟨y,_,hy⟩ := (F.image v).exists_max_image mass (hf.image v)
    have hpos : 0 ≤ mass y := sum_nonneg fun i hi => by split <;> [exact hn i hi;exact le_rfl]
    refine ⟨y,?_⟩
    calc
      _ = ∑ z ∈ F.image v, mass z * p x z := by
        simp only [mass,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [sum_eq_single_of_mem (v i) (mem_image_of_mem _ hi)]
        · simp [ite_mul]
        · intro j _ hj
          simp [Ne.symm hj]
      _ ≤ ∑ z ∈ F.image v, mass y * p x z :=
        sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hy z hz) (hp x z)
      _ ≤ mass y := by rw [← mul_sum]; exact mul_le_of_le_one_right hpos (hs x)
  · exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp hf]⟩

theorem prune (u : Key) (hn : ∀ i ∈ F, 0 ≤ w i)
    (hp : ∀ x y, 0 ≤ p x y) (hs : ∀ x, ∑ y ∈ F.image v, p x y ≤ 1) :
    ∃ D ⊆ F, consistent D u v ∧ (∑ i ∈ F, w i * p (u i) (v i)) ≤ ∑ i ∈ D, w i := by
  choose a ha using one_answer (u := u) hn hp hs
  let D := F.filter fun i => v i = a (u i)
  refine ⟨D,filter_subset _ _,?_,?_⟩
  · intro i hi j hj he
    rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,he]
  · have h := sum_le_sum (s := F.image u) fun x _ => ha x
    rw [sum_comm,sum_comm (s := F.image u)] at h
    unfold D
    rw [sum_filter]
    apply le_trans _ (h.trans _)
    · apply sum_le_sum
      intro i hi
      rw [sum_eq_single_of_mem (u i) (mem_image_of_mem _ hi)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
    · apply sum_le_sum
      intro i hi
      rw [sum_eq_single_of_mem (u i) (mem_image_of_mem _ hi)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]

end Protocol
end
end Erdos52.Sample
end SourcePrizePruning

/- Erdos52/IncidenceState.lean -/
section SourceIncidenceState
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! The state space is a nonempty set of incidences, equipped with
the uniform measure. The second endpoint is Y = R * X. -/

abbrev Edge := ℚ × ℚ

def R (e : Edge) := e.1
def X (e : Edge) := e.2
def Y (e : Edge) := e.1 * e.2
def K (f : Key) (e : Edge) := f e.1

structure Cloud where
  edges : Finset Edge
  ne : edges.Nonempty
  pos : ∀ e ∈ edges, 0 < R e ∧ 0 < X e

namespace Cloud

variable (S : Cloud) {α : Type}

def μ := FinDist.uniform S.edges S.ne
def labels := S.edges.image R
def height := Real.logb 2 S.edges.card

lemma ent : entropy S.μ = S.height := entropy_uniform _ _

lemma positive {e : Edge} (he : e ∈ S.edges) : 0 < S.μ.w e := by
  have h : 0 < S.edges.card := card_pos.mpr S.ne
  simp [μ,FinDist.uniform,he,h]

lemma map_pos (f : Edge → α) {x : α} (hx : x ∈ (S.μ.map f).supp) :
    0 < (S.μ.map f).w x := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact sum_pos (fun u hu => S.positive (mem_filter.mp hu).1) ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩

lemma value_pos (f : Edge → α) {e : Edge} (he : e ∈ S.edges) :
    0 < (S.μ.map f).w (f e) := S.map_pos f (mem_image_of_mem f he)

def answer (f g : Key) (x y : ℕ) :=
  (S.μ.map (pair (K f) (K g))).w (x,y) / (S.μ.map (K f)).w x

lemma answer_pos (f g : Key) {i : ℚ} (hi : i ∈ S.labels) :
    0 < S.answer f g (f i) (g i) := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact div_pos (S.value_pos (pair (K f) (K g)) he) (S.value_pos (K f) he)

lemma answer_nn (f g : Key) (x y : ℕ) : 0 ≤ S.answer f g x y :=
  div_nonneg (FinDist.w_nonneg _ _) (FinDist.w_nonneg _ _)

lemma answer_bound (f g : Key) (x : ℕ) (V : Finset ℕ) :
    ∑ y ∈ V, S.answer f g x y ≤ 1 := by
  let ν := S.μ.map (pair (K f) (K g))
  have hle : (∑ y ∈ V, ν.w (x,y)) ≤ (S.μ.map (K f)).w x := by
    have hw : (S.μ.map (K f)).w x = (ν.map Prod.fst).w x :=
      (FinDist.map_comp_w S.μ (pair (K f) (K g)) Prod.fst x).symm
    rw [hw]
    let U := V.image (fun y => (x,y))
    have hi : Function.Injective (fun y : ℕ => (x,y)) := fun _ _ h => (Prod.mk.inj h).2
    have hup : (∑ y ∈ V, ν.w (x,y)) = ∑ z ∈ U, ν.w z :=
      (sum_image hi.injOn (f := ν.w)).symm
    rw [hup]
    change (∑ z ∈ U, ν.w z) ≤ ν.prob (fun z => z.1=x)
    rw [ν.prob_eq_sum_of_superset _ (subset_union_left (s₂ := U))]
    apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => ν.w_nonneg z)
    intro z hz
    simp only [mem_filter]
    refine ⟨mem_union_right _ hz,?_⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    rfl
  unfold answer
  rw [← sum_div]
  rcases (S.μ.map (K f)).w_nonneg x |>.eq_or_lt with h|h
  · rw [← h,div_zero];norm_num
  · exact (div_le_iff₀ h).mpr (by rw [one_mul];exact hle)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceIncidenceState

/- Erdos52/PrizeEntropy.lean -/
section SourcePrizeEntropy
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Retaining one auxiliary answer per key incurs its conditional
entropy in expected log weight. This identity is exact. -/

namespace Cloud
variable (S : Cloud) {w : ℚ → ℝ} {α : Type}

def value (w : ℚ → ℝ) := S.μ.expect (fun e => Real.logb 2 (w (R e)))
def reduce (u v : Key) (w : ℚ → ℝ) (i : ℚ) := w i * S.answer u v (u i) (v i)
def charge (u v : Key) := H S.μ (pair (K u) (K v)) - H S.μ (K u)

lemma log_mass (f : Edge → α) :
    S.μ.expect (fun e => Real.logb 2 ((S.μ.map f).w (f e))) = -H S.μ f := by
  rw [← FinDist.expect_map S.μ f (fun x => Real.logb 2 ((S.μ.map f).w x))]
  unfold H FinDist.expect entropy
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro x hx
  rw [negMulLog2_of_pos (S.map_pos f hx),neg_mul,neg_neg]

lemma value_reduce (hw : ∀ i ∈ S.labels, 0 < w i) (u v : Key) :
    S.value (S.reduce u v w) = S.value w - S.charge u v := by
  let f := K u
  let g := pair (K u) (K v)
  have he : S.value (S.reduce u v w) = S.value w +
      (S.μ.expect (fun e => Real.logb 2 ((S.μ.map g).w (g e))) -
       S.μ.expect (fun e => Real.logb 2 ((S.μ.map f).w (f e)))) := by
    unfold value
    rw [← expect_sub,← FinDist.expect_add]
    unfold FinDist.expect
    apply sum_congr rfl
    intro e he
    have hl : R e ∈ S.labels := mem_image_of_mem _ he
    change S.μ.w e * Real.logb 2 (S.reduce u v w (R e)) = _
    rw [reduce,Real.logb_mul (hw _ hl).ne' (S.answer_pos u v hl).ne']
    change _ = S.μ.w e * (Real.logb 2 (w (R e)) +
      (Real.logb 2 ((S.μ.map g).w (g e)) - Real.logb 2 ((S.μ.map f).w (f e))))
    rw [← Real.logb_div (S.value_pos g he).ne' (S.value_pos f he).ne']
    rfl
  rw [he,S.log_mass,S.log_mass]
  unfold f g charge
  ring

lemma labels_map : S.labels = (S.μ.map R).supp := by
  ext i
  simp only [labels,FinDist.map,μ,FinDist.uniform,mem_image]

lemma prize_bound (hw : ∀ i ∈ S.labels, 0 < w i) :
    H S.μ R + S.value w ≤ Real.logb 2 (∑ i ∈ S.labels, w i) := by
  let ν := S.μ.map R
  let z := ∑ i ∈ S.labels, w i
  have hz : 0 < z := sum_pos hw (S.ne.image R)
  have hw' : ∀ i ∈ ν.supp, 0 < w i := by rw [← S.labels_map];exact hw
  have h : ∑ i ∈ ν.supp, (w i/z) ≤ 1 := by
    rw [← sum_div]
    change (∑ i ∈ (S.μ.map R).supp, w i) / z ≤ 1
    rw [← S.labels_map]
    exact (div_self hz.ne').le
  have hg := gibbs_logb_le_zero (p := ν.w) (q := fun i => w i/z)
    (fun i _ => ν.w_nonneg i) (fun i hi => (div_pos (hw' i hi) hz).le) ν.sum_w h
    (fun i hi _ => div_pos (hw' i hi) hz)
  have he : (∑ i ∈ ν.supp, if ν.w i ≤ 0 then 0 else ν.w i * Real.logb 2
        (w i/z / ν.w i)) =
      ν.expect (fun i => Real.logb 2 (w i)) - ν.expect (fun _ => Real.logb 2 z) +
        entropy ν := by
    unfold FinDist.expect entropy
    rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' : 0 < ν.w i := S.map_pos R hi
    rw [ite_eq_right (not_le.mpr hi'),negMulLog2_of_pos hi',
      Real.logb_div (div_pos (hw' i hi) hz).ne' hi'.ne',Real.logb_div (hw' i hi).ne' hz.ne']
    ring
  rw [he,FinDist.expect_const] at hg
  unfold ν at hg
  rw [FinDist.expect_map] at hg
  change S.value w - Real.logb 2 z + H S.μ R ≤ 0 at hg
  unfold z at hg
  linarith

end Cloud

end Protocol
end
end Erdos52.Sample
end SourcePrizeEntropy

/- Erdos52/ProtocolPotential.lean -/
section SourceProtocolPotential
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! A potential for a deterministic branch of the sampling procedure.
The two marginal penalties pay for the endpoint correlation and the
conditional cost of auxiliary answers. -/

def potential (μ : FinDist Edge) (ε : ℝ) (f : Key) :=
  4*entropy μ - (3+ε)*(H μ X + H μ R) -
    H μ (pair Y (K f)) + (1+ε)*H μ (K f)

namespace Cloud

variable {S : Cloud} {ε : ℝ} {f : Key}

def score (S : Cloud) (ε : ℝ) (f : Key) (w : ℚ → ℝ) :=
  potential S.μ ε f + S.value w

def separates (S : Cloud) (f : Key) := Set.InjOn f (↑S.labels : Set ℚ)

lemma height_nn (S : Cloud) : 0 ≤ S.height := S.ent ▸ entropy_nonneg S.μ

lemma pair_id (h : S.separates f) : entropy S.μ ≤ H S.μ (pair Y (K f)) := by
  have hid : entropy S.μ = H S.μ id := entropy_congr (fun i => (S.μ.map_id_w i).symm)
  rw [hid]
  apply determined
  intro e he e' he' heq
  obtain ⟨hy,hk⟩ := Prod.mk.inj heq
  have hr : R e = R e' := h (mem_image_of_mem _ he) (mem_image_of_mem _ he') hk
  change R e * X e = R e' * X e' at hy
  rw [← hr] at hy
  exact Prod.ext hr (mul_left_cancel₀ (S.pos _ he).1.ne' hy)

lemma terminal (he : 0 ≤ ε) (h : S.separates f) : potential S.μ ε f ≤ H S.μ R := by
  have hp : H S.μ (K f) ≤ H S.μ R := project S.μ _ _ f (fun _ _ => rfl)
  have ht : entropy S.μ ≤ H S.μ R + H S.μ X := entropy_le_add_marginals _
  have hx : 0 ≤ H S.μ X := entropy_nonneg _
  unfold potential
  linarith [S.pair_id h,mul_le_mul_of_nonneg_left hp he,mul_nonneg he hx]

lemma bound_labels (S : Cloud) (u : Finset ℚ) (hu : S.labels ⊆ u) :
    H S.μ R ≤ Real.logb 2 u.card := by
  exact entropy_le_log2_card_of_subset _ (S.labels_map ▸ hu)

lemma zero_value (S : Cloud) : S.value (fun _ => 1) = 0 := by
  simp [value,FinDist.expect]

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceProtocolPotential

/- Erdos52/TraceSuffix.lean -/
section SourceTraceSuffix
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Combining one elementary action with a trace for the remaining
questions. The earlier key needs to determine the starting key only
on the labels retained after selecting auxiliary answers. -/

def after (g : Policy) (r : Row) : Policy := fun h => g (h ++ [r])

def prepend (r : Row) (u : Key) (S : Trace) : Trace where
  row i := Nat.casesOn (motive := fun _ => Row) i r S.row
  key i := Nat.casesOn (motive := fun _ => Key) i u S.key
  len := S.len + 1

def blank (u : Key) (g : Policy) : Trace where
  row := fun _ =>
    let P : Moduli := ⟨{2},by simp [Nat.prime_two],by simp,fun _ => 1,by simp⟩
    ⟨P,(g [] P).val,(g [] P).property⟩
  key _ := u
  len := 0

def close (r : Row) (i b : ℚ) :=
  |padicValRat r.p i - padicValRat r.p b| ≤ 4*(r.width-1)

structure Suffix (S : Trace) (g : Policy) (C : ℝ) (D : Finset ℚ) (u : Key) : Prop where
  follows : Follows g S.row S.len
  start : consistent D u (S.key 0)
  finish : Set.InjOn (S.key S.len) (↑D : Set ℚ)
  step : ∀ l < S.len, ∀ i ∈ D, ∀ b ∈ D, S.key l i = S.key l b →
    close (S.row l) i b → S.key (l+1) i = S.key (l+1) b
  control : ∀ l < S.len, ∀ i ∈ D, ∀ b ∈ D, S.key l i = S.key l b →
    Within (S.row l).P C b i

variable {S : Trace} {g : Policy} {C : ℝ} {D F : Finset ℚ} {u v : Key}

lemma blank_valid (g : Policy) (C : ℝ) (h : Set.InjOn u (↑D : Set ℚ)) :
    Suffix (blank u g) g C D u :=
  ⟨fun _ hl => False.elim (Nat.not_lt_zero _ hl),fun _ _ _ _ he => he,h,
   fun _ hl => False.elim (Nat.not_lt_zero _ hl),fun _ hl => False.elim (Nat.not_lt_zero _ hl)⟩

lemma Suffix.restrict (hs : Suffix S g C F v) (hd : D ⊆ F) (hu : consistent D u v) :
    Suffix S g C D u :=
  ⟨hs.follows,fun i hi b hb he => hs.start i (hd hi) b (hd hb) (hu i hi b hb he),
   fun _ hi _ hb => hs.finish (hd hi) (hd hb),
   fun l hl i hi b hb => hs.step l hl i (hd hi) b (hd hb),
   fun l hl i hi b hb => hs.control l hl i (hd hi) b (hd hb)⟩

lemma history_prepend (r : Row) (u : Key) (S : Trace) (i : ℕ) :
    history (prepend r u S).row (i+1) = history S.row i ++ [r] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [history,ih,history,List.cons_append];rfl

lemma Suffix.prepend_row {r : Row} (hs : Suffix S (after g r) C F v)
    (hp : r.p = (g [] r.P).val) (hd : D ⊆ F)
    (h : ∀ i ∈ D, ∀ b ∈ D, u i = u b → Within r.P C b i ∧ (close r i b → v i = v b)) :
    Suffix (prepend r u S) g C D u := by
  refine ⟨?_,fun _ _ _ _ he => he,fun _ hi _ hb => hs.finish (hd hi) (hd hb),?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact hp
    | succ i =>
      rw [history_prepend]
      exact hs.follows i (Nat.lt_of_succ_lt_succ hi)
  · intro l hl i hi b hb he hc
    cases l with
    | zero => exact hs.start i (hd hi) b (hd hb) ((h i hi b hb he).2 hc)
    | succ l => exact hs.step l (Nat.lt_of_succ_lt_succ hl) i (hd hi) b (hd hb) he hc
  · intro l hl i hi b hb he
    cases l with
    | zero => exact (h i hi b hb he).1
    | succ l => exact hs.control l (Nat.lt_of_succ_lt_succ hl) i (hd hi) b (hd hb) he

lemma Suffix.regular (hs : Suffix S g C D (fun _ => 0)) : S.Regular D C :=
  ⟨fun i hi b hb => hs.start i hi b hb rfl,hs.finish,hs.step,hs.control⟩

end Protocol
end
end Erdos52.Sample
end SourceTraceSuffix

/- Erdos52/LocalProtocol.lean -/
section SourceLocalProtocol
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! A local criterion for constructing a trace. A paid key v is frozen
within each old u class. An unpaid change of key must be justified by
one row, and every such row must decrease the log size by at least δ. -/

namespace Cloud
variable {S V : Cloud} {u v k : Key} {ε C δ : ℝ} {g g' : Policy}

def ties (S : Cloud) (u : Key) :=
  (S.edges ×ˢ S.edges).filter fun p => K u p.1 = K u p.2

def rank (S : Cloud) (u : Key) := S.edges.card^3 + (S.ties u).card

lemma rank_smaller (h : V.edges.card < S.edges.card) (u k : Key) :
    V.rank k < S.rank u := by
  have h1 : (V.ties k).card ≤ V.edges.card^2 := by
    unfold ties
    rw [sq,← card_product]
    exact card_filter_le _ _
  have h2 := Nat.pow_le_pow_left (show V.edges.card+1 ≤ S.edges.card from h) 3
  unfold rank
  nlinarith

inductive Action (S V : Cloud) (δ C : ℝ) (g : Policy) (u v k : Key) : Policy → Prop
  | aux (h : V.height ≤ S.height)
      (hk : ∀ i ∈ V.labels, ∀ b ∈ V.labels, u i = u b → v i = v b → k i = k b) :
      Action S V δ C g u v k g
  | row (r : Row) (hp : r.p = (g [] r.P).val) (h : V.height + δ ≤ S.height)
      (hk : ∀ i ∈ V.labels, ∀ b ∈ V.labels, u i = u b → v i = v b →
        Within r.P C b i ∧ (close r i b → k i = k b)) :
      Action S V δ C g u v k (after g r)

def Wins (S : Cloud) (δ C : ℝ) (g : Policy) (u : Key) (w : ℚ → ℝ) (goal : ℝ) :=
  ∃ (D : Finset ℚ) (T : Trace), D ⊆ S.labels ∧ Suffix T g C D u ∧
    δ*T.len ≤ S.height ∧ (2:ℝ)^goal ≤ ∑ i ∈ D, w i

lemma terminal_win {w : ℚ → ℝ} (he : 0 ≤ ε) (hw : ∀ i ∈ S.labels, 0 < w i)
    (h : S.separates u) : S.Wins δ C g u w (S.score ε u w) := by
  refine ⟨S.labels,blank u g,Subset.refl _,blank_valid g C h,?_,?_⟩
  · simpa [blank] using S.height_nn
  · have hsum : 0 < ∑ i ∈ S.labels, w i := sum_pos hw (S.ne.image R)
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hsum).mp
    exact (add_le_add_left (terminal he h) _).trans (S.prize_bound hw)

lemma pull_win {w : ℚ → ℝ} {goal : ℝ} (hv : V.labels ⊆ S.labels)
    (hw : ∀ i ∈ S.labels, 0 < w i) (ha : Action S V δ C g u v k g')
    (h : V.Wins δ C g' k (V.reduce u v w) goal) : S.Wins δ C g u w goal := by
  obtain ⟨F,T,hf,ht,hcost,hg⟩ := h
  obtain ⟨D,hd,hkey,hw'⟩ := prune u (fun i hi => (hw i (hv (hf hi))).le)
    (V.answer_nn u v) (fun x => V.answer_bound u v x (F.image v))
  have hd' := hd.trans hf
  have hw'' : (2:ℝ)^goal ≤ ∑ i ∈ D, w i := hg.trans hw'
  cases ha with
  | aux h hk =>
    exact ⟨D,T,hd'.trans hv,ht.restrict hd (fun i hi b hb he =>
      hk i (hd' hi) b (hd' hb) he (hkey i hi b hb he)),hcost.trans h,hw''⟩
  | row r hp h hk =>
    refine ⟨D,prepend r u T,hd'.trans hv,ht.prepend_row hp hd (fun i hi b hb he =>
      hk i (hd' hi) b (hd' hb) he (hkey i hi b hb he)),?_,hw''⟩
    simp only [prepend,Nat.cast_add,Nat.cast_one]
    linarith

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceLocalProtocol

/- Erdos52/ProtocolInduction.lean -/
section SourceProtocolInduction
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Strong induction with arbitrary positive prizes. Auxiliary
prescriptions and the selected label set are produced together. -/

namespace Cloud
variable {ε δ C : ℝ}

def Progress (S : Cloud) (ε δ C : ℝ) (u : Key) :=
  ∀ (w : ℚ → ℝ), (∀ i ∈ S.labels, 0 < w i) → ∀ g : Policy,
    ∃ (V : Cloud) (v k : Key) (g' : Policy), V.labels ⊆ S.labels ∧
      V.rank k < S.rank u ∧ Action S V δ C g u v k g' ∧
      S.score ε u w + V.charge u v ≤ V.score ε k w

def LocalStep (ε δ C : ℝ) :=
  ∀ (S : Cloud) (u : Key), ¬S.separates u → S.Progress ε δ C u

theorem win (hl : LocalStep ε δ C) (he : 0 ≤ ε)
    (S : Cloud) (u : Key) (w : ℚ → ℝ) (hw : ∀ i ∈ S.labels, 0 < w i) (g : Policy) :
    S.Wins δ C g u w (S.score ε u w) := by
  generalize hr : S.rank u = m
  induction m using Nat.strong_induction_on generalizing S u w g with
  | h m ih =>
    by_cases hd : S.separates u
    · exact terminal_win he hw hd
    obtain ⟨V,v,k,g',hv,hk,ha,hs⟩ := hl S u hd w hw g
    have hw' : ∀ i ∈ V.labels, 0 < V.reduce u v w i :=
      fun i hi => mul_pos (hw i (hv hi)) (V.answer_pos u v hi)
    have hh := ih (V.rank k) (hk.trans_eq hr) V k _ hw' g' rfl
    apply pull_win hv hw ha
    obtain ⟨D,T,hd',ht,hcost,hgain⟩ := hh
    refine ⟨D,T,hd',ht,hcost,le_trans ?_ hgain⟩
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold score at hs ⊢
    rw [V.value_reduce (fun i hi => hw i (hv hi))]
    linarith

theorem trace_of_local (hl : LocalStep ε δ C) (he : 0 ≤ ε) (S : Cloud) (g : Policy) :
    ∃ (D : Finset ℚ) (T : Trace), D ⊆ S.labels ∧
      (2:ℝ)^(potential S.μ ε (fun _ => 0)) ≤ (D.card:ℝ) ∧
      δ*T.len ≤ S.height ∧ Follows g T.row T.len ∧ T.Regular D C := by
  obtain ⟨D,T,hd,ht,hcost,hc⟩ :=
    win hl he S (fun _ => 0) (fun _ => 1) (fun _ _ => one_pos) g
  refine ⟨D,T,hd,?_,hcost,ht.follows,ht.regular⟩
  simpa only [score,S.zero_value,add_zero,sum_const,nsmul_eq_mul,mul_one] using hc

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceProtocolInduction

/- Erdos52/InitialCloud.lean -/
section SourceInitialCloud
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Use uniform incidences directly. Correlation losses are paid from
their number, with no choice of endpoint and no change of measure. -/

variable {E Z : Finset ℚ} {n J : ℕ} {a θ ε : ℝ}

def links (E Z : Finset ℚ) := (E ×ˢ Z).filter fun e => Y e ∈ Z

lemma link_size (h : ∀ i ∈ E, mulOverlap Z n θ i) :
    (E.card:ℝ)*((n:ℝ)^(-θ)*Z.card) ≤ ((links E Z).card:ℝ) := by
  have he : (links E Z).card = ∑ i ∈ E, ((links E Z).filter fun e => R e = i).card :=
    card_eq_sum_card_fiberwise (f := R) (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
  rw [he,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  have hm := h i hi
  apply hm.2.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun y => (i,y/i))
  · intro y hy
    obtain ⟨hz,hy'⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    change (i,i*x/i) ∈ (links E Z).filter (fun e => R e = i)
    rw [mul_div_cancel_left₀ _ hm.1.ne']
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hx⟩,hz⟩,rfl⟩
  · intro x hx y hy heq
    exact (div_left_inj' hm.1.ne').mp (Prod.mk.inj heq).2

lemma get_cloud (hn : 1 < (n:ℝ)) (hz : Z.Nonempty) (hp : Positive Z)
    (he : E.Nonempty) (h : ∀ i ∈ E, mulOverlap Z n θ i) :
    ∃ S : Cloud, S.labels ⊆ E ∧
      Real.logb 2 E.card + Real.logb 2 Z.card - θ*Real.logb 2 n ≤ S.height ∧
      S.height ≤ Real.logb 2 E.card + Real.logb 2 Z.card ∧
      H S.μ X ≤ Real.logb 2 Z.card ∧ H S.μ Y ≤ Real.logb 2 Z.card := by
  have hn0 : 0 < (n:ℝ) := by linarith
  have he' : 0 < (E.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr he)
  have hz' : 0 < (Z.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hz)
  have hlo := link_size h
  have h0 : 0 < (E.card:ℝ)*((n:ℝ)^(-θ)*Z.card) := by positivity
  let S : Cloud := ⟨links E Z,card_pos.mp (Nat.cast_pos.mp (h0.trans_le hlo)),by
    intro e hmem
    obtain ⟨hi,hx⟩ := mem_product.mp (mem_filter.mp hmem).1
    exact ⟨(h _ hi).1,hp _ hx⟩⟩
  refine ⟨S,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (mem_filter.mp he).1).1
  · have h₁ := Real.logb_le_logb_of_le (b := 2) (by norm_num) h0 hlo
    rw [Real.logb_mul he'.ne' (by positivity),Real.logb_mul (by positivity) hz'.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hn0] at h₁
    change _ ≤ Real.logb 2 (links E Z).card
    linarith
  · have hhi : (S.edges.card:ℝ) ≤ ((E ×ˢ Z).card:ℝ) :=
      Nat.cast_le.mpr (card_filter_le _ _)
    rw [card_product,Nat.cast_mul] at hhi
    rw [← Real.logb_mul he'.ne' hz'.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr S.ne)) hhi
  · apply entropy_le_log2_card_of_subset
    intro x hx
    simp only [FinDist.map,mem_image] at hx
    obtain ⟨e,he,rfl⟩ := hx
    exact (mem_product.mp (mem_filter.mp he).1).2
  · apply entropy_le_log2_card_of_subset
    intro y hy
    simp only [FinDist.map,mem_image] at hy
    obtain ⟨e,he,rfl⟩ := hy
    exact (mem_filter.mp he).2

lemma initial_potential (S : Cloud) (he : S.labels ⊆ E) (hε : 0 ≤ ε)
    (hlo : Real.logb 2 E.card + Real.logb 2 Z.card - θ*Real.logb 2 n ≤ S.height)
    (hx : H S.μ X ≤ Real.logb 2 Z.card) (hy : H S.μ Y ≤ Real.logb 2 Z.card) :
    Real.logb 2 E.card - ε*(Real.logb 2 Z.card + Real.logb 2 E.card) -
      4*θ*Real.logb 2 n ≤ potential S.μ ε (fun _ => 0) := by
  have hK : H S.μ (pair Y (K (fun _ => 0))) = H S.μ Y :=
    pair_recover _ _ _ (fun _ => 0) (fun _ _ => rfl)
  have hnn : 0 ≤ (1+ε)*H S.μ (K (fun _ => 0)) :=
    mul_nonneg (by positivity) (entropy_nonneg _)
  unfold potential
  rw [S.ent,hK]
  linarith [mul_le_mul_of_nonneg_left (add_le_add hx (S.bound_labels E he))
    (by positivity : 0 ≤ 3+ε)]

end Protocol
end
end Erdos52.Sample
end SourceInitialCloud

/- Erdos52/LocalSampling.lean -/
section SourceLocalSampling
/-! The local step has no asymptotic size parameters, support bound,
overlap hypotheses, auxiliary label count or predetermined tests. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Sample Sample.Protocol Congruence

def LocalSampling : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Cloud.LocalStep ε δ C

theorem rows_of_local (hs : LocalSampling) : RowSampling := by
  intro a ha ha' θ _ ht J _hJ
  let ε := a/((J:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) J]
  obtain ⟨δ,C,hδ,hC,hl⟩ := hs ε he he'
  refine ⟨((J:ℝ)+1)/δ,C,by positivity,hC,2,?_⟩
  intro n hn Z E hz hp hsize hlo hhi hmul g
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hne : E.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hlo))
  obtain ⟨S,hsub,hlow,hhigh,hx,hy⟩ := get_cloud hn' hz hp hne hmul
  have hlog := Real.logb_pos (by norm_num : (1:ℝ) < 2) hn'
  have heL := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlo
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn0] at heL
  have heU := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr (card_pos.mpr hne)) (Nat.cast_le.mpr hhi)
  have hzU := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (Nat.cast_pos.mpr (card_pos.mpr hz)) (Nat.cast_le.mpr hsize)
  rw [Nat.cast_pow,Real.logb_pow] at hzU
  have hpot : a*60*Real.logb 2 n ≤ potential S.μ ε (fun _ => 0) := by
    apply le_trans _ (initial_potential S hsub he.le hlow hx hy)
    have hel : ε*((J:ℝ)*Real.logb 2 n+Real.logb 2 n) = a*Real.logb 2 n := by
      unfold ε
      field_simp
    linarith [mul_le_mul_of_nonneg_left (add_le_add hzU heU) he.le,
      mul_le_mul_of_nonneg_right ht hlog.le,mul_pos ha hlog]
  obtain ⟨F,T,hf,hs',ht',hg,hv⟩ := Cloud.trace_of_local hl he.le S g
  refine ⟨F,T,hf.trans hsub,?_,?_,hg,hv⟩
  · apply le_trans _ hs'
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hpot
    rw [show a*60*Real.logb 2 n = Real.logb 2 n * (a*((60:ℕ):ℝ)) by push_cast;ring,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb (by norm_num) (by norm_num) hn0,
      Real.rpow_mul_natCast hn0.le] at hr
    exact hr
  · apply le_of_mul_le_mul_left _ hδ
    rw [← mul_assoc,mul_div_cancel₀ _ hδ.ne']
    exact ht'.trans (hhigh.trans (by linarith))

theorem integer_sum_product_of_local_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : LocalSampling) : IntegerSumProduct :=
  integer_sum_product_of_rows_and_geometry gp hl (rows_of_local hs)

end Erdos52
end SourceLocalSampling

/- Erdos52/ObservationEntropy.lean -/
section SourceObservationEntropy
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Entropy bookkeeping for local moves. All quantities are functions
of observables on the same finite distribution. -/

variable {Ω A B D G : Type}

def uncertainty (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) :=
  H μ (pair X Y) - H μ Y

def information (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) :=
  H μ X - uncertainty μ X Y

def mirrors (μ : FinDist Ω) (X : Ω → A) (Y : Ω → B) :=
  ∀ e ∈ μ.supp, ∀ b ∈ μ.supp, X e = X b ↔ Y e = Y b

lemma same_H {μ : FinDist Ω} {f : Ω → A} {g : Ω → B} (h : mirrors μ f g) :
    H μ f = H μ g :=
  le_antisymm (determined μ _ _ fun i hi b hb => (h i hi b hb).mpr)
    (determined μ _ _ fun i hi b hb => (h i hi b hb).mp)

lemma flip_H (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) :
    H μ (pair f g) = H μ (pair g f) := by
  apply same_H
  intro i _ b _
  simp only [pair,Prod.mk.injEq,and_comm]

lemma uncertainty_nn (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) :
    0 ≤ uncertainty μ f g := by
  rw [uncertainty,flip_H]
  exact sub_nonneg.mpr (pair_left μ _ _)

lemma uncertainty_le (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) :
    uncertainty μ f g ≤ H μ f := by
  rw [uncertainty,← mean]
  exact mean_le _ _ _

lemma info_nn (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) :
    0 ≤ information μ f g := sub_nonneg.mpr (uncertainty_le μ f g)

lemma info_flip (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) :
    information μ f g = information μ g f := by
  unfold information uncertainty
  rw [flip_H μ f g]
  ring

lemma uncertainty_mono (μ : FinDist Ω) (f : Ω → A) (g : Ω → B) (h : Ω → D)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, g i = g j → h i = h j) :
    uncertainty μ f g ≤ uncertainty μ f h := by
  obtain ⟨e,_⟩ := μ.supp_nonempty
  let u := fun b => if hh : ∃ i ∈ μ.supp, g i = b then h hh.choose else h e
  have he (i : Ω) (hi : i ∈ μ.supp) : u (g i) = h i := by
    have hh : ∃ j ∈ μ.supp, g j = g i := ⟨i,hi,rfl⟩
    rw [show u (g i) = h hh.choose by simp [u,hh]]
    exact hp _ hh.choose_spec.1 _ hi hh.choose_spec.2
  have ht := condEntropy_le_of_map_snd (μ.map (pair f g)) u
  simp only [condEntropy,entropy_map_comp] at ht
  change uncertainty μ f g ≤ uncertainty μ f (u ∘ g) at ht
  apply ht.trans_eq
  unfold uncertainty
  rw [congr_H μ (u ∘ g) h he,
    congr_H μ (pair f (u ∘ g)) (pair f h) (fun i hi => Prod.ext rfl (he i hi))]

lemma uncertain_zero (μ : FinDist Ω) (f : Ω → A) (g : Ω → B)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, g i = g j → f i = f j) :
    uncertainty μ f g = 0 := by
  apply le_antisymm _ (uncertainty_nn _ _ _)
  exact sub_nonpos.mpr (determined μ _ _ (fun i hi j hj he =>
    Prod.ext (hp i hi j hj he) he))

def refineKey [Encodable A] (u : Key) (f : ℚ → A) : Key :=
  fun r => Nat.pair (u r) (Encodable.encode (f r))

lemma refine_iff [Encodable A] (u : Key) (f : ℚ → A) (i b : ℚ) :
    refineKey u f i = refineKey u f b ↔ u i = u b ∧ f i = f b := by
  rw [refineKey,refineKey,Nat.pair_eq_pair,Encodable.encode_injective.eq_iff]

end Protocol
end
end Erdos52.Sample
end SourceObservationEntropy

/- Erdos52/CloudSlices.lean -/
section SourceCloudSlices
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Conditioning uniform edges on an observable gives a uniform
edge set. Endpoints of every resulting incidence remain positive. -/

lemma law_ext {Ω : Type} {μ ν : FinDist Ω} (hs : μ.supp = ν.supp) (hw : μ.w = ν.w) :
    μ = ν := by
  cases μ
  cases ν
  congr
lemma expect_given {Ω A : Type} (μ : FinDist Ω) (B : Ω → A) (f : Ω → ℝ)
    (hp : ∀ b ∈ (μ.map B).supp, 0 < (μ.map B).w b) :
    (μ.map B).expect (fun b => (given μ B b).expect f) = μ.expect f := by
  unfold FinDist.expect
  conv_rhs => rw [← sum_fiberwise_of_maps_to
    (fun i hi => show B i ∈ μ.supp.image B from mem_image_of_mem _ hi) _]
  apply sum_congr rfl
  intro b hb
  have hb' := hp b hb
  dsimp only
  rw [given,dite_eq_left hb',mul_sum]
  apply sum_congr rfl
  intro i hi
  have he := (mem_filter.mp hi).2
  dsimp only [FinDist.cond]
  rw [ite_eq_left he,← mul_assoc]
  exact congrArg (· * f i) (mul_div_cancel₀ _ hb'.ne')

namespace Cloud
variable {A : Type} (S : Cloud) (B : Edge → A)

def slice (b : A) : Cloud :=
  if h : (S.edges.filter fun e => B e = b).Nonempty then
    ⟨_,h,fun e he => S.pos e (mem_filter.mp he).1⟩
  else S

lemma slice_edges {b : A} (hb : b ∈ (S.μ.map B).supp) :
    (S.slice B b).edges = S.edges.filter (fun e => B e = b) := by
  have he : (S.edges.filter fun e => B e = b).Nonempty := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    exact ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
  rw [slice,dite_eq_left he]

lemma slice_sub {b : A} (hb : b ∈ (S.μ.map B).supp) :
    (S.slice B b).edges ⊆ S.edges := by rw [slice_edges S B hb]; exact filter_subset _ _

lemma slice_prob {b : A} (hb : b ∈ (S.μ.map B).supp) :
    (S.μ.map B).w b = ((S.slice B b).edges.card:ℝ) / S.edges.card := by
  rw [slice_edges S B hb,div_eq_mul_inv,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro e he
  exact ite_eq_left (mem_filter.mp he).1

lemma law_slice {b : A} (hb : b ∈ (S.μ.map B).supp) :
    (S.slice B b).μ = given S.μ B b := by
  have hp := S.map_pos B hb
  rw [given,dite_eq_left hp]
  have hn : (0:ℝ) < S.edges.card := Nat.cast_pos.mpr (card_pos.mpr S.ne)
  have hn' : (0:ℝ) < (S.slice B b).edges.card :=
    Nat.cast_pos.mpr (card_pos.mpr (S.slice B b).ne)
  have hh := S.slice_edges B hb
  have hq : S.μ.prob (fun e => B e = b) = ((S.slice B b).edges.card:ℝ) / S.edges.card :=
    S.slice_prob B hb
  have hw : (S.slice B b).μ.w = (S.μ.cond (fun e => B e = b) hp).w := by
    funext e
    dsimp only [FinDist.cond]
    rw [hq]
    conv_lhs => dsimp only [μ,FinDist.uniform]
    by_cases he : e ∈ (S.slice B b).edges
    · simp only [he,ite_true]
      rw [hh] at he
      obtain ⟨he,hbe⟩ := mem_filter.mp he
      rw [ite_eq_left hbe,show S.μ.w e = (S.edges.card:ℝ)⁻¹ by simp [μ,FinDist.uniform,he]]
      field_simp
    · simp only [he,ite_false]
      rw [hh] at he
      split
      · next heq =>
        have hnmem : e ∉ S.edges := fun h => he (mem_filter.mpr ⟨h,heq⟩)
        rw [S.μ.w_zero_of_not_mem _ hnmem,zero_div]
      · rfl
  exact law_ext hh hw

lemma average_value (w : ℚ → ℝ) :
    (S.μ.map B).expect (fun b => (S.slice B b).value w) = S.value w := by
  refine Eq.trans ?_ (expect_given S.μ B (fun e => Real.logb 2 (w (R e))) (fun _ h => S.map_pos B h))
  apply sum_congr rfl
  intro b hb
  dsimp only
  rw [value,S.law_slice B hb]

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceCloudSlices

/- Erdos52/EndpointGain.lean -/
section SourceEndpointGain
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Splitting on an arbitrary function of X. The lower bound keeps
twice the information with the label, including rare answers. -/

namespace Cloud

variable {A D : Type} (S : Cloud) (B : Edge → A)

lemma average_H (f : Edge → D) :
    (S.μ.map B).expect (fun b => H (S.slice B b).μ f) =
      H S.μ f - information S.μ B f := by
  rw [info_flip,information,sub_sub_cancel,uncertainty,← mean]
  apply sum_congr rfl
  intro b hb
  dsimp only
  rw [S.law_slice B hb]

lemma average_entropy :
    (S.μ.map B).expect (fun b => entropy (S.slice B b).μ) =
      entropy S.μ - H S.μ B := by
  have hid (V : Cloud) : entropy V.μ = H V.μ id :=
    entropy_congr fun i => (V.μ.map_id_w i).symm
  simp only [hid]
  rw [average_H,information,uncertain_zero S.μ B id (fun _ _ _ _ he => congrArg B he),sub_zero]

lemma average_X (h : ∀ e ∈ S.edges, ∀ e' ∈ S.edges, X e = X e' → B e = B e') :
    (S.μ.map B).expect (fun b => H (S.slice B b).μ X) = H S.μ X - H S.μ B := by
  rw [average_H,information,uncertain_zero _ _ _ h,sub_zero]

lemma label_info (u : Key) : information S.μ B (K u) ≤ information S.μ B R :=
  sub_le_sub_left (uncertainty_mono S.μ B R (K u)
    (fun _ _ _ _ he => congrArg u he)) _

lemma average_gain {ε : ℝ} (he : 0 ≤ ε) (u : Key) (w : ℚ → ℝ)
    (h : ∀ e ∈ S.edges, ∀ e' ∈ S.edges, X e = X e' → B e = B e') :
    S.score ε u w + (ε*H S.μ B + 2*information S.μ B R -
      uncertainty S.μ B (pair Y (K u))) ≤
      (S.μ.map B).expect (fun b => (S.slice B b).score ε u w) := by
  unfold score potential
  rw [FinDist.expect_add,S.average_value,FinDist.expect_add,expect_sub,expect_sub,
    FinDist.expect_const_mul,FinDist.expect_const_mul,FinDist.expect_const_mul,
    FinDist.expect_add,S.average_X B h,S.average_entropy,
    S.average_H B R,S.average_H B (pair Y (K u)),S.average_H B (K u)]
  have h1 := mul_le_mul_of_nonneg_left (S.label_info B u) (by positivity : 0 ≤ 1+ε)
  rw [show information S.μ B (pair Y (K u)) =
    H S.μ B - uncertainty S.μ B (pair Y (K u)) from rfl]
  linarith

lemma pick {y : ℝ} {f : A → ℝ} (h : y ≤ (S.μ.map B).expect f) :
    ∃ b ∈ (S.μ.map B).supp, y ≤ f b := by
  rw [← (S.μ.map B).expect_const y] at h
  obtain ⟨b,hb,hle⟩ := exists_le_of_sum_le (S.μ.map B).supp_nonempty h
  exact ⟨b,hb,le_of_mul_le_mul_left hle (S.map_pos B hb)⟩

lemma slice_smaller (h : ∃ i ∈ S.edges, ∃ j ∈ S.edges, B i ≠ B j)
    {b : A} (hb : b ∈ (S.μ.map B).supp) :
    (S.slice B b).edges.card < S.edges.card := by
  apply card_lt_card
  rw [ssubset_iff_of_subset (S.slice_sub B hb),slice_edges S B hb]
  obtain ⟨i,hi,j,hj,hne⟩ := h
  by_cases h' : B i = b
  · exact ⟨j,hj,fun h => hne (h'.trans (mem_filter.mp h).2.symm)⟩
  · exact ⟨i,hi,fun h => h' (mem_filter.mp h).2⟩

theorem endpoint {ε δ C : ℝ} (he : 0 ≤ ε) (u : Key)
    (h : ∀ i ∈ S.edges, ∀ j ∈ S.edges, X i = X j → B i = B j)
    (hn : ∃ i ∈ S.edges, ∃ j ∈ S.edges, B i ≠ B j)
    (hc : uncertainty S.μ B (pair Y (K u)) ≤ ε*H S.μ B + 2*information S.μ B R) :
    S.Progress ε δ C u := by
  intro w _ g
  have ha := S.average_gain B he u w h
  obtain ⟨b,hb,hb'⟩ := S.pick B ((le_add_of_nonneg_right (sub_nonneg.mpr hc)).trans ha)
  have hs := S.slice_smaller B hn hb
  have hcost : (S.slice B b).charge u u = 0 := by
    rw [charge,pair_recover _ (K u) (K u) id (fun _ _ => rfl),sub_self]
  refine ⟨S.slice B b,u,u,g,image_mono _ (S.slice_sub B hb),
    rank_smaller hs _ _,Action.aux ?_ (fun _ _ _ _ he _ => he),by simpa only [hcost,add_zero] using hb'⟩
  exact Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (card_pos.mpr (S.slice B b).ne)) (Nat.cast_le.mpr hs.le)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceEndpointGain

/- Erdos52/LabelQuestion.lean -/
section SourceLabelQuestion
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! An auxiliary question predicted from the second endpoint is a
profitable refinement. The rank falls even for a highly biased bit. -/

namespace Cloud
variable {S : Cloud} {ε δ C : ℝ} {u : Key} {A : Type} [Encodable A] {f : ℚ → A}

def distinguishes (S : Cloud) (u : Key) (f : ℚ → A) :=
  ∃ i ∈ S.labels, ∃ j ∈ S.labels, u i = u j ∧ f i ≠ f j

lemma rank_refine (h : S.distinguishes u f) : S.rank (refineKey u f) < S.rank u := by
  have hs : S.ties (refineKey u f) ⊆ S.ties u := by
    intro p hp
    obtain ⟨ht,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ht,((refine_iff u f _ _).mp hp).1⟩
  apply Nat.add_lt_add_left
  apply card_lt_card
  rw [ssubset_iff_of_subset hs]
  obtain ⟨i,hi,j,hj,he,hn⟩ := h
  obtain ⟨e,he',rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact ⟨(e,b),mem_filter.mpr ⟨mem_product.mpr ⟨he',hb⟩,he⟩,
    fun h => hn ((refine_iff u f _ _).mp (mem_filter.mp h).2).2⟩

lemma refine_gain (S : Cloud) (u : Key) (f : ℚ → A) :
    H S.μ (K (refineKey u f)) =
      H S.μ (pair (f ∘ R) (K u)) := by
  apply same_H
  intro e _ b _
  simp only [K,refine_iff,pair,Prod.mk.injEq,Function.comp_apply,R,and_comm]

lemma refine_cost (S : Cloud) (u : Key) (f : ℚ → A) :
    H S.μ (pair Y (K (refineKey u f))) =
      H S.μ (pair (f ∘ R) (pair Y (K u))) := by
  apply same_H
  intro e _ b _
  simp only [K,refine_iff,pair,Prod.mk.injEq,Function.comp_apply,R]
  tauto

lemma charge_refine (S : Cloud) (u : Key) (f : ℚ → A) :
    S.charge u (refineKey u f) = uncertainty S.μ (f ∘ R) (K u) := by
  unfold charge uncertainty
  congr 1
  apply same_H
  intro e _ b _
  simp only [K,refine_iff,pair,Prod.mk.injEq,Function.comp_apply,R]
  tauto

theorem auxiliary (h : S.distinguishes u f)
    (hp : uncertainty S.μ (f ∘ R) (pair Y (K u)) ≤ ε * uncertainty S.μ (f ∘ R) (K u)) :
    S.Progress ε δ C u := by
  intro w _ g
  refine ⟨S,refineKey u f,refineKey u f,g,Subset.refl _,rank_refine h,
    Action.aux le_rfl (fun _ _ _ _ _ h => h),?_⟩
  rw [charge_refine]
  unfold score potential uncertainty at *
  rw [refine_gain,refine_cost]
  linarith

lemma constant_endpoint (he : 0 ≤ ε) (h : ¬S.separates u)
    (hx : ∀ i ∈ S.edges, ∀ j ∈ S.edges, K u i = K u j → X i = X j) :
    S.Progress ε δ C u := by
  have hd : S.distinguishes u (id : ℚ → ℚ) := by
    by_contra h'
    apply h
    exact fun i hi j hj he => by_contra fun hij => h' ⟨i,hi,j,hj,he,hij⟩
  apply auxiliary hd
  apply le_trans _ (mul_nonneg he (uncertainty_nn _ _ _))
  apply le_of_eq
  apply uncertain_zero
  intro i hi j hj heq
  obtain ⟨hy,hk⟩ := Prod.mk.inj heq
  change R i * X i = R j * X j at hy
  rw [← hx i hi j hj hk] at hy
  exact mul_right_cancel₀ (S.pos _ hi).2.ne' hy

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceLabelQuestion

/- Erdos52/ChargeBounds.lean -/
section SourceChargeBounds
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! A refinement into exact answers may be paid, while the response
recorded in the trace is free. Conditional entropy bounds the charge
on average even if the new endpoint cell is fixed first. -/

namespace Cloud
variable {S : Cloud} {u v k : Key} {ε : ℝ} {A : Type}

lemma charge_eq (h : consistent S.labels v u) :
    S.charge u v = H S.μ (K v) - H S.μ (K u) := by
  unfold charge
  congr 1
  apply same_H
  intro i hi j hj
  simp only [pair,Prod.mk.injEq]
  exact ⟨And.right,fun he => ⟨h _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) he,he⟩⟩

lemma charge_as_uncertainty (S : Cloud) (u v : Key) :
    S.charge u v = uncertainty S.μ (K v) (K u) := by
  rw [charge,uncertainty,flip_H]

lemma more_info (h : consistent S.labels v u) :
    H S.μ (pair Y (K v)) - H S.μ (pair Y (K u)) =
      uncertainty S.μ (K v) (pair Y (K u)) := by
  unfold uncertainty
  congr 1
  apply same_H
  intro i hi j hj
  simp only [pair,Prod.mk.injEq]
  exact ⟨fun ⟨hy,hv⟩ => ⟨hv,hy,h _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) hv⟩,
    fun ⟨hv,hy,_⟩ => ⟨hy,hv⟩⟩

lemma answer_gain (h : consistent S.labels v u) (ε : ℝ) (w : ℚ → ℝ) :
    S.score ε v w - S.score ε u w =
    (1+ε)*S.charge u v - uncertainty S.μ (K v) (pair Y (K u)) := by
  rw [charge_eq h,← more_info h]
  unfold score potential
  ring

lemma free_gain (h : consistent S.labels k v) (he : 0 ≤ ε) (w : ℚ → ℝ) :
    S.score ε v w ≤ S.score ε k w := by
  have hm := uncertainty_mono S.μ (K k) (pair Y (K v)) (K v)
    (fun _ _ _ _ h => (Prod.mk.inj h).2)
  apply sub_nonneg.mp
  rw [answer_gain h,charge_as_uncertainty]
  linarith [mul_nonneg he (uncertainty_nn S.μ (K k) (K v))]

lemma average_charge (S : Cloud) (B : Edge → A) (u v : Key) :
    (S.μ.map B).expect (fun b => (S.slice B b).charge u v) ≤ S.charge u v := by
  simp only [charge]
  rw [expect_sub,average_H,average_H]
  have hm := uncertainty_mono S.μ B (pair (K u) (K v)) (K u)
    (fun _ _ _ _ h => (Prod.mk.inj h).1)
  unfold information
  linarith

def net (S : Cloud) (ε : ℝ) (u v k : Key) (B : Edge → A) :=
  ε*S.charge u v - uncertainty S.μ (K v) (pair Y (K u)) +
    (ε*H S.μ B + 2*information S.μ B R - uncertainty S.μ B (pair Y (K k)))

lemma average_net (hu : consistent S.labels v u) (hv : consistent S.labels k v)
    (he : 0 ≤ ε) (B : Edge → A) (hb : ∀ i ∈ S.edges, ∀ j ∈ S.edges, X i = X j → B i = B j)
    (w : ℚ → ℝ) : S.score ε u w + S.net ε u v k B ≤
      (S.μ.map B).expect (fun b => (S.slice B b).score ε k w - (S.slice B b).charge u v) := by
  rw [expect_sub]
  unfold net
  linarith [S.average_gain B he k w hb,S.average_charge B u v,
    answer_gain hu ε w,free_gain hv he w]

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceChargeBounds

/- Erdos52/GuardedRows.lean -/
section SourceGuardedRows
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! A row may be used only after a preliminary yes/no question.
The gain on the successful branch pays for the information cost of
that question on both branches. -/

namespace Cloud
variable {S V : Cloud} {u v k : Key} {δ C ε : ℝ} {r : Row}
    {w : ℚ → ℝ} {g : Policy} {A : Type} {B : Edge → A}

def Stuck (S : Cloud) (ε δ C : ℝ) (u : Key) (w : ℚ → ℝ) (g : Policy) :=
  ∀ (V : Cloud) (v k : Key) (g' : Policy), V.labels ⊆ S.labels →
    V.rank k < S.rank u → Action S V δ C g u v k g' →
    V.score ε k w - V.charge u v < S.score ε u w

lemma progress_of_no_stuck
    (h : ∀ w : ℚ → ℝ, (∀ i ∈ S.labels, 0 < w i) → ∀ g, ¬ S.Stuck ε δ C u w g) :
    S.Progress ε δ C u := by
  intro w hw g
  have he := h w hw g
  unfold Stuck at he
  push Not at he
  obtain ⟨V,v,k,g',hl,hr,ha,hg⟩ := he
  exact ⟨V,v,k,g',hl,hr,ha,le_sub_iff_add_le.mp hg⟩

lemma smaller_of_drop (hd : 0 < δ) (hh : V.height + δ ≤ S.height) :
    V.edges.card < S.edges.card := by
  by_contra! h
  have h' : S.height ≤ V.height := Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (card_pos.mpr S.ne)) (Nat.cast_le.mpr h)
  linarith

structure Eligible (V : Cloud) (δ C : ℝ) (u v k : Key) (r : Row) (B : Edge → A) : Prop where
  paid : consistent V.labels v u
  response : consistent V.labels k v
  depends : ∀ i ∈ V.edges, ∀ j ∈ V.edges, X i = X j → B i = B j
  drops : ∀ b ∈ (V.μ.map B).supp, (V.slice B b).height + δ ≤ V.height
  geometry : ∀ i ∈ V.labels, ∀ j ∈ V.labels, v i = v j →
    Within r.P C j i ∧ (close r i j → k i = k j)

lemma height_le (h : V.edges ⊆ S.edges) : V.height ≤ S.height :=
  Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (card_pos.mpr V.ne))
    (Nat.cast_le.mpr (card_le_card h))

lemma row_fails (hs : S.Stuck ε δ C u w g) (he : 0 ≤ ε) (hd : 0 < δ)
    (hv : V.edges ⊆ S.edges) (hr : r.p = (g [] r.P).val) (h : V.Eligible δ C u v k r B) :
    V.score ε u w + V.net ε u v k B < S.score ε u w := by
  obtain ⟨b,hb,hb'⟩ := V.pick B (average_net h.paid h.response he B h.depends w)
  have hle := (h.drops b hb).trans (height_le hv)
  have hsub : (V.slice B b).labels ⊆ V.labels := image_mono _ (V.slice_sub B hb)
  exact hb'.trans_lt (hs _ v k _ (hsub.trans (image_mono _ hv))
    (rank_smaller (smaller_of_drop hd hle) u k)
    (Action.row r hr hle (fun i hi j hj _ => h.geometry i (hsub hi) j (hsub hj))))

lemma free_fails (hs : S.Stuck ε δ C u w g) (h : V.edges ⊆ S.edges)
    (hne : V.edges.card < S.edges.card) : V.score ε u w < S.score ε u w := by
  have hz : V.charge u u = 0 := by
    rw [charge,pair_recover V.μ (K u) (K u) id (fun _ _ => rfl),sub_self]
  simpa only [hz,sub_zero] using hs V u u g (image_mono _ h) (rank_smaller hne _ _)
    (Action.aux (height_le h) (fun _ _ _ _ h _ => h))

lemma lost_guard (hs : S.Stuck ε δ C u w g) (he : 0 ≤ ε)
    (G : Edge → Bool) (hg : ∀ i ∈ S.edges, ∀ j ∈ S.edges, X i = X j → G i = G j)
    (hb : true ∈ (S.μ.map G).supp) :
    (S.μ.map G).w true * (S.score ε u w - (S.slice G true).score ε u w) ≤ H S.μ G := by
  let f := fun b => S.score ε u w - (S.slice G b).score ε u w
  have h : (S.μ.map G).expect f ≤ H S.μ G := by
    unfold f
    rw [expect_sub,FinDist.expect_const]
    linarith [S.average_gain G he u w hg,uncertainty_le S.μ G (pair Y (K u)),
      info_nn S.μ G R,mul_nonneg he (show 0 ≤ H S.μ G from entropy_nonneg _)]
  apply le_trans _ h
  apply single_le_sum (f := fun b => (S.μ.map G).w b * f b) _ hb
  intro b hb'
  apply mul_nonneg ((S.μ.map G).w_nonneg b)
  apply sub_nonneg.mpr
  by_cases hn : ∃ i ∈ S.edges, ∃ j ∈ S.edges, G i ≠ G j
  · exact (free_fails hs (S.slice_sub G hb') (S.slice_smaller G hn hb')).le
  · have heq : S.slice G b = S := by
      have hx := S.slice_edges G hb'
      simp only [FinDist.map,mem_image] at hb'
      obtain ⟨e,he,rfl⟩ := hb'
      have hh : (S.slice G (G e)).edges = S.edges := by
        rw [hx]
        simp only [filter_eq_self]
        exact fun i hi => by_contra fun h => hn ⟨i,hi,e,he,h⟩
      exact (by
        generalize S.slice G (G e) = V at hh ⊢
        cases S
        cases V
        congr)
    exact le_of_eq (congrArg (fun V : Cloud => V.score ε u w) heq)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceGuardedRows

/- Erdos52/StableQuestions.lean -/
section SourceStableQuestions
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Only states where every single bit is sufficiently hard to predict
need the construction of a new row. The resulting sufficient condition
contains no prize, recursive call or sampling policy. -/

namespace Cloud
variable {S : Cloud} {u : Key} {ε δ C : ℝ}

structure Stable (S : Cloud) (ε : ℝ) (u : Key) : Prop where
  label : ∀ f : ℚ → Bool,
    ε*uncertainty S.μ (f ∘ R) (K u) ≤ uncertainty S.μ (f ∘ R) (pair Y (K u))
  endpoint : ∀ b : ℚ → Bool, ε*H S.μ (b ∘ X) + 2*information S.μ (b ∘ X) R ≤
    uncertainty S.μ (b ∘ X) (pair Y (K u))

lemma stable_of_no_progress (he : 0 ≤ ε) (h : ¬S.Progress ε δ C u) :
    S.Stable ε u := by
  constructor
  · intro f
    by_cases hd : S.distinguishes u f
    · exact le_of_not_gt (fun hp => h (auxiliary hd hp.le))
    · have hz : uncertainty S.μ (f ∘ R) (K u) = 0 := by
        apply uncertain_zero
        intro i hi j hj he
        exact by_contra (fun hn => hd ⟨_,mem_image_of_mem _ hi,_,mem_image_of_mem _ hj,he,hn⟩)
      rw [hz,mul_zero]
      exact uncertainty_nn _ _ _
  · intro b
    let B := b ∘ X
    by_cases hn : ∃ i ∈ S.edges, ∃ j ∈ S.edges, B i ≠ B j
    · exact le_of_not_gt (fun hp => h (S.endpoint B he u
        (fun _ _ _ _ he => congrArg b he) hn hp.le))
    · have hc (i : Edge) (hi : i ∈ S.edges) (j : Edge) (hj : j ∈ S.edges) :
          b (X i) = b (X j) := by_contra fun h => hn ⟨i,hi,j,hj,h⟩
      obtain ⟨e,he₀⟩ := S.ne
      have hz : H S.μ (b ∘ X) ≤ 0 := by
        have hs : (S.μ.map (b ∘ X)).supp ⊆ {b (X e)} := by
          intro x hx
          simp only [FinDist.map,mem_image] at hx
          obtain ⟨i,hi,rfl⟩ := hx
          exact mem_singleton.mpr (hc _ hi _ he₀)
        simpa only [H,card_singleton,Nat.cast_one,Real.logb_one] using
          entropy_le_log2_card_of_subset _ hs
      unfold information
      linarith [mul_nonpos_of_nonneg_of_nonpos he hz,uncertainty_nn S.μ (b ∘ X) R,
        uncertainty_nn S.μ (b ∘ X) (pair Y (K u))]

def GoodRow (S : Cloud) (ε δ C : ℝ) (u : Key) :=
  ∃ (P : Moduli) (G : Edge → Bool),
    (∀ i ∈ S.edges, ∀ j ∈ S.edges, X i = X j → G i = G j) ∧
    true ∈ (S.μ.map G).supp ∧ ∀ p, ∀ hp : p ∈ P.places,
    ∃ (v k : Key) (B : Edge → ℕ),
      (S.slice G true).Eligible δ C u v k ⟨P,p,hp⟩ B ∧
      H S.μ G ≤ (S.μ.map G).w true * (S.slice G true).net ε u v k B

theorem progress_of_row (he : 0 ≤ ε) (hd : 0 < δ) (h : S.GoodRow ε δ C u) :
    S.Progress ε δ C u := by
  obtain ⟨P,G,hg,hb,ht⟩ := h
  apply progress_of_no_stuck
  intro w _ g hs
  let z := g [] P
  obtain ⟨v,k,B,hv,hn⟩ := ht z.val z.property
  have hbad := row_fails hs he hd (S.slice_sub G hb) rfl hv
  have hsmall := lost_guard hs he G hg hb
  have hgt := mul_lt_mul_of_pos_left
    (show (S.slice G true).net ε u v k B <
       S.score ε u w - (S.slice G true).score ε u w by linarith)
    (S.map_pos G hb)
  linarith

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceStableQuestions

/- Erdos52/StableSampling.lean -/
section SourceStableSampling
/-! A sufficient purely local requirement. The two bit inequalities
refer to actual finite laws on rational incidences. -/

namespace Erdos52
open Sample.Protocol Congruence

def StableSampling : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (S : Cloud) (u : Key), S.Stable ε u →
    (∃ i ∈ S.edges, ∃ j ∈ S.edges, K u i = K u j ∧ X i ≠ X j) →
    S.GoodRow ε δ C u

theorem local_of_stable (hs : StableSampling) : LocalSampling := by
  intro ε he he'
  obtain ⟨δ,C,hd,hC,h⟩ := hs ε he he'
  refine ⟨δ,C,hd,hC,?_⟩
  intro S u hu
  by_contra hn
  have hst := Cloud.stable_of_no_progress he.le hn
  have hx : ∃ i ∈ S.edges, ∃ j ∈ S.edges, K u i = K u j ∧ X i ≠ X j := by
    by_contra! hh
    exact hn (Cloud.constant_endpoint he.le hu hh)
  exact hn (Cloud.progress_of_row he.le hd (h S u hst hx))

theorem integer_sum_product_of_stable_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : StableSampling) : IntegerSumProduct :=
  integer_sum_product_of_local_and_geometry gp hl (local_of_stable hs)

end Erdos52
end SourceStableSampling

/- Erdos52/BooleanMetrics.lean -/
section SourceBooleanMetrics
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Finite mixtures of cuts. Xor of two independently chosen bits makes
their disagreement probabilities compose by a bilinear formula. -/

abbrev Dist (A : Type) := A → A → ℝ

def cut (f : A → Bool) : Dist A := fun i j => if f i = f j then 0 else 1

def blend (s : ℝ) (d e : Dist A) : Dist A :=
  fun i j => s*d i j + (1-s)*e i j

inductive Mixture : Dist A → Prop
  | pure (f : A → Bool) : Mixture (cut f)
  | mix {s : ℝ} {d e : Dist A} : 0 ≤ s → s ≤ 1 → Mixture d → Mixture e →
      Mixture (blend s d e)

def compose (d e : Dist A) : Dist A :=
  fun i j => d i j + e i j - 2*d i j*e i j

lemma pure_compose (f g : A → Bool) :
    compose (cut f) (cut g) = cut (fun i => xor (f i) (g i)) := by
  funext i j
  have h (a b c d : Bool) :
      (if a=b then (0:ℝ) else 1) + (if c=d then 0 else 1) -
        2*(if a=b then 0 else 1)*(if c=d then 0 else 1) =
        (if xor a c = xor b d then 0 else 1) := by
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num
  exact h (f i) (f j) (g i) (g j)

lemma Mixture.with_pure {d : Dist A} (hd : Mixture d) (g : A → Bool) :
    Mixture (compose d (cut g)) := by
  induction hd with
  | pure f => rw [pure_compose];exact .pure _
  | @mix s d e hs hs' _ _ ih ih' =>
    rw [show compose (blend s d e) (cut g) =
        blend s (compose d (cut g)) (compose e (cut g)) by
      funext i j
      unfold compose blend
      ring]
    exact .mix hs hs' ih ih'

lemma Mixture.add {d e : Dist A} (hd : Mixture d) (he : Mixture e) :
    Mixture (compose d e) := by
  induction he with
  | pure g => exact hd.with_pure g
  | @mix s e f hs hs' _ _ ih ih' =>
    rw [show compose d (blend s e f) =
        blend s (compose d e) (compose d f) by
      funext i j
      unfold compose blend
      ring]
    exact .mix hs hs' ih ih'

def squash (x : ℝ) := (1-Real.exp (-x))/2
def soften (d : Dist A) : Dist A := fun i j => squash (d i j)

lemma squash_zero : squash 0 = 0 := by simp [squash]
lemma squash_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ squash x := by
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  unfold squash
  linarith

lemma squash_half (x : ℝ) : squash x ≤ 1/2 := by
  unfold squash
  linarith [Real.exp_pos (-x)]

lemma squash_upper (x : ℝ) : squash x ≤ x/2 := by
  unfold squash
  linarith [Real.add_one_le_exp (-x)]

lemma squash_far {x : ℝ} (hx : 1 ≤ x) : 1/4 ≤ squash x := by
  have he : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  unfold squash
  rw [Real.exp_neg]
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) he
  rw [one_div] at hi
  linarith

lemma soften_add {d e : Dist A} (hd : Mixture (soften d)) (he : Mixture (soften e)) :
    Mixture (soften (fun i j => d i j + e i j)) := by
  rw [show soften (fun i j => d i j + e i j) = compose (soften d) (soften e) by
    funext i j
    unfold soften squash compose
    rw [neg_add,Real.exp_add]
    ring]
  exact hd.add he

lemma mix_zero : Mixture (fun _ _ : A => (0:ℝ)) := by
  have he : (fun _ _ : A => (0:ℝ)) = cut (fun _ => true) := by funext i j;simp [cut]
  rw [he]
  exact .pure _

lemma single {w : ℝ} (hw : 0 ≤ w) (f : A → Bool) :
    Mixture (soften (fun i j => w*cut f i j)) := by
  have he : soften (fun i j => w*cut f i j) =
      blend (squash w) (cut f) (fun _ _ => 0) := by
    funext i j
    by_cases h : f i = f j <;> simp [soften,blend,cut,h,squash_zero]
  rw [he]
  exact .mix (squash_nn hw) (by linarith [squash_half w]) (.pure _) mix_zero

lemma soften_sum (S : Finset B) (d : B → Dist A)
    (h : ∀ b ∈ S, Mixture (soften (d b))) :
    Mixture (soften (fun i j => ∑ b ∈ S, d b i j)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show soften (fun i j => ∑ b ∈ (∅ : Finset B), d b i j) = fun _ _ => 0 by
      funext i j;simp [soften,squash_zero]]
    exact mix_zero
  | @insert b S hb ih =>
    simp only [sum_insert hb]
    exact soften_add (h b (mem_insert_self _ _)) (ih (fun x hx => h x (mem_insert_of_mem hx)))

end
end Erdos52.Sample.Protocol.Bits
end SourceBooleanMetrics

/- Erdos52/WeightedCuts.lean -/
section SourceWeightedCuts
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Realize a weighted integral distance on any finite set of points.
There are no bounded-dimension or bounded-exponent requirements. -/

def Realized (d : Dist A) :=
  ∀ S : Finset A, S.Nonempty → ∃ e : Dist A, Mixture (soften e) ∧
    ∀ i ∈ S, ∀ j ∈ S, e i j = d i j

def thresholdBit (f : A → ℤ) (z : ℤ) (i : A) : Bool := decide (f i ≤ z)

lemma count_thresholds {f : A → ℤ} {a b : ℤ} {i j : A}
    (hi : a ≤ f i) (hj : f j ≤ b) (h : f i ≤ f j) :
    (∑ z ∈ Ico a b, cut (thresholdBit f z) i j) = |(f i:ℝ)-f j| := by
  have he (z : ℤ) : cut (thresholdBit f z) i j =
      if z ∈ Ico (f i) (f j) then (1:ℝ) else 0 := by
    by_cases h1 : f i ≤ z
    · by_cases h2 : f j ≤ z
      · simp [cut,thresholdBit,h1,h2,not_lt.mpr h2]
      · simp [cut,thresholdBit,h1,h2,lt_of_not_ge h2]
    · have h2 := not_le.mpr ((lt_of_not_ge h1).trans_le h)
      simp [cut,thresholdBit,h1,h2]
  simp only [he]
  have hsub : (Ico a b).filter (fun z => z ∈ Ico (f i) (f j)) = Ico (f i) (f j) := by
    ext z
    simp only [mem_filter,mem_Ico]
    omega
  rw [← sum_filter,hsub,sum_const,nsmul_eq_mul,mul_one,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (Int.cast_le.mpr h))]
  exact_mod_cast Int.card_Ico_of_le _ _ h

theorem integer_distance (f : A → ℤ) {w : ℝ} (hw : 0 ≤ w) :
    Realized (fun i j => w * |(f i:ℝ)-f j|) := by
  intro S hs
  obtain ⟨i,_,hi⟩ := S.exists_min_image f hs
  obtain ⟨j,_,hj⟩ := S.exists_max_image f hs
  let I := Ico (f i) (f j)
  refine ⟨_,soften_sum I (fun z x y => w*cut (thresholdBit f z) x y)
    (fun _ _ => single hw _),?_⟩
  intro x hx y hy
  rw [← mul_sum]
  dsimp only
  rcases le_total (f x) (f y) with h|h
  · rw [count_thresholds (hi x hx) (hj y hy) h]
  · rw [abs_sub_comm,← count_thresholds (hi y hy) (hj x hx) h]
    apply congrArg (w * ·)
    apply sum_congr rfl
    intro z _
    simp only [cut,eq_comm]

lemma sum_distance (I : Finset B) (d : B → Dist A)
    (h : ∀ b ∈ I, Realized (d b)) :
    Realized (fun i j => ∑ b ∈ I, d b i j) := by
  intro S hs
  choose! e he h' using fun b hb => h b hb S hs
  exact ⟨_,soften_sum I e he,fun i hi j hj =>
    sum_congr rfl fun b hb => h' b hb i hi j hj⟩

theorem weighted_distance (I : Finset B) (f : B → A → ℤ) (w : B → ℝ)
    (hw : ∀ b ∈ I, 0 ≤ w b) :
    Realized (fun i j => ∑ b ∈ I, w b * |(f b i:ℝ)-f b j|) :=
  sum_distance I (fun b i j => w b * |(f b i:ℝ)-f b j|) (fun b hb => integer_distance _ (hw b hb))

end
end Erdos52.Sample.Protocol.Bits
end SourceWeightedCuts

/- Erdos52/BitPrediction.lean -/
section SourceBitPrediction
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Prediction of a bit by another bit. The affine entropy majorant
can be averaged over cuts before choosing the scale x. -/

lemma affine_bound {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 < x) :
    binEntropy p ≤ 2*x - Real.logb 2 x * p := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,binEntropy_zero,mul_zero,sub_zero]
    positivity
  apply (binEntropy_le_mul_log2_e_div h hp').trans
  rw [one_div,Real.logb_inv,logb_two_eq,logb_two_eq]
  have hh := Real.log_le_sub_one_of_pos (div_pos hx h)
  rw [Real.log_div hx.ne' h.ne'] at hh
  have hh' := mul_le_mul_of_nonneg_left hh h.le
  rw [mul_sub p (x/p),mul_div_cancel₀ _ h.ne'] at hh'
  apply le_of_mul_le_mul_right _ log2_pos
  field_simp
  nlinarith [mul_lt_mul_of_pos_right log_two_gt_half hx]

lemma predict (μ : FinDist D) (b a : D → Bool) (z : D → B)
    (h : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → a i = a j) :
    uncertainty μ b z ≤ H μ (fun i => xor (b i) (a i)) := by
  apply le_trans _ (uncertainty_le μ (fun i => xor (b i) (a i)) z)
  apply le_of_eq
  unfold uncertainty
  congr 1
  apply same_H
  intro i hi j hj
  simp only [pair,Prod.mk.injEq]
  have hc (x y u : Bool) : xor x u = xor y u ↔ x = y := by decide +revert
  constructor
  · rintro ⟨he,hz⟩
    exact ⟨by rw [he,h i hi j hj hz],hz⟩
  · rintro ⟨he,hz⟩
    rw [h i hi j hj hz] at he
    exact ⟨(hc _ _ _).mp he,hz⟩

lemma cut_error (μ : FinDist D) (f : A → Bool) (b a : D → A) :
    (μ.map (fun i => xor (f (b i)) (f (a i)))).w true =
      μ.expect (fun i => cut f (b i) (a i)) := by
  simp only [FinDist.expect,FinDist.map,sum_filter]
  apply sum_congr rfl
  intro i _
  have he (x y : Bool) : (if xor x y = true then μ.w i else 0) =
      μ.w i * (if x = y then 0 else 1) := by cases x <;> cases y <;> simp
  exact he _ _

lemma prediction_cost (μ : FinDist D) (f : A → Bool) (b a : D → A) (z : D → B)
    (h : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → a i = a j)
    {x : ℝ} (hx : 0 < x) :
    uncertainty μ (f ∘ b) z ≤ 2*x - Real.logb 2 x * μ.expect (fun i => cut f (b i) (a i)) := by
  apply (predict μ (f ∘ b) (f ∘ a) z (fun i hi j hj he => congrArg f (h i hi j hj he))).trans
  rw [H,Rare.bit,← cut_error]
  exact affine_bound (FinDist.w_nonneg _ _) (FinDist.w_le_one _ _) hx

lemma cut_mean (μ : FinDist D) (b : D → Bool) :
    μ.expect (fun i => μ.expect (fun j => cut b i j)) ≤ H μ b := by
  let ν := μ.map b
  have hf : 0 ≤ ν.w false := ν.w_nonneg _
  have ht : 0 ≤ ν.w true := ν.w_nonneg _
  have hp := ν.sum_w_of_superset (subset_univ _)
  simp only [Fintype.sum_bool] at hp
  have he : μ.expect (fun i => μ.expect (fun j => cut b i j)) =
      ν.expect (fun x => ν.expect (fun y => if x = y then 0 else 1)) := by
    unfold ν cut
    simp only [FinDist.expect_map]
  rw [he,H,Rare.bit]
  have hsum (g : Bool → ℝ) : ν.expect g = ν.w true * g true + ν.w false * g false := by
    unfold FinDist.expect
    rw [← Fintype.sum_bool (fun x => ν.w x*g x)]
    exact sum_subset (subset_univ _) (fun x _ h => by rw [ν.w_zero_of_not_mem _ h,zero_mul])
  simp only [hsum,ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,mul_zero,
    mul_one,zero_add,add_zero]
  change _ ≤ binEntropy (ν.w true)
  rcases le_total (ν.w true) (1/2) with h|h
  · nlinarith [two_mul_le_binEntropy ht h]
  · rw [← binEntropy_symm (ν.w true)]
    have hh : 1 - ν.w true = ν.w false := by linarith
    rw [hh]
    nlinarith [two_mul_le_binEntropy hf (by linarith)]

end
end Erdos52.Sample.Protocol.Bits
end SourceBitPrediction

/- Erdos52/BitSpread.lean -/
section SourceBitSpread
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Extend the bit inequality to a bound on weighted distance between
conditionally independent copies. Only a finite mixture is used. -/

def spread (μ : FinDist D) (u : D → B) (b : D → A) (d : Dist A) :=
  (μ.map u).expect fun t =>
    let ν := given μ u t
    ν.expect fun i => ν.expect fun j => d (b i) (b j)

def error (μ : FinDist D) (b a : D → A) (d : Dist A) :=
  μ.expect fun i => d (b i) (a i)

variable {G : Type} {μ : FinDist D} {u : D → B} {z : D → G} {b a : D → A} {x ε : ℝ}

def Rigid (μ : FinDist D) (u : D → B) (b : D → A) (z : D → G) (ε : ℝ) :=
  ∀ f : A → Bool, ε*uncertainty μ (f ∘ b) u ≤ uncertainty μ (f ∘ b) z

lemma spread_bit (μ : FinDist D) (u : D → B) (b : D → A) (f : A → Bool) :
    spread μ u b (cut f) ≤ uncertainty μ (f ∘ b) u := by
  rw [uncertainty,← mean]
  exact FinDist.expect_mono _ fun t _ => cut_mean (given μ u t) (f ∘ b)

lemma affine_expect (ν : FinDist D) (s : ℝ) (f g : D → ℝ) :
    ν.expect (fun i => s*f i + (1-s)*g i) = s*ν.expect f + (1-s)*ν.expect g := by
  rw [FinDist.expect_add,FinDist.expect_const_mul,FinDist.expect_const_mul]

lemma spread_blend (μ : FinDist D) (u : D → B) (b : D → A)
    (s : ℝ) (d e : Dist A) :
    spread μ u b (blend s d e) = s*spread μ u b d + (1-s)*spread μ u b e := by
  unfold spread blend
  simp only [FinDist.expect_add,FinDist.expect_const_mul]

lemma weighted_prediction (h : Rigid μ u b z ε) (he : 0 ≤ ε)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → a i = a j)
    (hx : 0 < x) {d : Dist A} (hd : Mixture d) :
    ε * spread μ u b d ≤ 2*x - Real.logb 2 x * error μ b a d := by
  induction hd with
  | pure f =>
    exact (mul_le_mul_of_nonneg_left (spread_bit μ u b f) he).trans
      ((h f).trans (prediction_cost μ f b a z hp hx))
  | @mix s d e hs hs' _ _ ih ih' =>
    rw [spread_blend,show error μ b a (blend s d e) =
      s*error μ b a d + (1-s)*error μ b a e from affine_expect μ s
        (fun i => d (b i) (a i)) (fun i => e (b i) (a i))]
    linarith [mul_le_mul_of_nonneg_left ih hs,
      mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hs')]

lemma in_supp {t : B} {i : D} (hi : i ∈ (given μ u t).supp) : i ∈ μ.supp := by
  unfold given at hi
  split at hi
  · exact (mem_filter.mp hi).1
  · exact hi

theorem prediction (h : Rigid μ u b z ε) (he : 0 ≤ ε)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → a i = a j)
    (hx : 0 < x) {d : Dist A} (hd : Realized d) :
    ε * spread μ u b (soften d) ≤ 2*x - Real.logb 2 x * error μ b a (soften d) := by
  let S := μ.supp.image b ∪ μ.supp.image a
  have h1 (i : D) (hi : i ∈ μ.supp) : b i ∈ S := mem_union_left _ (mem_image_of_mem b hi)
  have h2 (i : D) (hi : i ∈ μ.supp) : a i ∈ S := mem_union_right _ (mem_image_of_mem a hi)
  obtain ⟨e,hd',heq⟩ := hd S ((μ.supp_nonempty.image b).mono subset_union_left)
  have hs : spread μ u b (soften d) = spread μ u b (soften e) := by
    apply sum_congr rfl
    intro t _
    apply congrArg (_ * ·)
    apply sum_congr rfl
    intro i hi
    apply congrArg (_ * ·)
    apply sum_congr rfl
    intro j hj
    dsimp only [soften]
    rw [heq _ (h1 i (in_supp hi)) _ (h1 j (in_supp hj))]
  have ha : error μ b a (soften d) = error μ b a (soften e) := by
    apply sum_congr rfl
    intro i hi
    dsimp only [soften]
    rw [heq _ (h1 i hi) _ (h2 i hi)]
  rw [hs,ha]
  exact weighted_prediction h he hp hx hd'

end
end Erdos52.Sample.Protocol.Bits
end SourceBitSpread

/- Erdos52/BitCenter.lean -/
section SourceBitCenter
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! A deterministic center per response class. The predictor may be
measurable with respect to the combined data of the key and Y. -/

variable {G : Type} {μ : FinDist D} {u : D → B} {z : D → G}
    {b a : D → A} {x ε : ℝ} {d : Dist A}

lemma exchange (ν : FinDist D) (f : D → D → ℝ) :
    ν.expect (fun i => ν.expect fun j => f i j) =
      ν.expect (fun j => ν.expect fun i => f i j) := by
  simp only [FinDist.expect,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma center_one (ν : FinDist D) (b : D → A) (d : Dist A) :
    ∃ c : A, ν.expect (fun i => d (b i) c) ≤
      ν.expect (fun i => ν.expect fun j => d (b i) (b j)) := by
  obtain ⟨j,_,hj⟩ := ν.supp.exists_min_image
    (fun j => ν.expect (fun i => d (b i) (b j))) ν.supp_nonempty
  refine ⟨b j,?_⟩
  rw [exchange ν (fun i j => d (b i) (b j)),← ν.expect_const (ν.expect (fun i => d (b i) (b j)))]
  exact ν.expect_mono hj

lemma center (b : D → A) (d : Dist A) (hp : ∀ t ∈ (μ.map u).supp, 0 < (μ.map u).w t) :
    ∃ c : B → A, error μ b (c ∘ u) d ≤ spread μ u b d := by
  choose c hc using fun t => center_one (given μ u t) b d
  refine ⟨c,?_⟩
  rw [error,← expect_given μ u (fun i => d (b i) ((c ∘ u) i)) hp]
  apply FinDist.expect_mono
  intro t ht
  apply le_trans _ (hc t)
  apply FinDist.expect_mono
  intro i hi
  rw [Function.comp_apply,(given_mem μ u (hp t ht)).mp hi |>.2]

def far (μ : FinDist D) (b a : D → A) (d : Dist A) :=
  μ.prob fun i => 1 ≤ d (b i) (a i)

lemma far_bound (hn : ∀ i j, 0 ≤ d i j) :
    far μ b a d ≤ 4 * error μ b a (soften d) := by
  unfold far error FinDist.expect FinDist.prob
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro i _
  have hi := μ.w_nonneg i
  split
  · next hh =>
    unfold soften
    linarith [mul_le_mul_of_nonneg_left (squash_far hh) hi]
  · exact mul_nonneg (by norm_num) (mul_nonneg hi (squash_nn (hn _ _)))

lemma error_bound :
    error μ b a (soften d) ≤ (1/2)*μ.expect (fun i => min 1 (d (b i) (a i))) := by
  rw [← FinDist.expect_const_mul]
  apply FinDist.expect_mono
  intro i _
  dsimp only [soften]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
  apply le_min <;> linarith [squash_half (d (b i) (a i)),squash_upper (d (b i) (a i))]

theorem concentration (h : Rigid μ u b z ε) (he : 0 ≤ ε)
    (hu : ∀ t ∈ (μ.map u).supp, 0 < (μ.map u).w t)
    (hp : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → a i = a j)
    (hx : 0 < x) (hx' : x ≤ 1) (hd : Realized d) (hn : ∀ i j, 0 ≤ d i j) :
    ∃ c : B → A, ε * far μ b (c ∘ u) d ≤ 8*x -
      2 * Real.logb 2 x * μ.expect (fun i => min 1 (d (b i) (a i))) := by
  obtain ⟨c,hc⟩ := center b (soften d) hu
  refine ⟨c,?_⟩
  have hl : Real.logb 2 x ≤ 0 := by
    simpa only [Real.logb_one] using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx hx'
  have hf : far μ b (c ∘ u) d ≤ 4 * spread μ u b (soften d) :=
    far_bound hn |>.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  linarith [mul_le_mul_of_nonneg_left hf he,prediction h he hp hx hd,
    mul_le_mul_of_nonpos_left (error_bound (μ := μ) (b := b) (a := a) (d := d)) hl]

end
end Erdos52.Sample.Protocol.Bits
end SourceBitCenter

/- Erdos52/RareSignals.lean -/
section SourceRareSignals
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Information paid by a rare overlap. Keeping both possible signals
allows an elementary four-cell argument, without conditional divisions. -/

open Erdos52.Rare

lemma self_info {x : ℝ} (h : 0 ≤ x) :
    negMulLog2 x = -x*Real.logb 2 x := by
  rcases h.eq_or_lt with h|h
  · rw [← h,negMulLog2_zero];ring
  · exact negMulLog2_of_pos h

lemma leftover {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    negMulLog2 y ≤ negMulLog2 (y+z) + z * Real.logb 2 (y+z) + 2*z := by
  rw [self_info (add_nonneg hy hz)]
  linarith [one_cell hy hz]

lemma cell_info {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (h : x+y+z+w = 1) :
    -z*Real.logb 2 (y+z) - 4*(x+z) ≤
      binEntropy (x+z) + binEntropy (y+z) -
        (negMulLog2 x + negMulLog2 y + negMulLog2 z + negMulLog2 w) := by
  have hs : Real.logb 2 (w+x) ≤ 0 := by
    rcases (add_nonneg hw hx).eq_or_lt with h'|h'
    · simp [← h']
    · simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        h' (show w+x ≤ 1 by linarith)
  rw [show binEntropy (y+z) = negMulLog2 (y+z) + negMulLog2 (w+x) by
    rw [binEntropy,show 1-(y+z)=w+x by linarith]]
  linarith [merge hx hz (by linarith),leftover hy hz,leftover hw hx,
    mul_nonpos_of_nonneg_of_nonpos hx hs]

lemma law_info (μ : FinDist (Bool × Bool)) :
    -μ.w (true,true)*Real.logb 2 ((μ.map Prod.snd).w true) -
      4*(μ.map Prod.fst).w true ≤
      entropy (μ.map Prod.fst) + entropy (μ.map Prod.snd) - entropy μ := by
  have h := μ.sum_w_of_superset (subset_univ _)
  simp [Fintype.sum_prod_type] at h
  have h1 : (μ.map Prod.fst).w true = μ.w (true,false)+μ.w (true,true) := by
    rw [bit_true];simp [Fintype.sum_prod_type,add_comm]
  have h2 : (μ.map Prod.snd).w true = μ.w (false,true)+μ.w (true,true) := by
    rw [bit_true];simp [Fintype.sum_prod_type,add_comm]
  rw [bit,bit,h1,h2,entropy_eq_sum_of_superset μ (subset_univ _)]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  have ht := cell_info (μ.w_nonneg (true,false)) (μ.w_nonneg (false,true))
    (μ.w_nonneg (true,true)) (μ.w_nonneg (false,false)) (by linarith)
  linarith

def freq (μ : FinDist D) (b : D → Bool) := (μ.map b).w true
def overlap (μ : FinDist D) (b v : D → Bool) := (μ.map (pair b v)).w (true,true)

lemma overlap_eq (μ : FinDist D) (b v : D → Bool) :
    overlap μ b v = μ.prob (fun i => b i = true ∧ v i = true) := by
  change μ.prob (fun i => pair b v i = (true,true)) = _
  simp only [pair,Prod.mk.injEq]

lemma overlap_info (μ : FinDist D) (b v : D → Bool) :
    -overlap μ b v * Real.logb 2 (freq μ v) - 4*freq μ b ≤ information μ b v := by
  have h := law_info (μ.map (pair b v))
  rw [FinDist.map_comp_w,FinDist.map_comp_w,entropy_map_comp,entropy_map_comp] at h
  change -overlap μ b v * Real.logb 2 (freq μ v) - 4*freq μ b ≤
    H μ b + H μ v - H μ (pair b v) at h
  unfold information uncertainty
  linarith

lemma overlap_scale {L : ℝ} (μ : FinDist D) (b v : D → Bool)
    (hv : freq μ v ≤ (2:ℝ)^(-L)) : overlap μ b v * L - 4*freq μ b ≤ information μ b v := by
  apply le_trans _ (overlap_info μ b v)
  have h0 : 0 ≤ overlap μ b v := FinDist.w_nonneg _ _
  rcases (show 0 ≤ freq μ v from FinDist.w_nonneg _ _).eq_or_lt with h|h
  · have hz : overlap μ b v ≤ freq μ v := by
      rw [overlap_eq]
      exact prob_mono μ (fun _ _ h => h.2)
    rw [show overlap μ b v = 0 by linarith]
    simp
  · have h1 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) h hv
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    linarith [mul_le_mul_of_nonneg_left h1 h0]

end
end Erdos52.Sample.Protocol.Bits
end SourceRareSignals

/- Erdos52/TwoSignals.lean -/
section SourceTwoSignals
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! A rare endpoint event cannot be covered by two sufficiently rare
signals, one measurable on the label and the other on Y and the key. -/

lemma information_le {μ : FinDist D} {f : D → Bool} {u : D → A} {v : D → B}
    (h : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, u i = u j → v i = v j) :
    information μ f v ≤ information μ f u :=
  sub_le_sub_left (uncertainty_mono μ f u v h) _

lemma cover_overlap {μ : FinDist D} {b v w : D → Bool}
    (h : ∀ i ∈ μ.supp, b i = true → v i = true ∨ w i = true) :
    freq μ b ≤ overlap μ b v + overlap μ b w := by
  rw [overlap_eq,overlap_eq]
  apply le_trans _ (prob_or μ _ _)
  exact prob_mono μ fun i hi hb => (h i hi hb).imp (fun hv => ⟨hb,hv⟩) (fun hw => ⟨hb,hw⟩)

lemma at_power {μ : FinDist D} {b v : D → Bool} {α : ℝ}
    (hq : 0 < freq μ b) (h : freq μ v ≤ (freq μ b)^α) :
    overlap μ b v * (α * (-Real.logb 2 (freq μ b))) - 4*freq μ b ≤ information μ b v := by
  apply overlap_scale
  rw [show -(α * -Real.logb 2 (freq μ b)) = Real.logb 2 (freq μ b)*α by ring,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb (by norm_num) (by norm_num) hq]
  exact h

lemma noncover {μ : FinDist D} {b v w : D → Bool} {ε : ℝ} {r : D → A} {z : D → B}
    (he : 0 < ε) (he' : ε ≤ 1)
    (hs : ε * H μ b + 2*information μ b r ≤ uncertainty μ b z)
    (hq : 0 < freq μ b) (ht : 40 ≤ ε*(-Real.logb 2 (freq μ b)))
    (hv : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, r i = r j → v i = v j)
    (hw : ∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → w i = w j)
    (hv' : freq μ v ≤ (freq μ b)^(1-ε/2)) (hw' : freq μ w ≤ (freq μ b)^(1-ε/2))
    (hcov : ∀ i ∈ μ.supp, b i = true → v i = true ∨ w i = true) : False := by
  let q := freq μ b
  let L := -Real.logb 2 q
  have hq' : q ≤ 1 := FinDist.w_le_one _ _
  have hL : 0 ≤ L := by
    unfold L
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hq hq'
    simpa only [Real.logb_one,neg_nonneg] using h
  have hH : H μ b ≤ q*L+2*q := by
    rw [H,Rare.bit]
    change binEntropy q ≤ _
    rw [binEntropy,negMulLog2_of_pos hq]
    unfold L
    linarith [Rare.large_cell hq.le hq']
  have hI : information μ b v + information μ b w ≤ (1-ε)*H μ b := by
    have hz : information μ b z = H μ b - uncertainty μ b z := rfl
    linarith [information_le (f := b) hv,information_le (f := b) hw,info_nn μ b r]
  have ht' : 40 ≤ ε*L := ht
  have hmain : q * ((1-ε/2)*L) - 8*q ≤ (1-ε)*(q*L+2*q) := by
    have h1 := at_power hq hv'
    have h2 := at_power hq hw'
    have h3 := mul_le_mul_of_nonneg_right (cover_overlap hcov)
      (mul_nonneg (show 0 ≤ 1-ε/2 by linarith) hL)
    have hh := hI.trans (mul_le_mul_of_nonneg_left hH (by linarith))
    unfold L q at hh h3 ⊢
    linarith
  have hq0 : 0 < q := hq
  linarith [mul_le_mul_of_nonneg_right ht' hq0.le,mul_pos he hq0]

end
end Erdos52.Sample.Protocol.Bits
end SourceTwoSignals

/- Erdos52/SignalScale.lean -/
section SourceSignalScale
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! Choose one smallness threshold for all coordinates. The loss in
the exponent of q absorbs the log factor in binary prediction. -/

def power (ε : ℝ) := 1 - ε/4

lemma power_pos {ε : ℝ} (he : ε ≤ 1) : 0 < power ε := by unfold power;linarith

lemma log_power {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    -Real.logb 2 q * q^s ≤ 2/s := by
  have h := Real.log_le_rpow_div (inv_nonneg.mpr hq.le) hs
  rw [Real.log_inv,Real.inv_rpow hq.le] at h
  have hh := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hq.le s)
  rw [div_mul_eq_mul_div,inv_mul_cancel₀ (by positivity : q^s ≠ 0)] at hh
  rw [logb_two_eq,neg_div',div_mul_eq_mul_div,div_le_iff₀ log2_pos]
  apply hh.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [log_two_gt_half]) hs.le

lemma choose_rare {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ q : ℝ, 0 < q → q ≤ κ →
      40 ≤ ε*(-Real.logb 2 q) ∧
      (8+ε-2*Real.logb 2 (q^(power ε))) * q^(power ε) ≤ ε*q^(1-ε/2) := by
  let s := ε/8
  have hs : 0 < s := by unfold s; positivity
  let K := 9+4/s
  have hK : 0 < K := by unfold K; positivity
  let κ := min (1/2) (min ((2:ℝ)^(-(40/ε))) ((ε/K)^s⁻¹))
  refine ⟨κ,by unfold κ;positivity,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  intro q hq h
  obtain ⟨hq',hq₁,hq₂⟩ := le_min_iff.mp h |>.imp_right le_min_iff.mp
  have hq0 : q ≤ 1 := by linarith
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hq hq₁
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hl
  constructor
  · rw [← div_le_iff₀' he]
    linarith
  have hu := Real.rpow_le_rpow hq.le hq₂ hs.le
  rw [Real.rpow_inv_rpow (by positivity) hs.ne'] at hu
  have hu' := Real.rpow_le_one hq.le hq0 hs.le
  have hlog : Real.logb 2 q ≤ 0 := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hq hq0
  have hprice : (8+ε-2*Real.logb 2 (q^(power ε))) * q^s ≤ K := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos hq]
    have hp : power ε ≤ 1 := by unfold power;linarith
    have h1 := mul_le_mul_of_nonpos_right hp hlog
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hq.le s)
    unfold K
    rw [show (4:ℝ)/s = 2*(2/s) by ring]
    linarith [log_power hq hs,mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg hq.le s)]
  conv_lhs =>
    rhs
    rw [show power ε = s+s+(1-ε/2) by unfold power s;ring,
      Real.rpow_add hq,Real.rpow_add hq]
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hprice (by positivity)).trans
    ((le_div_iff₀' hK).mp hu)) (by positivity)

end
end Erdos52.Sample.Protocol.Bits
end SourceSignalScale

/- Erdos52/ExceptionalDistance.lean -/
section SourceExceptionalDistance
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! An exceptional noise event is detectable from either the label or
the second endpoint. For sufficiently small mass its entropy cannot be
consistent with the two stability inequalities. -/

variable {G : Type} {μ : FinDist D} {u : D → B} {z : D → G} {r : D → ℚ}
    {b a : D → A} {ε : ℝ} {d : Dist A}

def flag (d : Dist A) (a c : D → A) (t : ℝ) (i : D) :=
  decide (t ≤ d (a i) (c i))

lemma freq_flag (μ : FinDist D) (d : Dist A) (a c : D → A) (t : ℝ) :
    freq μ (flag d a c t) = μ.prob (fun i => t ≤ d (a i) (c i)) := by
  change μ.prob (fun i => flag d a c t i = true) = _
  simp only [flag,decide_eq_true_eq]

lemma mark_cost (μ : FinDist D) (a b : D → A) (hn : ∀ i j, 0 ≤ d i j) :
    μ.prob (fun i => 1 ≤ d (b i) (a i)) ≤ μ.expect (fun i => min 1 (d (b i) (a i))) := by
  rw [prob_sum]
  apply sum_le_sum
  intro i _
  dsimp only
  split
  · next hh => rw [min_eq_left hh,mul_one]
  · exact mul_nonneg (μ.w_nonneg i) (le_min zero_le_one (hn _ _))

lemma no_exception (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
    ∀ (μ : FinDist D) (u : D → B) (z : D → G) (r : D → ℚ)
      (b a : D → A) (d : Dist A) (p : D → Bool),
      Rigid μ u b z ε →
      (∀ t ∈ (μ.map u).supp, 0 < (μ.map u).w t) →
      (∀ i ∈ μ.supp, ∀ j ∈ μ.supp, z i = z j → u i = u j ∧ a i = a j) →
      (∀ i ∈ μ.supp, ∀ j ∈ μ.supp, r i = r j → u i = u j ∧ b i = b j) →
      Realized d → (∀ i j, 0 ≤ d i j) → (∀ i j k, d i j ≤ d i k + d j k) →
      (∀ i j k, d i j ≤ d k i + d k j) →
      (∀ i ∈ μ.supp, p i = true → 4 ≤ d (b i) (a i)) →
      ε*H μ p + 2*information μ p r ≤ uncertainty μ p z →
      0 < freq μ p → freq μ p ≤ κ →
      (freq μ p)^(power ε) < μ.expect (fun i => min 1 (d (b i) (a i))) := by
  obtain ⟨κ,hκ,hκ',hscale⟩ := choose_rare he he'
  refine ⟨κ,hκ,hκ',?_⟩
  intro μ u z r b a d p h hu hz hr hd hn ht ht' hp hs hq hq'
  obtain ⟨hL,hsmall⟩ := hscale _ hq hq'
  let x := (freq μ p)^power ε
  have hx : 0 < x := Real.rpow_pos_of_pos hq _
  have hx' : x ≤ 1 := Real.rpow_le_one hq.le (hq'.trans hκ'.le) (power_pos he').le
  have hlog : Real.logb 2 x ≤ 0 := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx hx'
  by_contra! hm
  obtain ⟨c,hc⟩ := concentration h he.le hu
    (fun i hi j hj h => (hz i hi j hj h).2) hx hx' hd hn
  let v := flag d b (c ∘ u) 1
  let w := flag d a (c ∘ u) 2
  have hv : freq μ v = far μ b (c ∘ u) d := freq_flag _ _ _ _ _
  have hw : freq μ w ≤ freq μ v + x := by
    unfold w v
    rw [freq_flag,freq_flag]
    apply le_trans _ (add_le_add le_rfl ((mark_cost μ a b hn).trans hm))
    apply le_trans _ (prob_or μ _ _)
    apply prob_mono
    intro i _ hi
    dsimp only [Function.comp_apply] at hi ⊢
    by_cases h' : 1 ≤ d (b i) (c (u i))
    · exact Or.inl h'
    · right
      have hsym : d (a i) (c (u i)) ≤ d (b i) (a i) + d (b i) (c (u i)) := by
        exact ht' (a i) (c (u i)) (b i)
      linarith
  have hv' : freq μ v + x ≤ (freq μ p)^(1-ε/2) := by
    apply le_of_mul_le_mul_left _ he
    rw [hv]
    change (8 + ε - 2 * Real.logb 2 x)*x ≤ _ at hsmall
    linarith [mul_le_mul_of_nonpos_left hm hlog]
  apply noncover he he' hs hq hL (v := v) (w := w) _ _
    ((le_add_of_nonneg_right hx.le).trans hv') (hw.trans hv')
  · intro i hi hpi
    simp only [v,w,flag,Function.comp_apply,decide_eq_true_eq]
    have := ht (b i) (a i) (c (u i))
    have := hp i hi hpi
    by_cases hv : 1 ≤ d (b i) (c (u i))
    · exact Or.inl hv
    · right;linarith
  · intro i hi j hj he
    obtain ⟨hu',hb⟩ := hr i hi j hj he
    simp only [v,flag,Function.comp_apply,hb,hu']
  · intro i hi j hj he
    obtain ⟨hu',ha⟩ := hz i hi j hj he
    simp only [w,flag,Function.comp_apply,ha,hu']

end
end Erdos52.Sample.Protocol.Bits
end SourceExceptionalDistance

/- Erdos52/TailBudget.lean -/
section SourceTailBudget
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Bits
open Erdos52.Split
noncomputable section

variable {A B D : Type}


/-! A finite weak-moment estimate by removing a point of least size.
The probability ties at an atom are harmless. No integration or
dyadic discretization is needed. -/

variable {τ x z m a : ℝ} {μ : FinDist A} {f : A → ℝ}

lemma remove_atom (ht : 0 < τ) (ht' : τ ≤ 1) (hx : 0 < x) (hz : 0 ≤ z) (hz' : z ≤ x)
    (_ha : 0 ≤ a) (hm : 0 ≤ m) (hf : a*x^(1-τ) ≤ m) :
    τ * (z*a) ≤ m*(x^τ - (x-z)^τ) := by
  have hr : ((x-z)/x)^τ ≤ 1 + τ*(-z/x) := by
    have hh : -1 ≤ -z/x := (le_div_iff₀ hx).mpr (by linarith)
    rw [show (x-z)/x = 1 + -z/x by field_simp;ring]
    exact rpow_one_add_le_one_add_mul_self hh ht.le ht'
  rw [Real.div_rpow (by linarith) hx.le] at hr
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hx τ)).mp hr
  have h' : τ * (z/x)*x^τ ≤ x^τ - (x-z)^τ := by
    rw [neg_div] at h
    linarith
  calc
    _ = (a*x^(1-τ))*(τ*(z/x)*x^τ) := by
      rw [Real.rpow_sub hx,Real.rpow_one]
      have hh := Real.rpow_pos_of_pos hx τ
      field_simp
    _ ≤ _ := mul_le_mul hf h' (by positivity) hm

lemma weak_sum (ht : 0 < τ) (ht' : τ ≤ 1) (hm : 0 ≤ m)
    (hpos : ∀ i ∈ μ.supp, 0 < μ.w i)
    (T : Finset A) (hT : T ⊆ μ.supp) (hf : ∀ i ∈ T, 0 ≤ f i)
    (hb : ∀ i ∈ T, f i * (μ.prob fun j => f i ≤ f j)^(1-τ) ≤ m) :
    τ * (∑ i ∈ T, μ.w i * f i) ≤ m*(∑ i ∈ T, μ.w i)^τ := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hn : T.Nonempty
    · obtain ⟨i,hi,hmin⟩ := T.exists_min_image f hn
      have hw := hpos i (hT hi)
      have ht0 := sum_pos (s := T) (f := μ.w) (fun j hj => hpos j (hT hj)) hn
      have hle : μ.w i ≤ ∑ j ∈ T, μ.w j :=
        single_le_sum (f := μ.w) (fun j _ => μ.w_nonneg j) hi
      have he : (∑ j ∈ T, μ.w j) ≤ μ.prob (fun j => f i ≤ f j) :=
        sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨hT hj,hmin j hj⟩)
          (fun j _ _ => μ.w_nonneg j)
      have hb' := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht0.le he (sub_nonneg.mpr ht')) (hf i hi)).trans (hb i hi)
      have hstep := remove_atom ht ht' ht0 hw.le hle (hf i hi) hm hb'
      have hs : T.erase i ⊆ T := erase_subset _ _
      have hh := ih (T.erase i) (erase_ssubset hi) (hs.trans hT) (fun j hj => hf j (hs hj))
        (fun j hj => hb j (hs hj))
      rw [sum_erase_eq_sub hi,sum_erase_eq_sub hi] at hh
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,sum_empty,Real.zero_rpow ht.ne']
      simp

lemma absorb_tail (ht : 0 < τ) (ht' : τ ≤ 1) {κ d : ℝ} (hd : 0 ≤ d)
    (hk : 8*κ^τ ≤ τ) (hpos : ∀ i ∈ μ.supp, 0 < μ.w i) (hf : ∀ i ∈ μ.supp, 0 ≤ f i)
    (he : μ.prob (fun i => d < f i) ≤ κ)
    (hb : ∀ a : ℝ, d < a → 0 < μ.prob (fun i => a ≤ f i) →
      μ.prob (fun i => a ≤ f i) ≤ κ →
      a * (μ.prob fun i => a ≤ f i)^(1-τ) ≤ 4*μ.expect f) :
    μ.expect f ≤ 2*d := by
  let T := μ.supp.filter (fun i => d < f i)
  have hm : 0 ≤ μ.expect f := sum_nonneg fun i hi => mul_nonneg (μ.w_nonneg i) (hf i hi)
  have ht0 : 0 ≤ ∑ i ∈ T, μ.w i := sum_nonneg fun i _ => μ.w_nonneg i
  have hw := weak_sum ht ht' (by positivity : 0 ≤ 4*μ.expect f) hpos T
    (filter_subset _ _) (fun i hi => hf i (mem_filter.mp hi).1) (by
      intro i hi
      obtain ⟨hi,hdi⟩ := mem_filter.mp hi
      apply hb (f i) hdi
      · apply lt_of_lt_of_le (hpos i hi)
        exact single_le_sum (f := μ.w) (fun j _ => μ.w_nonneg j) (mem_filter.mpr ⟨hi,le_rfl⟩)
      · exact (prob_mono μ fun j _ hij => hdi.trans_le hij).trans he)
  have hκ := Real.rpow_le_rpow ht0 he ht.le
  have hh := hw.trans (mul_le_mul_of_nonneg_left hκ (by positivity))
  have hx : μ.expect f ≤ d + ∑ i ∈ T, μ.w i*f i := by
    unfold T
    rw [sum_filter]
    conv_rhs => lhs;rw [← μ.expect_const d]
    unfold FinDist.expect
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : d < f i
    · rw [ite_eq_left hi]
      exact le_add_of_nonneg_left (mul_nonneg (μ.w_nonneg i) hd)
    · rw [ite_eq_right hi,add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hi) (μ.w_nonneg i)
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_left hx ht.le,mul_le_mul_of_nonneg_left hk hm]

end
end Erdos52.Sample.Protocol.Bits
end SourceTailBudget

/- Erdos52/StableTails.lean -/
section SourceStableTails
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! If no bit pays for itself then every coordinate has a uniform
first-moment bound at its high-mass interval scale. This includes
degenerate intervals of width zero. -/

open Bits

def deviation (p : ℕ) (c : ℤ) (x : ℚ) := |(valVec x p:ℝ) - (c:ℝ)|

def Tight (κ : ℝ) (S : Cloud) :=
  ∀ (p : ℕ) (c : ℤ) (d : ℝ), 0 ≤ d →
    S.μ.prob (fun e => d < deviation p c (X e)) ≤ κ →
      S.μ.expect (deviation p c ∘ X) ≤ 2*d

lemma scalar_triangle (w : ℝ) (hw : 0 ≤ w) (i j k : ℤ) :
    w*|(i:ℝ)-j| ≤ w*|(i:ℝ)-k| + w*|(j:ℝ)-k| := by
  rw [← mul_add,abs_sub_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hw

theorem stable_tails {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ (S : Cloud) (u : Key), S.Stable ε u → Tight κ S := by
  obtain ⟨κ,hκ,hκ',hne⟩ := no_exception (D := Edge) (A := ℤ) (G := ℚ × ℕ) (B := ℕ) he he'
  let τ := ε/4
  have ht : 0 < τ := by unfold τ;positivity
  have ht' : τ ≤ 1 := by unfold τ;linarith
  let κ' := min κ ((τ/8)^τ⁻¹)
  have hk : 8*κ'^τ ≤ τ := by
    have hh := Real.rpow_le_rpow (by unfold κ';positivity : 0 ≤ κ')
      (show κ' ≤ (τ/8)^τ⁻¹ from min_le_right _ _) ht.le
    rw [Real.rpow_inv_rpow (by positivity) ht.ne'] at hh
    linarith
  refine ⟨κ',by unfold κ';positivity,lt_of_le_of_lt (min_le_left _ _) hκ',?_⟩
  intro S u hs p c d hd htail
  apply absorb_tail ht ht' hd hk (fun _ h => S.positive h)
    (fun e _ => abs_nonneg _) htail
  intro a ha hq hq'
  have ha' : 0 < a := hd.trans_lt ha
  let b := fun e => valVec (R e) p
  let v := fun e => valVec (Y e) p - c
  let w := 4/a
  have hw : 0 < w := by unfold w;positivity
  let D : Bits.Dist ℤ := fun i j => w*|(i:ℝ)-j|
  let test : ℚ → Bool := fun x => decide (a ≤ deviation p c x)
  have hf : freq S.μ (test ∘ X) =
      S.μ.prob (fun e => a ≤ (deviation p c ∘ X) e) := by
    change S.μ.prob (fun e => test (X e) = true) = _
    simp only [test,decide_eq_true_eq,Function.comp_apply]
  have ht₁ : Rigid S.μ (K u) b (pair Y (K u)) ε :=
    fun f => hs.label (fun i => f (valVec i p))
  have hd' : Realized D := integer_distance id hw.le
  have heq (e : Edge) (hmem : e ∈ S.μ.supp) :
      D (b e) (v e) = w*deviation p c (X e) := by
    have hy : valVec (Y e) = valVec (R e) + valVec (X e) :=
      valVec_mul (S.pos _ hmem).1.ne' (S.pos _ hmem).2.ne'
    dsimp only [D,b,v,deviation]
    rw [hy,Finsupp.add_apply,Int.cast_sub,Int.cast_add,abs_sub_comm]
    congr 2
    ring
  have hh := hne S.μ (K u) (pair Y (K u)) R b v D (test ∘ X) ht₁
    (fun _ h => S.map_pos _ h)
    (fun _ _ _ _ he => ⟨(Prod.mk.inj he).2,congrArg (fun x => valVec x p - c) (Prod.mk.inj he).1⟩)
    (fun _ _ _ _ he => ⟨congrArg u he,congrArg (fun x => valVec x p) he⟩)
    hd' (fun _ _ => mul_nonneg hw.le (abs_nonneg _)) (scalar_triangle w hw.le)
    (fun i j k => by
      dsimp only [D]
      rw [abs_sub_comm (k:ℝ) i,abs_sub_comm (k:ℝ) j]
      exact scalar_triangle w hw.le i j k)
    (fun e he h => by
      rw [heq e he]
      have ha'' : a ≤ deviation p c (X e) := of_decide_eq_true h
      exact (show 4 = w*a from (div_mul_cancel₀ _ ha'.ne').symm).le.trans
        (mul_le_mul_of_nonneg_left ha'' hw.le))
    (hs.endpoint test) (hf.symm ▸ hq) (by rw [hf]; exact hq'.trans (min_le_left _ _))
  rw [hf] at hh
  have hbound : S.μ.expect (fun e => min 1 (D (b e) (v e))) ≤
      w*S.μ.expect (deviation p c ∘ X) := by
    rw [← FinDist.expect_const_mul]
    exact S.μ.expect_mono fun e h => (min_le_right _ _).trans_eq (heq e h)
  have hl := mul_le_mul_of_nonneg_left (hh.le.trans hbound) ha'.le
  rw [← mul_assoc,show a*w = 4 by unfold w;field_simp] at hl
  exact hl

end Protocol
end
end Erdos52.Sample
end SourceStableTails

/- Erdos52/CoordinateRadius.lean -/
section SourceCoordinateRadius
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! A minimal integer radius has two roles. Tightness bounds the mean
deviation, and any cell of smaller span has mass at most 1 − κ. -/

namespace Cloud
variable {S : Cloud} {κ : ℝ} {p d : ℕ} {c : ℤ}

def fits (S : Cloud) (κ : ℝ) (p d : ℕ) :=
  ∃ c : ℤ, S.μ.prob (fun e => (d:ℝ) < deviation p c (X e)) ≤ κ

def diffuse (S : Cloud) (κ : ℝ) (p d : ℕ) :=
  ∀ c : ℤ, S.μ.prob (fun e => deviation p c (X e) < d) ≤ 1-κ

lemma fits_some (S : Cloud) (hk : 0 ≤ κ) (p : ℕ) : ∃ d, S.fits κ p d := by
  obtain ⟨e,_,he⟩ := S.edges.exists_max_image (fun i => deviation p 0 (X i)) S.ne
  obtain ⟨m,hm⟩ := exists_nat_ge (deviation p 0 (X e))
  refine ⟨m,0,?_⟩
  rw [prob_sum]
  apply le_trans _ hk
  exact sum_nonpos fun i hi => by rw [ite_eq_right (not_lt.mpr ((he i hi).trans hm))]

lemma deviation_lt_iff (hd : 0 < d) (p : ℕ) (c : ℤ) (x : ℚ) :
    deviation p c x < d ↔ deviation p c x ≤ ((d-1:ℕ):ℝ) := by
  have h : deviation p c x = (|valVec x p - c| : ℤ) := by
    simp only [deviation,Int.cast_abs,Int.cast_sub]
  rw [h]
  have hn : (|valVec x p - c| : ℤ) < (d:ℤ) ↔
      (|valVec x p - c| : ℤ) ≤ ((d-1:ℕ):ℤ) := by omega
  exact_mod_cast hn

lemma radius_data (hk : 0 < κ) (h : Tight κ S) (p : ℕ) :
    ∃ (d : ℕ) (c : ℤ), S.μ.expect (deviation p c ∘ X) ≤ 2*d ∧
      (0 < d → S.diffuse κ p d) := by
  let hh := S.fits_some hk.le p
  let d := Nat.find hh
  obtain ⟨c,hc⟩ := Nat.find_spec hh
  refine ⟨d,c,h p c d (by positivity) hc,?_⟩
  intro hd z
  have hf : ¬ S.fits κ p (d-1) := Nat.find_min hh (show d-1 < d by omega)
  have hb : κ < S.μ.prob (fun e => ((d-1:ℕ):ℝ) < deviation p z (X e)) :=
    lt_of_not_ge fun h' => hf ⟨z,h'⟩
  have hp := S.μ.prob_add_prob_not (fun e => ((d-1:ℕ):ℝ) < deviation p z (X e))
  have he : (fun e => deviation p z (X e) < (d:ℝ)) =
      (fun e => ¬ ((d-1:ℕ):ℝ) < deviation p z (X e)) := by
    funext e
    exact propext ((deviation_lt_iff hd p z _).trans not_lt.symm)
  rw [he]
  linarith

lemma fixed_zero (h : S.μ.expect (deviation p c ∘ X) ≤ 0) {e : Edge}
    (he : e ∈ S.edges) : valVec (X e) p = c := by
  have hm : S.μ.w e * deviation p c (X e) ≤ S.μ.expect (deviation p c ∘ X) :=
    single_le_sum (f := fun i => S.μ.w i * deviation p c (X i))
      (fun i _ => mul_nonneg (S.μ.w_nonneg i) (abs_nonneg _)) he
  have hd : deviation p c (X e) ≤ 0 := nonpos_of_mul_nonpos_right (hm.trans h) (S.positive he)
  have hh := sub_eq_zero.mp (abs_nonpos_iff.mp hd)
  exact_mod_cast hh

def support (S : Cloud) := S.edges.biUnion fun e => (valVec (X e)).support

lemma support_prime (S : Cloud) (p : ℕ) (hp : p ∈ S.support) : p.Prime := by
  obtain ⟨e,_,h⟩ := mem_biUnion.mp hp
  have hh := Finsupp.mem_support_iff.mp h
  by_contra hn
  exact hh (by simp [valVec_apply,hn])

lemma off_support (S : Cloud) {p : ℕ} (hp : p ∉ S.support)
    {e : Edge} (he : e ∈ S.edges) : valVec (X e) p = 0 := by
  by_contra h
  exact hp (mem_biUnion.mpr ⟨e,he,Finsupp.mem_support_iff.mpr h⟩)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceCoordinateRadius

/- Erdos52/EndpointScale.lean -/
section SourceEndpointScale
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! The support, log-weighted widths and a common center extracted
from tightness. A single first moment pays for all coordinates. -/

namespace Cloud

def distance (P : Moduli) (c : ℕ → ℤ) (x : ℚ) :=
  ∑ p ∈ P.places, deviation p (c p) x * Real.logb 2 p

structure Scale (S : Cloud) (κ : ℝ) (P : Moduli) (c : ℕ → ℤ) : Prop where
  off : ∀ p ∉ P.places, ∀ e ∈ S.edges, valVec (X e) p = c p
  wild : ∀ p ∈ P.places, S.diffuse κ p (P.digits p)
  moment : S.μ.expect (distance P c ∘ X) ≤ 2*P.total

variable {S : Cloud} {κ : ℝ} {P : Moduli} {c : ℕ → ℤ}

lemma distance_nn (P : Moduli) (c : ℕ → ℤ) (x : ℚ) : 0 ≤ distance P c x :=
  sum_nonneg fun p hp => mul_nonneg (abs_nonneg _)
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast (P.prime _ hp).one_lt.le))

lemma moment_sum (S : Cloud) (P : Moduli) (c : ℕ → ℤ)
    (h : ∀ p ∈ P.places, S.μ.expect (deviation p (c p) ∘ X) ≤ 2*P.digits p) :
    S.μ.expect (distance P c ∘ X) ≤ 2*P.total := by
  unfold FinDist.expect Moduli.total
  simp only [Function.comp_apply,distance,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ p by exact_mod_cast (P.prime _ hp).one_lt.le)
  have hh := mul_le_mul_of_nonneg_right (h p hp) hl
  unfold FinDist.expect at hh
  simp only [Moduli.wt,← mul_assoc,← sum_mul]
  exact hh

theorem scale_of_tight (hk : 0 < κ) (h : Tight κ S)
    (hx : ∃ i ∈ S.edges, ∃ j ∈ S.edges, X i ≠ X j) :
    ∃ (P : Moduli) (c : ℕ → ℤ), S.Scale κ P c := by
  choose d c hm hd using radius_data hk h
  let places := S.support.filter fun p => 0 < d p
  let a := fun p => if p ∈ S.support then c p else 0
  have hoff (p : ℕ) (hp : p ∉ places) (e : Edge) (he : e ∈ S.edges) :
      valVec (X e) p = a p := by
    by_cases h' : p ∈ S.support
    · have hz : d p = 0 := Nat.eq_zero_of_not_pos fun hpos => hp (mem_filter.mpr ⟨h',hpos⟩)
      rw [show a p = c p from ite_eq_left h']
      exact fixed_zero ((hm p).trans_eq (by rw [hz,Nat.cast_zero,mul_zero])) he
    · rw [show a p = 0 from ite_eq_right h']
      exact S.off_support h' he
  have hne : places.Nonempty := by
    by_contra he
    obtain ⟨i,hi,j,hj,hij⟩ := hx
    apply hij
    apply eq_of_valVec_eq_pos (S.pos _ hi).2 (S.pos _ hj).2
    ext p
    have hp : p ∉ places := fun h' => he ⟨_,h'⟩
    exact (hoff _ hp i hi).trans (hoff _ hp j hj).symm
  let P : Moduli := ⟨places,fun p hp => S.support_prime p (mem_filter.mp hp).1,
    hne,d,fun _ hp => (mem_filter.mp hp).2⟩
  refine ⟨P,a,hoff,fun p hp => hd p (P.positive p hp),moment_sum S P a ?_⟩
  intro p hp
  rw [show a p = c p from ite_eq_left (mem_filter.mp hp).1]
  exact hm p

lemma guard_bound (h : S.Scale κ P c) {K₁ : ℝ} (hk : 0 < K₁) :
    S.μ.prob (fun e => K₁*P.total < distance P c (X e)) ≤ 2/K₁ := by
  have hp := P.total_pos
  have hm := h.moment
  rw [le_div_iff₀ hk]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  apply le_trans _ hm
  rw [prob_sum,sum_mul]
  apply sum_le_sum
  intro e _
  dsimp only [Function.comp_apply]
  split
  · next hi => exact mul_le_mul_of_nonneg_left hi.le (S.μ.w_nonneg _)
  · rw [zero_mul]; exact mul_nonneg (S.μ.w_nonneg _) (distance_nn P c _)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceEndpointScale

/- Erdos52/GuardScale.lean -/
section SourceGuardScale
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Restrict to a single high-probability branch before reading the
coordinate. The conditional law retains a fixed fraction of the
original anti-concentration at each place. -/

namespace Cloud

structure BoundedNoise (S : Cloud) (κ L : ℝ) (P : Moduli) (c : ℕ → ℤ) : Prop where
  off : ∀ p ∉ P.places, ∀ e ∈ S.edges, valVec (X e) p = c p
  wild : ∀ p ∈ P.places, S.diffuse κ p (P.digits p)
  radius : ∀ e ∈ S.edges, distance P c (X e) ≤ L*P.total

variable {S : Cloud} {P : Moduli} {κ L : ℝ} {c : ℕ → ℤ} {G : Edge → Bool}

def guard (L : ℝ) (P : Moduli) (c : ℕ → ℤ) (e : Edge) :=
  decide (distance P c (X e) ≤ L*P.total)

lemma guard_law (h : S.Scale κ P c) (hl : 0 < L) :
    (S.μ.map (guard L P c)).w false ≤ 2/L := by
  change S.μ.prob (fun e => guard L P c e = false) ≤ _
  simp only [guard,decide_eq_false_iff_not,not_le]
  exact guard_bound h hl

lemma guard_sum (S : Cloud) (G : Edge → Bool) :
    (S.μ.map G).w true + (S.μ.map G).w false = 1 := by
  have := (S.μ.map G).sum_w_of_superset (subset_univ _)
  simpa only [Fintype.sum_bool] using this

lemma guard_entropy (S : Cloud) (G : Edge → Bool) {η : ℝ} (hη : 0 < η)
    (hp : (S.μ.map G).w false ≤ (η/3)^2) : H S.μ G ≤ η := by
  have he := S.guard_sum G
  rw [H,Rare.bit,← binEntropy_symm,show 1-(S.μ.map G).w true =
    (S.μ.map G).w false by linarith]
  have hx := (S.μ.map G).w_nonneg false
  have hm := binEntropy_le_three_sqrt hx ((S.μ.map G).w_le_one false)
  have hq := Real.sqrt_le_sqrt (le_trans (by
    exact mul_le_of_le_one_right hx (sub_le_self _ hx)) hp)
  rw [Real.sqrt_sq (by positivity)] at hq
  linarith

lemma restrict_prob (S : Cloud) (G : Edge → Bool) (hg : true ∈ (S.μ.map G).supp)
    (A : Edge → Prop) :
    (S.μ.map G).w true * (S.slice G true).μ.prob A ≤ S.μ.prob A := by
  rw [law_slice S G hg,given,dite_eq_left (S.map_pos G hg)]
  unfold FinDist.prob
  rw [mul_sum]
  have hsub : ((S.μ.cond (fun i => G i = true) (S.map_pos G hg)).supp.filter A) ⊆
      S.μ.supp.filter A := by
    intro i hi
    simp only [FinDist.cond,mem_filter] at hi ⊢
    exact ⟨hi.1.1,hi.2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := S.μ.w) hsub (fun i _ _ => S.μ.w_nonneg i))
  apply sum_le_sum
  intro i hi
  simp only [FinDist.cond,mem_filter] at hi
  dsimp only [FinDist.cond]
  rw [ite_eq_left hi.1.2]
  exact (mul_div_cancel₀ _ (S.map_pos G hg).ne').le

lemma guard_noise (h : S.Scale κ P c) (hk : κ < 1)
    (hp : (S.μ.map (guard L P c)).w false ≤ κ/2) :
    true ∈ (S.μ.map (guard L P c)).supp ∧ (1/2:ℝ) ≤ (S.μ.map (guard L P c)).w true ∧
      (S.slice (guard L P c) true).BoundedNoise (κ/2) L P c := by
  let G := guard L P c
  have h₁ := S.guard_sum (guard L P c)
  have h₂ : 1/2 ≤ (S.μ.map G).w true := by unfold G;linarith
  have hg : true ∈ (S.μ.map G).supp := by
    by_contra hn
    linarith [(S.μ.map G).w_zero_of_not_mem true hn]
  refine ⟨hg,h₂,fun p h₀ e he => h.off p h₀ e (S.slice_sub G hg he),?_,?_⟩
  · intro p h₀ z
    have hw := h.wild p h₀ z
    apply le_of_mul_le_mul_left _ (show 0 < (S.μ.map G).w true by linarith)
    apply (S.restrict_prob G hg _).trans
    apply hw.trans
    have hh : 1-κ/2 ≤ (S.μ.map G).w true := by unfold G;linarith
    nlinarith [sq_nonneg κ]
  · intro e he
    rw [S.slice_edges _ hg] at he
    simp only [mem_filter] at he
    exact of_decide_eq_true he.2

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceGuardScale

/- Erdos52/BoundedSampling.lean -/
section SourceBoundedSampling
/-! The remaining row problem on a uniformly bounded noise cloud.
The exceptional coordinates, repeated choices and extraction have
already been accounted for in the implication below. -/

open Finset
open scoped BigOperators Classical
namespace Erdos52
open Sample Sample.Protocol Congruence Erdos52.Split

def BoundedSampling : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ κ : ℝ, 0 < κ → κ < 1 →
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ L : ℝ, 1 ≤ L → ∃ C : ℝ, 0 < C ∧
      ∀ (S : Cloud) (u : Key) (P : Moduli) (c : ℕ → ℤ), S.BoundedNoise κ L P c →
      ∃ P' : Moduli, ∀ p, ∀ hp : p ∈ P'.places, ∃ (v k : Key) (B : Edge → ℕ),
        S.Eligible δ C u v k ⟨P',p,hp⟩ B ∧ η ≤ S.net ε u v k B

lemma guard_price {κ η : ℝ} (hk : 0 < κ) (hη : 0 < η) :
    ∃ L : ℝ, 1 ≤ L ∧ 2/L ≤ κ/2 ∧ 2/L ≤ (η/2/3)^2 := by
  let L := max 1 (max (2/(κ/2)) (2/(η/2/3)^2))
  have hl : 1 ≤ L := le_max_left _ _
  have hl' : 0 < L := by linarith
  obtain ⟨h,h'⟩ := max_le_iff.mp (show max (2/(κ/2)) (2/(η/2/3)^2) ≤ L from le_max_right _ _)
  refine ⟨L,hl,(div_le_iff₀ hl').mpr ?_,(div_le_iff₀ hl').mpr ?_⟩
  · rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp h
  · rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp h'

theorem stable_of_bounded (hb : BoundedSampling) : StableSampling := by
  intro ε he he'
  obtain ⟨κ,hκ,hκ',h⟩ := stable_tails he he'
  obtain ⟨δ,η,hδ,hη,hq⟩ := hb ε he he' (κ/2) (by positivity) (by linarith)
  obtain ⟨L,hL,hL₁,hL₂⟩ := guard_price hκ hη
  obtain ⟨C,hC,hrow⟩ := hq L hL
  refine ⟨δ,C,hδ,hC,?_⟩
  intro S u hs hx
  obtain ⟨i,hi,j,hj,_,hx⟩ := hx
  obtain ⟨P,c,hp⟩ := Cloud.scale_of_tight hκ (h S u hs) ⟨i,hi,j,hj,hx⟩
  let G := Cloud.guard L P c
  have hcost : (S.μ.map G).w false ≤ 2/L := Cloud.guard_law hp (by linarith)
  obtain ⟨hg,hg',hgood⟩ := Cloud.guard_noise hp hκ' (hcost.trans hL₁)
  have hH := S.guard_entropy G (by positivity : 0 < η/2) (hcost.trans hL₂)
  obtain ⟨P',hP'⟩ := hrow _ u P c hgood
  refine ⟨P',G,fun _ _ _ _ he => congrArg
    (fun x => decide (Cloud.distance P c x ≤ L*P.total)) he,hg,?_⟩
  intro p hp
  obtain ⟨v,k,B,ht,hnet⟩ := hP' p hp
  refine ⟨v,k,B,ht,hH.trans ?_⟩
  exact (by rw [show η/2 = (1/2)*η by ring]
            exact mul_le_mul hg' hnet hη.le (by linarith))

theorem integer_sum_product_of_bounded_and_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation)
    (hs : BoundedSampling) : IntegerSumProduct :=
  integer_sum_product_of_stable_and_geometry gp hl (stable_of_bounded hs)

end Erdos52
end SourceBoundedSampling

/- Erdos52/ConditionedCost.lean -/
section SourceConditionedCost
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Combining a key with different subkeys on different fibers.
The entropy costs are averaged with the exact probabilities of the
parent key. Both equalities apply to arbitrary finite observables. -/

lemma uncertain_mean {Ω A B D : Type} (μ : FinDist Ω)
    (a : Ω → A) (b : Ω → B) (d : Ω → D) :
    (μ.map d).expect (fun t => uncertainty (given μ d t) a b) =
      uncertainty μ a (pair b d) := by
  simp only [uncertainty,expect_sub,mean]
  have h : H μ (pair (pair a b) d) = H μ (pair a (pair b d)) := by
    apply same_H
    intro _ _ _ _
    simp only [pair,Prod.mk.injEq,and_assoc]
  rw [h]
  ring

def combine {A : Type} [Encodable A] (f : ℚ → A) (g : A → Key) : Key :=
  fun i => Nat.pair (Encodable.encode (f i)) (g (f i) i)

lemma combine_eq {A : Type} [Encodable A] {f : ℚ → A} {g : A → Key} {i j : ℚ} :
    combine f g i = combine f g j ↔ f i = f j ∧ g (f i) i = g (f j) j := by
  rw [combine,combine,Nat.pair_eq_pair,Encodable.encode_injective.eq_iff]

namespace Cloud
variable {A : Type} [Encodable A] (S : Cloud) (f : ℚ → A) (g : A → Key)

def loss (S : Cloud) (ε : ℝ) (f : ℚ → A) :=
  uncertainty S.μ (f ∘ R) Y - ε * H S.μ (f ∘ R)

def fee (S : Cloud) (ε : ℝ) (u v : Key) :=
  uncertainty S.μ (K v) (pair Y (K u)) - ε * S.charge u v

lemma on_cell {x : A} (hx : x ∈ (S.μ.map (f ∘ R)).supp) :
    mirrors (given S.μ (f ∘ R) x) (K (combine f g)) (K (g x)) := by
  intro i hi j hj
  have hi' : f (R i) = x := ((given_mem S.μ _ (S.map_pos _ hx)).mp hi).2
  have hj' : f (R j) = x := ((given_mem S.μ _ (S.map_pos _ hx)).mp hj).2
  change combine f g (R i) = combine f g (R j) ↔ g x (R i) = g x (R j)
  rw [combine_eq,hi',hj',and_iff_right rfl]

lemma mean_loss (ε : ℝ) :
    (S.μ.map (f ∘ R)).expect (fun x => (S.slice (f ∘ R) x).loss ε (g x)) =
    uncertainty S.μ (K (combine f g)) (pair Y (f ∘ R)) -
      ε*uncertainty S.μ (K (combine f g)) (f ∘ R) := by
  have he : uncertainty S.μ (K (combine f g)) (f ∘ R) =
      (S.μ.map (f ∘ R)).expect (fun x => H (given S.μ (f ∘ R) x) (K (combine f g))) :=
    (mean _ _ _).symm
  rw [← uncertain_mean,he,
    ← FinDist.expect_const_mul,← expect_sub]
  apply sum_congr rfl
  intro x hx
  dsimp only [loss]
  rw [S.law_slice _ hx]
  have hm := S.on_cell f g hx
  have h1 := same_H hm
  have h2 : H (given S.μ (f ∘ R) x) (pair (K (combine f g)) Y) =
      H (given S.μ (f ∘ R) x) (pair (K (g x)) Y) := by
    apply same_H
    intro i hi j hj
    simp only [pair,Prod.mk.injEq,hm i hi j hj]
  unfold uncertainty
  rw [h1,h2]
  rfl

lemma merge_loss (ε : ℝ) :
    S.loss ε (combine f g) = S.loss ε f +
      (S.μ.map (f ∘ R)).expect (fun x => (S.slice (f ∘ R) x).loss ε (g x)) := by
  rw [mean_loss]
  have h1 : H S.μ (pair (K (combine f g)) (f ∘ R)) = H S.μ (K (combine f g)) := by
    apply same_H
    intro i _ j _
    simp only [pair,Prod.mk.injEq]
    exact ⟨And.left,fun h => ⟨h,(combine_eq.mp h).1⟩⟩
  have h2 : H S.μ (pair (K (combine f g)) (pair Y (f ∘ R))) =
      H S.μ (pair (K (combine f g)) Y) := by
    apply same_H
    intro i _ j _
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(combine_eq.mp h.1).1⟩⟩
  unfold loss uncertainty
  rw [h1,h2,flip_H S.μ Y (f ∘ R)]
  change H S.μ (pair (K (combine f g)) Y) - H S.μ Y -
    ε * H S.μ (K (combine f g)) = _
  ring

lemma fee_mean (u : Key) (g : ℕ → Key) (ε : ℝ) :
    S.fee ε u (combine u g) =
      (S.μ.map (K u)).expect (fun x => (S.slice (K u) x).loss ε (g x)) := by
  rw [fee,charge_as_uncertainty]
  exact (S.mean_loss u g ε).symm

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceConditionedCost

/- Erdos52/ClusterJoin.lean -/
section SourceClusterJoin
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Finite partition recursion. The relation records the geometric
guarantee required within a label class. -/
namespace Cloud

variable {A : Type} {S V : Cloud} {ε τ : ℝ}
  {rel : ℚ → ℚ → Prop}

def fine (S : Cloud) (rel : ℚ → ℚ → Prop) (v : Key) :=
  ∀ i ∈ S.labels, ∀ j ∈ S.labels, v i = v j → rel i j

def cluster (S : Cloud) (rel : ℚ → ℚ → Prop) (ε τ : ℝ) :=
  ∃ v : Key, S.fine rel v ∧ S.loss ε v ≤ τ

lemma constant_H {f : Edge → A}
    (h : ∀ i ∈ S.edges, ∀ j ∈ S.edges, f i = f j) : H S.μ f = 0 := by
  obtain ⟨i,hi⟩ := S.ne
  have hs : (S.μ.map f).supp ⊆ {f i} := by
    intro y hy
    simp only [FinDist.map,mem_image] at hy
    obtain ⟨j,hj,rfl⟩ := hy
    exact mem_singleton.mpr (h j hj i hi)
  apply le_antisymm _ (entropy_nonneg _)
  simpa only [H,card_singleton,Nat.cast_one,Real.logb_one] using
    entropy_le_log2_card_of_subset _ hs

lemma trivial_cluster (h : ∀ i ∈ S.labels, ∀ j ∈ S.labels, rel i j)
    (ht : 0 ≤ τ) : S.cluster rel ε τ := by
  let f : Key := fun _ => 0
  refine ⟨f,fun i hi j hj _ => h i hi j hj,?_⟩
  have h0 : H S.μ (f ∘ R) = 0 := constant_H (fun _ _ _ _ => rfl)
  rw [loss,h0,mul_zero,sub_zero]
  exact (uncertainty_le _ _ _).trans (h0.le.trans ht)

lemma slice_label (f : ℚ → A) {x : A} (hx : x ∈ (S.μ.map (f ∘ R)).supp)
    {i : ℚ} (hi : i ∈ S.labels) (he : f i = x) : i ∈ (S.slice (f ∘ R) x).labels := by
  unfold labels
  rw [slice_edges _ _ hx]
  obtain ⟨e,he',rfl⟩ := mem_image.mp hi
  exact mem_image_of_mem _ (mem_filter.mpr ⟨he',he⟩)

lemma label_of_slice (f : ℚ → A) {x : A} (hx : x ∈ (S.μ.map (f ∘ R)).supp)
    {i : ℚ} (hi : i ∈ (S.slice (f ∘ R) x).labels) : i ∈ S.labels ∧ f i = x := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  rw [slice_edges _ _ hx] at he
  obtain ⟨he,h⟩ := mem_filter.mp he
  exact ⟨mem_image_of_mem _ he,h⟩

variable [Encodable A]

lemma combined_fine (f : ℚ → A) (g : A → Key)
    (h : ∀ x ∈ (S.μ.map (f ∘ R)).supp, (S.slice (f ∘ R) x).fine rel (g x)) :
    S.fine rel (combine f g) := by
  intro i hi j hj he
  have hx : f i ∈ (S.μ.map (f ∘ R)).supp := by
    obtain ⟨e,hmem,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ hmem
  obtain ⟨he₁,he₂⟩ := combine_eq.mp he
  rw [← he₁] at he₂
  exact h _ hx i (slice_label _ hx hi rfl) j (slice_label _ hx hj he₁.symm) he₂

lemma cluster_step (f : ℚ → A) (r : A → ℝ)
    (h : ∀ x ∈ (S.μ.map (f ∘ R)).supp, (S.slice (f ∘ R) x).cluster rel ε (r x))
    (hcost : S.loss ε f + (S.μ.map (f ∘ R)).expect r ≤ τ) : S.cluster rel ε τ := by
  unfold cluster at h
  choose! g hg h' using h
  refine ⟨combine f g,combined_fine f g hg,?_⟩
  rw [merge_loss]
  exact le_trans (add_le_add le_rfl (FinDist.expect_mono _ h')) hcost

lemma cluster_refine (u : Key)
    (h : ∀ V : Cloud, V.edges ⊆ S.edges → V.cluster rel ε τ) :
    ∃ v : Key, consistent S.labels v u ∧ S.fine rel v ∧ S.fee ε u v ≤ τ := by
  have h' (x : ℕ) (hx : x ∈ (S.μ.map (K u)).supp) :=
    h _ (S.slice_sub (K u) hx)
  unfold cluster at h'
  choose! g hg hcost using h'
  refine ⟨combine u g,fun _ _ _ _ he => (combine_eq.mp he).1,combined_fine u g hg,?_⟩
  rw [fee_mean,← (S.μ.map (K u)).expect_const τ]
  exact FinDist.expect_mono _ hcost

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceClusterJoin

/- Erdos52/ClusterRecursion.lean -/
section SourceClusterRecursion
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Split on a predictable bit if possible. Otherwise peel off a
single small-diameter class. The recursive cost of the complement is
discounted by its probability. -/

namespace Cloud
open Bits

variable {S : Cloud} {ε τ : ℝ} {rel : ℚ → ℚ → Prop}

def Core (S : Cloud) (rel : ℚ → ℚ → Prop) (τ : ℝ) :=
  ∃ f : ℚ → Bool, freq S.μ (f ∘ R) ≤ 1/2 ∧ H S.μ (f ∘ R) ≤ τ/2 ∧
    ∀ i ∈ S.labels, ∀ j ∈ S.labels, f i = false → f j = false → rel i j

lemma cheap_split {f : ℚ → Bool} (h : S.loss ε f < 0) :
    ∃ e ∈ S.edges, ∃ b ∈ S.edges, (f ∘ R) e ≠ (f ∘ R) b := by
  by_contra! hn
  have he := constant_H (S := S) (f := f ∘ R) hn
  rw [loss,he,mul_zero,sub_zero] at h
  exact h.not_ge (uncertainty_nn _ _ _)

lemma less_on_true {f : Edge → Bool} (hf : freq S.μ f ≤ 1/2)
    (ht : true ∈ (S.μ.map f).supp) :
    (S.slice f true).edges.card < S.edges.card := by
  unfold freq at hf
  rw [S.slice_prob f ht] at hf
  have hn : (0:ℝ) < S.edges.card := Nat.cast_pos.mpr (card_pos.mpr S.ne)
  have hx := (div_le_iff₀ hn).mp hf
  exact Nat.cast_lt (α := ℝ) |>.mp (by linarith)

theorem cluster_rec (he : 0 ≤ ε) (ht : 0 ≤ τ)
    (hcore : ∀ V : Cloud, V.edges ⊆ S.edges → (∀ f : ℚ → Bool, 0 ≤ V.loss ε f) →
      V.Core rel τ) : S.cluster rel ε τ := by
  suffices h : ∀ n : ℕ, ∀ V : Cloud, V.edges.card = n → V.edges ⊆ S.edges →
      V.cluster rel ε τ from h _ S rfl (Subset.refl _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hsize hv
    by_cases hh : ∀ f : ℚ → Bool, 0 ≤ V.loss ε f
    · obtain ⟨f,hf,hent,hgood⟩ := hcore V hv hh
      apply cluster_step f (fun x => if x then τ else 0)
      · intro x hx
        cases x with
        | false =>
          apply trivial_cluster _ le_rfl
          intro i hi j hj
          obtain ⟨hi',hfi⟩ := label_of_slice f hx hi
          obtain ⟨hj',hfj⟩ := label_of_slice f hx hj
          exact hgood i hi' j hj' hfi hfj
        | true =>
          exact ih _ ((less_on_true hf hx).trans_eq hsize) _ rfl ((V.slice_sub _ hx).trans hv)
      · let ν := V.μ.map (f ∘ R)
        have havg : ν.expect (fun x => if x then τ else 0) = ν.w true * τ := by
          by_cases hm : true ∈ ν.supp
          · unfold FinDist.expect
            rw [sum_eq_single_of_mem true hm]
            · simp
            · intro b _ hb
              cases b
              · simp
              · exact (hb rfl).elim
          · rw [ν.w_zero_of_not_mem true hm,zero_mul]
            apply sum_eq_zero
            intro b hb
            cases b
            · simp
            · exact (hm hb).elim
        change V.loss ε f + ν.expect _ ≤ τ
        rw [havg]
        have hs : ν.w true ≤ 1/2 := hf
        have hc : V.loss ε f ≤ τ/2 :=
          (sub_le_self _ (mul_nonneg he (entropy_nonneg _))).trans ((uncertainty_le _ _ _).trans hent)
        linarith [mul_le_mul_of_nonneg_right hs ht]
    · obtain ⟨f,hf⟩ := not_forall.mp hh
      have hn := cheap_split (lt_of_not_ge hf)
      apply cluster_step f (fun _ => τ)
      · intro x hx
        exact ih _ ((V.slice_smaller _ hn hx).trans_eq hsize) _ rfl ((V.slice_sub _ hx).trans hv)
      · rw [FinDist.expect_const]
        exact add_le_of_nonpos_left (lt_of_not_ge hf).le

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceClusterRecursion

/- Erdos52/MetricClusters.lean -/
section SourceMetricClusters
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! An observation of a label with small metric error gives a partition
into classes of diameter less than two. Its conditional entropy charge
is at most a prescribed constant plus ε times the answer entropy. -/

open Bits
namespace Cloud

variable {A : Type} {S : Cloud} {ε τ ρ : ℝ}

lemma concentration_price (he : 0 < ε) (ht : 0 < τ) :
    ∃ x ρ β : ℝ, 0 < x ∧ x ≤ 1 ∧ 0 < ρ ∧ β ≤ 1/2 ∧ β ≤ (τ/2/3)^2 ∧
      8*x - 2*Real.logb 2 x * ρ ≤ ε*β := by
  let β := min (1/2) ((τ/2/3)^2)
  have hb : 0 < β := by unfold β;positivity
  let x := min (1/2) (ε*β/16)
  have hx : 0 < x := by unfold x;positivity
  have hx' : x ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hl : Real.logb 2 x ≤ 0 := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx hx'
  let ρ := (ε*β/2)/(1-2*Real.logb 2 x)
  have hd : 0 < 1-2*Real.logb 2 x := by linarith
  have hr : 0 < ρ := div_pos (by positivity) hd
  have hh : ρ*(1-2*Real.logb 2 x) = ε*β/2 := div_mul_cancel₀ _ hd.ne'
  refine ⟨x,ρ,β,hx,hx',hr,min_le_left _ _,min_le_right _ _,?_⟩
  linarith [show x ≤ ε*β/16 from min_le_right _ _]

lemma small_true {f : Edge → Bool} (ht : 0 < τ)
    (hm : freq S.μ f ≤ (τ/2/3)^2) : H S.μ f ≤ τ/2 := by
  unfold freq at hm
  have hh := (S.μ.map f).w_nonneg true
  have h := binEntropy_le_three_sqrt hh ((S.μ.map f).w_le_one true)
  have hq := Real.sqrt_le_sqrt ((mul_le_of_le_one_right hh (sub_le_self _ hh)).trans hm)
  rw [Real.sqrt_sq (by positivity)] at hq
  rw [H,Rare.bit]
  linarith

def closeClass (b : ℚ → A) (d : Bits.Dist A) (i j : ℚ) := d (b i) (b j) < 2

theorem metric_cluster (he : 0 < ε) (ht : 0 < τ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (S : Cloud) (u : Key) (b y : ℚ → A) (d : Bits.Dist A),
      Realized d → (∀ i j, 0 ≤ d i j) → (∀ i j k, d i j ≤ d i k + d j k) →
      (∀ e ∈ S.edges, d (b (R e)) (y (Y e)) ≤ ρ) →
      ∃ v : Key, consistent S.labels v u ∧ S.fine (closeClass b d) v ∧ S.fee ε u v ≤ τ := by
  obtain ⟨x,ρ,β,hx,hx',hρ,hβ,hβ',hpr⟩ := concentration_price he ht
  refine ⟨ρ,hρ,?_⟩
  intro S u b y d hd hn htri hdist
  apply cluster_refine
  intro U hU
  apply cluster_rec he.le ht.le
  intro V hV hv
  let a : Edge → Unit := fun _ => ()
  have hrig : Rigid V.μ a (b ∘ R) Y ε := by
    intro f
    have h := hv (f ∘ b)
    exact (mul_le_mul_of_nonneg_left (uncertainty_le _ _ _) he.le).trans (sub_nonneg.mp h)
  obtain ⟨c,hc⟩ := concentration hrig he.le (fun _ h => V.map_pos a h)
    (a := y ∘ Y) (fun _ _ _ _ he => congrArg y he) hx hx' hd hn
  have hnear : V.μ.expect (fun i => min 1 (d ((b ∘ R) i) ((y ∘ Y) i))) ≤ ρ := by
    apply le_trans _ (V.μ.expect_const ρ).le
    exact V.μ.expect_mono fun i hi => (min_le_right _ _).trans (hdist i (hU (hV hi)))
  have hl : Real.logb 2 x ≤ 0 := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hx hx'
  let f : ℚ → Bool := fun i => decide (1 ≤ d (b i) (c ()))
  have hf : freq V.μ (f ∘ R) ≤ β := by
    change freq V.μ (flag d (b ∘ R) (c ∘ a) 1) ≤ β
    rw [freq_flag]
    apply le_of_mul_le_mul_left _ he
    apply hc.trans
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonpos_left hnear (by linarith :
      2*Real.logb 2 x ≤ 0)) _) hpr
  refine ⟨f,hf.trans hβ,small_true ht (hf.trans hβ'),?_⟩
  intro i _ j _ hi hj
  simp only [f,decide_eq_false_iff_not,not_le] at hi hj
  unfold closeClass
  linarith [htri (b i) (b j) (c ())]

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceMetricClusters

/- Erdos52/ScaleMetric.lean -/
section SourceScaleMetric
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! On the active places the metric uses log weights divided by M.
At any other relevant place one unit of disagreement already costs two.
This gives exact support agreement in a class of diameter below two. -/
open Bits
namespace Cloud

abbrev Series := ℕ → ℤ
def powers (x : ℚ) : Series := fun p => valVec x p
def predictPowers (c : Series) (y : ℚ) : Series := powers y - c

def places (S : Cloud) (P : Moduli) :=
  P.places ∪ S.labels.biUnion (fun i => (valVec i).support)

def penalty (P : Moduli) (M : ℝ) (p : ℕ) :=
  if p ∈ P.places then Real.logb 2 p / M else 2

def metric (S : Cloud) (P : Moduli) (M : ℝ) : Bits.Dist Series :=
  fun x y => ∑ p ∈ S.places P, penalty P M p * |(x p : ℝ) - y p|

variable {S : Cloud} {P : Moduli} {M κ L : ℝ} {c : Series}

lemma penalty_nn (P : Moduli) (hM : 0 < M) (p : ℕ) : 0 ≤ penalty P M p := by
  unfold penalty
  split
  · next hp =>
    exact div_nonneg (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast (P.prime _ hp).one_lt.le)) hM.le
  · norm_num

lemma metric_nn (hM : 0 < M) (x y : Series) : 0 ≤ S.metric P M x y :=
  sum_nonneg fun p _ => mul_nonneg (penalty_nn _ hM p) (abs_nonneg _)

lemma metric_tri (hM : 0 < M) (x y z : Series) :
    S.metric P M x y ≤ S.metric P M x z + S.metric P M y z := by
  unfold metric
  rw [← sum_add_distrib]
  exact sum_le_sum fun p _ => scalar_triangle _ (penalty_nn P hM p) _ _ _

lemma realized_metric (S : Cloud) (P : Moduli) (hM : 0 < M) : Realized (S.metric P M) :=
  weighted_distance (A := Series) (B := ℕ) (S.places P) (fun p (x : Series) => x p) (penalty P M) (fun p _ => penalty_nn P hM p)

lemma metric_active (P : Moduli) (M : ℝ) (x y : Series) :
    (∑ p ∈ P.places, penalty P M p * |(x p:ℝ)-y p|) =
      (∑ p ∈ P.places, |(x p:ℝ)-y p| * Real.logb 2 p) / M := by
  rw [sum_div]
  apply sum_congr rfl
  intro p hp
  rw [penalty,ite_eq_left hp]
  ring

lemma metric_approx (h : S.BoundedNoise κ L P c) (M : ℝ) (e : Edge) (he : e ∈ S.edges) :
    S.metric P M (powers (R e)) (predictPowers c (Y e)) = distance P c (X e) / M := by
  have hv (p : ℕ) : (powers (R e) p:ℝ) - predictPowers c (Y e) p =
      (c p:ℝ) - valVec (X e) p := by
    have hy : valVec (Y e) = valVec (R e) + valVec (X e) :=
      valVec_mul (S.pos _ he).1.ne' (S.pos _ he).2.ne'
    simp only [predictPowers,powers,Pi.sub_apply,hy,Finsupp.add_apply,Int.cast_sub,Int.cast_add]
    ring
  unfold metric
  rw [← sum_subset (show P.places ⊆ S.places P from subset_union_left) (by
    intro p _ hp
    rw [hv,h.off p hp e he,sub_self,abs_zero,mul_zero]),metric_active]
  unfold distance
  apply congrArg (· / M)
  apply sum_congr rfl
  intro p _
  rw [hv,abs_sub_comm,deviation]

lemma metric_off (hM : 0 < M) {i j : ℚ} (hi : i ∈ S.labels) (hj : j ∈ S.labels)
    (hm : S.metric P M (powers i) (powers j) < 2)
    (p : ℕ) (hp : p ∉ P.places) : valVec i p = valVec j p := by
  by_contra h
  have hm' : p ∈ S.places P := by
    apply mem_union_right
    by_cases he : valVec i p = 0
    · exact mem_biUnion.mpr ⟨j,hj,Finsupp.mem_support_iff.mpr (fun hz => h (he.trans hz.symm))⟩
    · exact mem_biUnion.mpr ⟨i,hi,Finsupp.mem_support_iff.mpr he⟩
  have hle : penalty P M p * |(powers i p:ℝ)-powers j p| ≤ S.metric P M (powers i) (powers j) :=
    single_le_sum (f := fun p => penalty P M p * |(powers i p:ℝ)-powers j p|)
      (fun p _ => mul_nonneg (penalty_nn _ hM _) (abs_nonneg _)) hm'
  rw [penalty,ite_eq_right hp] at hle
  have hh : 1 ≤ |(powers i p:ℝ)-powers j p| := by
    have hh : (1:ℤ) ≤ |valVec i p - valVec j p| := by
      have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
      exact Int.add_one_le_of_lt hpos
    unfold powers
    exact_mod_cast hh
  linarith

lemma label_positive (S : Cloud) {i : ℚ} (hi : i ∈ S.labels) : 0 < i := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact (S.pos _ he).1

lemma metric_within (hM : 0 < M) {i j : ℚ} (hi : i ∈ S.labels) (hj : j ∈ S.labels)
    (hm : S.metric P M (powers i) (powers j) < 2) :
    Within P (2*M/P.total) j i := by
  have hval := valVec_div (S.label_positive hi).ne' (S.label_positive hj).ne'
  refine ⟨fun p hp => ?_,?_⟩
  · rw [hval,Finsupp.sub_apply,metric_off hM hi hj hm _ hp,sub_self]
  · rw [div_mul_cancel₀ _ P.total_pos.ne']
    have hs := sum_le_sum_of_subset_of_nonneg
      (f := fun p => penalty P M p * |(powers i p:ℝ)-powers j p|)
      (show P.places ⊆ S.places P from subset_union_left)
      (fun p _ _ => mul_nonneg (penalty_nn _ hM _) (abs_nonneg _))
    have hh := hs.trans hm.le
    rw [metric_active] at hh
    simpa only [Moduli.size,hval,Finsupp.sub_apply,Int.cast_sub,powers] using (div_le_iff₀ hM).mp hh

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceScaleMetric

/- Erdos52/WithinClusters.lean -/
section SourceWithinClusters
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample
open Refine Congruence Erdos52.Split
noncomputable section
namespace Protocol


/-! Uniform classification by height and support at a bounded-noise
state. Both the diameter and the information charge are independent
of the support size and of the multiplicities of the labels. -/

namespace Cloud
variable {ε τ L : ℝ}

theorem within_clusters (he : 0 < ε) (ht : 0 < τ) (hl : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Cloud) (u : Key) (κ : ℝ) (P : Moduli) (c : ℕ → ℤ), S.BoundedNoise κ L P c →
      ∃ v : Key, consistent S.labels v u ∧
        S.fine (fun i j => Within P C j i) v ∧ S.fee ε u v ≤ τ := by
  obtain ⟨ρ,hρ,h⟩ := metric_cluster (A := Series) he ht
  refine ⟨2*L/ρ,by positivity,?_⟩
  intro S u κ P c hs
  let M := L*P.total/ρ
  have hp := P.total_pos
  have hM : 0 < M := by unfold M;positivity
  have hb (e : Edge) (he : e ∈ S.edges) :
      S.metric P M (powers (R e)) (predictPowers c (Y e)) ≤ ρ := by
    rw [metric_approx hs M e he,div_le_iff₀ hM]
    exact (hs.radius e he).trans_eq (mul_div_cancel₀ _ hρ.ne').symm
  obtain ⟨v,hv,hf,hcost⟩ := h S u powers (predictPowers c) (S.metric P M)
    (S.realized_metric P hM) (metric_nn hM) (metric_tri hM) hb
  refine ⟨v,hv,?_,hcost⟩
  intro i hi j hj he
  rw [show 2*L/ρ = 2*M/P.total by unfold M;field_simp]
  exact metric_within hM hi hj (hf i hi j hj he)

end Cloud

end Protocol
end
end Erdos52.Sample
end SourceWithinClusters

/- Erdos52/IntegerGrid.lean -/
section SourceIntegerGrid
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Grid
open Erdos52.Split
noncomputable section


/-! An integer grid of period w*h. Mark only the initial subinterval
of width w. Equal marks and distance at most w force equal cells.
The mark works on negative integers as well. -/

variable {w h s t i j : ℤ}

def index (w h s i : ℤ) := (i - w*s) / (w*h)
def rem (w h s i : ℤ) := (i - w*s) % (w*h)
def mark (w h s i : ℤ) := decide (rem w h s i < w)

lemma data (hw : 0 < w) (hh : 2 ≤ h) (s i : ℤ) :
    0 ≤ rem w h s i ∧ rem w h s i < w*h ∧
    w*h*index w h s i + rem w h s i = i - w*s := by
  have hp : 0 < w*h := mul_pos hw (by omega)
  exact ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp,Int.mul_ediv_add_emod _ _⟩

lemma span (hw : 0 < w) (hh : 2 ≤ h) (he : index w h s i = index w h s j) :
    |i-j| < w*h := by
  obtain ⟨hi,hi',hi''⟩ := data hw hh s i
  obtain ⟨hj,hj',hj''⟩ := data hw hh s j
  rw [he] at hi''
  rw [abs_lt]
  omega

lemma separated (hw : 0 < w) (hh : 2 ≤ h)
    (he : mark w h s i = mark w h s j) (hij : index w h s i < index w h s j) :
    w < j-i := by
  obtain ⟨hi,hi',hi''⟩ := data hw hh s i
  obtain ⟨hj,hj',hj''⟩ := data hw hh s j
  have hp : 0 < w*h := mul_pos hw (by omega)
  have hstep := mul_le_mul_of_nonneg_left (show index w h s i + 1 ≤ index w h s j by omega) hp.le
  rw [mul_add,mul_one] at hstep
  have h2 := mul_le_mul_of_nonneg_left hh hw.le
  by_cases hsmall : rem w h s j < w
  · have h' : rem w h s i < w := of_decide_eq_true (he.trans (decide_eq_true hsmall))
    omega
  · omega

lemma same (hw : 0 < w) (hh : 2 ≤ h) (he : mark w h s i = mark w h s j)
    (hd : |i-j| ≤ w) : index w h s i = index w h s j := by
  rw [abs_le] at hd
  rcases lt_trichotomy (index w h s i) (index w h s j) with h|h|h
  · have := separated hw hh he h
    omega
  · exact h
  · have := separated hw hh he.symm h
    omega

lemma disjoint (hw : 0 < w) (hh : 2 ≤ h) (hs : 0 ≤ s) (ht : t < h) (hst : s < t)
    (hi : mark w h s i = true) (hj : mark w h t i = true) : False := by
  have hs' : rem w h s i < w := of_decide_eq_true hi
  have ht' : rem w h t i < w := of_decide_eq_true hj
  obtain ⟨h1,_,h2⟩ := data hw hh s i
  obtain ⟨h3,_,h4⟩ := data hw hh t i
  have hp : 0 < w*h := mul_pos hw (by omega)
  have hlow := mul_le_mul_of_nonneg_left (show s+1 ≤ t by omega) hw.le
  have hhigh := mul_le_mul_of_nonneg_left (show t+1 ≤ s+h by omega) hw.le
  rw [mul_add,mul_one] at hlow
  rw [mul_add,mul_add,mul_one] at hhigh
  rcases le_or_gt (index w h s i) (index w h t i) with hle|hgt
  · have := mul_le_mul_of_nonneg_left hle hp.le
    omega
  · have hstep := mul_le_mul_of_nonneg_left
      (show index w h t i + 1 ≤ index w h s i by omega) hp.le
    rw [mul_add,mul_one] at hstep
    omega

end
end Erdos52.Sample.Protocol.Grid
end SourceIntegerGrid

/- Erdos52/GridOffsets.lean -/
section SourceGridOffsets
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Grid
open Erdos52.Split
noncomputable section


/-! The marked intervals for one input have disjoint offsets. Averaging
in a finite law finds a grid with a cheap mark bit. -/

variable {w : ℤ} {h : ℕ} {τ : ℝ}

lemma mark_count (hw : 0 < w) (hh : 2 ≤ h) (i : ℤ) :
    ((range h).filter (fun s : ℕ => mark w h s i = true)).card ≤ 1 := by
  apply card_le_one.mpr
  intro s hs t ht
  obtain ⟨hs,h₁⟩ := mem_filter.mp hs
  obtain ⟨ht,h₂⟩ := mem_filter.mp ht
  have hs' := mem_range.mp hs
  have ht' := mem_range.mp ht
  rcases lt_trichotomy s t with hst|he|hst
  · exact (disjoint hw (by omega) (by omega) (by omega) (by omega) h₁ h₂).elim
  · exact he
  · exact (disjoint hw (by omega) (by omega) (by omega) (by omega) h₂ h₁).elim

lemma price (ht : 0 < τ) :
    ∃ h : ℕ, 2 ≤ h ∧ 1 ≤ (h:ℝ)*(τ/2/3)^2 := by
  obtain ⟨n,hn⟩ := exists_nat_ge (1/(τ/2/3)^2)
  refine ⟨n+2,by omega,?_⟩
  exact (div_le_iff₀ (by positivity)).mp (hn.trans (Nat.cast_le.mpr (by omega)))

lemma offset (S : Cloud) (f : Edge → ℤ) (hw : 0 < w) (hh : 2 ≤ h)
    (ht : 0 < τ) (hprice : 1 ≤ (h:ℝ)*(τ/2/3)^2) :
    ∃ s : ℤ, H S.μ (fun i => mark w h s (f i)) ≤ τ/2 := by
  let cost := fun s : ℕ => Bits.freq S.μ (fun i => mark w h s (f i))
  have hm : (∑ s ∈ range h, cost s) ≤ 1 := by
    have hcost (s : ℕ) : cost s = ∑ i ∈ S.μ.supp,
        if mark w h s (f i) = true then S.μ.w i else 0 := by
      change S.μ.prob (fun i => mark w h s (f i) = true) = _
      rw [prob_sum]
      apply sum_congr rfl
      intro i _
      by_cases hq : mark w h s (f i) = true <;> simp [hq]
    simp_rw [hcost]
    rw [sum_comm,← S.μ.sum_w]
    apply sum_le_sum
    intro i _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (S.μ.w_nonneg _) (by exact_mod_cast mark_count hw hh (f i))
  have ha : (∑ s ∈ range h, cost s) ≤ ∑ _s ∈ range h, (τ/2/3)^2 := by
    rw [sum_const,nsmul_eq_mul,card_range]
    exact hm.trans hprice
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) ha
  exact ⟨s,Cloud.small_true ht hs⟩

lemma smaller {i j : ℤ} {d : ℕ} (hd : |i-j| < (d:ℤ)) :
    |(i:ℝ) - (j:ℝ)| < (d:ℝ) := by exact_mod_cast hd

lemma diff_bound {a b c d : ℤ} (h : a + b = c + d) : |a-c| = |b-d| := by
  rw [show a-c = d-b by omega,abs_sub_comm]

def precision (h d : ℕ) := (d/(h*h))/4+1

lemma precision_close (h d : ℕ) :
    4*((precision h d:ℤ)-1) ≤ (d/(h*h):ℕ) := by
  unfold precision
  omega

lemma precision_cost (hh : 2 ≤ h) (d : ℕ) : d ≤ (4*h*h) * precision h d := by
  have hh' : 0 < h*h := Nat.mul_pos (by omega) (by omega)
  have h1 := Nat.lt_div_mul_add (a := d) hh'
  have h2 := Nat.mul_le_mul_right (h*h) (show d/(h*h)+1 ≤ 4*precision h d by
    unfold precision;omega)
  nlinarith

end
end Erdos52.Sample.Protocol.Grid
end SourceGridOffsets

/- Erdos52/GridPair.lean -/
section SourceGridPair
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Grid
open Erdos52.Split Erdos52.Congruence
noncomputable section


/-! Two staggered integer grids. One correction bit on either side
suffices. At small widths we use exact responses and constant bits. -/

def vr (p : ℕ) (i : ℚ) := valVec i p

structure Pair (S : Cloud) (p d h : ℕ) (τ : ℝ) where
  tag : ℤ → Bool
  response : ℤ → ℤ
  cell : ℤ → ℤ
  check : ℤ → Bool
  low : H S.μ (fun e => tag (vr p (R e))) ≤ τ/2
  low' : H S.μ (fun e => check (vr p (X e))) ≤ τ/2
  same_response : ∀ i j, tag i = tag j →
    |i-j| ≤ 4*((precision h d:ℤ)-1) → response i = response j
  narrow : ∀ b b', cell b = cell b' → |b-b'| < (d:ℤ)
  correct : ∀ i j b b', i+b = j+b' → response i = response j →
    check b = check b' → cell b = cell b'

theorem grids (S : Cloud) (p : ℕ) {d h : ℕ} {τ : ℝ}
    (hd : 0 < d) (hh : 2 ≤ h) (ht : 0 < τ) (hprice : 1 ≤ (h:ℝ)*(τ/2/3)^2) :
    Nonempty (Pair S p d h τ) := by
  let w : ℤ := (d/(h*h) : ℕ)
  have hw : 0 ≤ w := by unfold w;positivity
  have hh' : (2:ℤ) ≤ h := by exact_mod_cast hh
  rcases hw.eq_or_lt with h0|hw
  · have hbit : H S.μ (fun _ => false) ≤ τ/2 :=
      (Cloud.constant_H (S := S) (f := fun _ => false) (fun _ _ _ _ => rfl)).le.trans
        (by positivity)
    refine ⟨⟨fun _ => false,id,id,fun _ => false,hbit,hbit,?_,?_,?_⟩⟩
    · intro i j _ he
      have hd' : |i-j| ≤ w := he.trans (precision_close h d)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (hd'.trans h0.ge))
    · intro i j he
      change i = j at he
      rw [he,sub_self,abs_zero]
      exact_mod_cast hd
    · intro i j b b' he h _
      exact add_left_cancel ((congrArg (· + b) (show i=j from h)).symm.trans he)
  · have hw' : 0 < w*h := mul_pos hw (by omega)
    obtain ⟨s,hs⟩ := offset S (fun e => vr p (R e)) hw hh ht hprice
    obtain ⟨t,ht'⟩ := offset S (fun e => vr p (X e)) hw' hh ht hprice
    refine ⟨⟨mark w h s,index w h s,index (w*h) h t,mark (w*h) h t,hs,ht',?_,?_,?_⟩⟩
    · intro i j he hd'
      exact same hw hh' he (hd'.trans (precision_close h d))
    · intro i j he
      apply (span hw' hh' he).trans_le
      unfold w
      rw [mul_assoc]
      exact_mod_cast Nat.div_mul_le_self d (h*h)
    · intro i j b b' he h₁ h₂
      apply same hw' hh' h₂
      rw [← diff_bound he]
      exact (span hw hh' h₁).le

def scaled (P : Moduli) (h : ℕ) : Moduli where
  places := P.places
  prime := P.prime
  some_place := P.some_place
  digits p := precision h (P.digits p)
  positive := fun _ _ => Nat.succ_pos _

lemma scaled_price (P : Moduli) {h : ℕ} (hh : 2 ≤ h) :
    P.total ≤ (4*(h:ℝ)*h)*(scaled P h).total := by
  unfold Moduli.total
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hc := Nat.cast_le (α := ℝ) |>.mpr (precision_cost hh (P.digits p))
  push_cast at hc
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ p by exact_mod_cast (P.prime _ hp).one_lt.le)
  unfold Moduli.wt
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc hl

lemma scaled_within {P : Moduli} {h : ℕ} (hh : 2 ≤ h) {C : ℝ} (hc : 0 ≤ C)
    {i j : ℚ} (hw : Within P C j i) : Within (scaled P h) (C*(4*h*h)) j i := by
  refine ⟨hw.1,hw.2.trans ?_⟩
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (scaled_price P hh) hc

end
end Erdos52.Sample.Protocol.Grid
end SourceGridPair

/- Erdos52/GridCost.lean -/
section SourceGridCost
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Grid
open Erdos52.Split
noncomputable section


/-! Paying for the label mark, and recovering the endpoint cell from
the final label response, Y and one cheap correction bit. -/

open Erdos52.Congruence
variable {S : Cloud} {u v : Key} {p d h : ℕ} {ε τ : ℝ}

lemma correction {A B D : Type} (S : Cloud) (a : Edge → A) (b : Edge → B)
    (z : Edge → D) (hc : ∀ i ∈ S.edges, ∀ j ∈ S.edges, z i = z j → b i = b j → a i = a j) :
    uncertainty S.μ a z ≤ H S.μ b := by
  apply le_trans _ (uncertainty_le S.μ b z)
  unfold uncertainty
  refine sub_le_sub ?_ le_rfl
  exact determined _ _ _ (fun i hi j hj h => Prod.ext
    (hc i hi j hj (Prod.mk.inj h).2 (Prod.mk.inj h).1) (Prod.mk.inj h).2)

lemma fee_eq (h : consistent S.labels v u) :
    S.fee ε u v = H S.μ (pair Y (K v)) - H S.μ (pair Y (K u)) -
      ε * (H S.μ (K v) - H S.μ (K u)) := by
  rw [Cloud.fee,Cloud.charge_eq h,Cloud.more_info h]

lemma fee_add {k : Key} (hu : consistent S.labels v u) (hv : consistent S.labels k v) :
    S.fee ε u k = S.fee ε u v + S.fee ε v k := by
  have hh : consistent S.labels k u :=
    fun i hi j hj he => hu i hi j hj (hv i hi j hj he)
  rw [fee_eq hh,fee_eq hu,fee_eq hv]
  ring

namespace Pair
variable (D : Pair S p d h τ)

def pay (v : Key) : Key := refineKey v (fun i => D.tag (vr p i))
def out (v : Key) : Key := refineKey (D.pay v) (fun i => D.response (vr p i))
def ask (e : Edge) : ℕ := Encodable.encode (D.cell (vr p (X e)))

lemma paid (v : Key) : consistent S.labels (D.pay v) v :=
  fun _ _ _ _ he => ((refine_iff _ _ _ _).mp he).1

lemma response_key (v : Key) : consistent S.labels (D.out v) (D.pay v) :=
  fun _ _ _ _ he => ((refine_iff _ _ _ _).mp he).1

lemma tag_charge (he : 0 ≤ ε) (v : Key) : S.fee ε v (D.pay v) ≤ τ/2 := by
  have hh : 0 ≤ S.charge v (D.pay v) := by
    rw [Cloud.charge_as_uncertainty];exact uncertainty_nn _ _ _
  apply le_trans (sub_le_self _ (mul_nonneg he hh))
  apply le_trans _ D.low
  apply correction
  intro i _ j _ hz hb
  exact (refine_iff v (fun x => D.tag (vr p x)) (R i) (R j)).mpr ⟨(Prod.mk.inj hz).2,hb⟩

lemma ask_correct (v : Key) :
    uncertainty S.μ D.ask (pair Y (K (D.out v))) ≤ τ/2 := by
  apply le_trans _ D.low'
  apply correction
  intro i hi j hj hz hb
  obtain ⟨hy,hk⟩ := Prod.mk.inj hz
  have hp (e : Edge) (he : e ∈ S.edges) : vr p (R e) + vr p (X e) = vr p (Y e) := by
    have heq : valVec (Y e) = valVec (R e) + valVec (X e) :=
      valVec_mul (S.pos _ he).1.ne' (S.pos _ he).2.ne'
    rw [vr,vr,vr,heq,Finsupp.add_apply]
  have hadd := (hp i hi).trans ((congrArg (vr p) hy).trans (hp j hj).symm)
  exact congrArg Encodable.encode
    (D.correct _ _ _ _ hadd ((refine_iff (D.pay v) (fun x => D.response (vr p x)) (R i) (R j)).mp hk).2 hb)

lemma responds (v : Key) {i j : ℚ} (he : D.pay v i = D.pay v j)
    (hc : |vr p i - vr p j| ≤ 4*((precision h d:ℤ)-1)) :
    D.out v i = D.out v j :=
  (refine_iff _ _ _ _).mpr ⟨he,D.same_response _ _ ((refine_iff _ _ _ _).mp he).2 hc⟩

end Pair

end
end Erdos52.Sample.Protocol.Grid
end SourceGridCost

/- Erdos52/GridGain.lean -/
section SourceGridGain
open Finset
open scoped BigOperators Classical
namespace Erdos52.Sample.Protocol.Grid
open Erdos52.Split
noncomputable section


/-! The narrow endpoint cells give both a worst-case depth bound and
a lower bound on the information carried by a row. -/
open Erdos52.Congruence

def drop (κ : ℝ) := -Real.logb 2 (1-κ)

lemma drop_pos {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1) : 0 < drop κ :=
  neg_pos.mpr (Real.logb_neg (by norm_num) (by linarith) (by linarith))

namespace Pair
variable {S : Cloud} {u v : Key} {p d h : ℕ} {ε τ κ C : ℝ}
    (D : Pair S p d h τ)

lemma cell_bound (hd : S.diffuse κ p d)
    (b : ℕ) (hb : b ∈ (S.μ.map D.ask).supp) :
    (S.μ.map D.ask).w b ≤ 1 - κ := by
  simp only [FinDist.map,mem_image] at hb
  obtain ⟨i,_,rfl⟩ := hb
  change S.μ.prob (fun e => D.ask e = D.ask i) ≤ _
  apply le_trans _ (hd (vr p (X i)))
  apply prob_mono
  intro e _ he
  exact smaller (D.narrow _ _ (Encodable.encode_injective he))

lemma drop_bound (hd : S.diffuse κ p d)
    (b : ℕ) (hb : b ∈ (S.μ.map D.ask).supp) :
    (S.slice D.ask b).height + drop κ ≤ S.height := by
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (S.map_pos D.ask hb) (D.cell_bound hd b hb)
  rw [S.slice_prob D.ask hb,Real.logb_div
      (Nat.cast_pos.mpr (card_pos.mpr (S.slice D.ask b).ne)).ne'
      (Nat.cast_pos.mpr (card_pos.mpr S.ne)).ne'] at hh
  unfold Cloud.height drop
  linarith

lemma entropy_bound (hd : S.diffuse κ p d) : drop κ ≤ H S.μ D.ask := by
  have hb : (S.μ.map D.ask).expect (fun _ => drop κ) = drop κ := FinDist.expect_const _ _
  rw [← hb,H,entropy]
  apply sum_le_sum
  intro b hb
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (S.map_pos D.ask hb) (D.cell_bound hd b hb)
  rw [negMulLog2_of_pos (S.map_pos D.ask hb)]
  dsimp only [drop]
  linarith [mul_le_mul_of_nonneg_left hh ((S.μ.map D.ask).w_nonneg b)]

lemma eligible {P : Moduli} (hd : S.diffuse κ p d)
    (hd' : P.digits p = d) (hp : p ∈ P.places) (hh : 2 ≤ h)
    (hc : 0 ≤ C) (hu : consistent S.labels v u)
    (hf : S.fine (fun i j => Within P C j i) v) :
    S.Eligible (drop κ) (C*(4*h*h)) u (D.pay v) (D.out v)
      ⟨scaled P h,p,hp⟩ D.ask := by
  refine ⟨fun i hi j hj he => hu i hi j hj (D.paid v i hi j hj he),
    D.response_key v,fun _ _ _ _ he =>
      congrArg (fun x => Encodable.encode (D.cell (vr p x))) he,D.drop_bound hd,?_⟩
  intro i hi j hj he
  refine ⟨scaled_within hh hc (hf i hi j hj (D.paid v i hi j hj he)),?_⟩
  intro hh
  apply D.responds v he
  rw [vr,vr,valVec_apply_prime _ (P.prime p hp),valVec_apply_prime _ (P.prime p hp),← hd']
  exact hh

lemma net_bound (hd : S.diffuse κ p d) (hu : consistent S.labels v u) (he : 0 ≤ ε)
    (hcost : S.fee ε u v ≤ τ) :
    ε*drop κ - 2*τ ≤ S.net ε u (D.pay v) (D.out v) D.ask := by
  have hh : S.fee ε u (D.pay v) ≤ τ + τ/2 := by
    rw [fee_add hu (D.paid v)]
    exact add_le_add hcost (D.tag_charge he v)
  unfold Cloud.fee at hh
  unfold Cloud.net
  linarith [D.ask_correct v,info_nn S.μ D.ask R,
    mul_le_mul_of_nonneg_left (D.entropy_bound hd) he]

end Pair

end
end Erdos52.Sample.Protocol.Grid
end SourceGridGain

/- Erdos52/ProvedSampling.lean -/
section SourceProvedSampling
/-! # Sampling and extraction without arithmetic geometry

The choices of the grid, the penalty for rare tests, and the partition
costs have all been made before the final size threshold. No hyperplane
covering or Laurent polynomial estimate is used in sampling. -/
open Finset
open scoped BigOperators Classical
namespace Erdos52
open Sample Sample.Protocol Congruence

theorem bounded_sampling : BoundedSampling := by
  intro ε he _ κ hk hk'
  have hd := Grid.drop_pos hk hk'
  let τ := ε * Grid.drop κ / 4
  have ht : 0 < τ := by unfold τ;positivity
  obtain ⟨h,hh,hprice⟩ := Grid.price ht
  refine ⟨Grid.drop κ,ε*Grid.drop κ/2,hd,by positivity,?_⟩
  intro L hL
  obtain ⟨C,hC,hcluster⟩ := Cloud.within_clusters he ht (by linarith : 0 < L)
  refine ⟨C*(4*h*h),by positivity,?_⟩
  intro S u P c hs
  obtain ⟨v,hu,hfine,hfee⟩ := hcluster S u κ P c hs
  refine ⟨Grid.scaled P h,?_⟩
  intro p hp
  have hp' : p ∈ P.places := hp
  obtain ⟨D⟩ := Grid.grids S p (P.positive p hp') hh ht hprice
  refine ⟨D.pay v,D.out v,D.ask,
    D.eligible (hs.wild p hp') rfl hp' hh hC.le hu hfine,?_⟩
  apply le_trans _ (D.net_bound (hs.wild p hp') hu he.le hfee)
  unfold τ
  exact le_of_eq (by ring)

theorem stable_sampling : StableSampling := stable_of_bounded bounded_sampling

theorem local_sampling : LocalSampling := local_of_stable stable_sampling

theorem row_sampling : RowSampling := rows_of_local local_sampling

theorem block_sampling : BlockSampling := blocks_of_rows row_sampling

/-- Full sampling extraction including the separated pair condition,
uniform transfer for the prescribed rules, and exact valuation records. -/
theorem sampling_extraction : SamplingExtraction := sampling_of_blocks block_sampling

/-- The two remaining arithmetic inputs are both geometric. -/
theorem integer_sum_product_of_geometry
    (gp : CommonPrimeSupportGeneralPosition) (hl : LaurentCancellation) :
    IntegerSumProduct :=
  integer_sum_product_of_sampling_and_geometry gp hl sampling_extraction

end Erdos52
end SourceProvedSampling

/- Erdos52/JointSmoothing.lean -/
section SourceJointSmoothing
/-! # A common coloring for additive and multiplicative coincidences

Both tests hold on the same set of ordered pairs, with a single color
map. All quantities in the statement use the ordinary finite-set operations.
The only inputs are four positive tolerances. -/

open Finset
open scoped BigOperators Classical
namespace Erdos52

/-- Given any positive overlap exponents, color exponent and exceptional
fraction, a sufficiently large set of positive rationals admits simultaneous
control of its sum and product coincidences. The auxiliary volume exponent
and the size threshold are uniform in the set. -/
theorem joint_smoothing (η θ ζ κ : ℝ)
    (hη : 0 < η) (hθ : 0 < θ) (hζ : 0 < ζ) (hκ : 0 < κ) :
    ∃ J N : ℕ, ∀ n ≥ N, ∀ A : Finset ℚ, A.card = n → (∀ x ∈ A, 0 < x) →
      ∃ (T Z : Finset ℚ) (G : Finset (ℚ × ℚ)) (color : ℚ × ℚ → ℕ × ℕ),
        T.Nonempty ∧ Z.Nonempty ∧ (∀ z ∈ Z, 0 < z) ∧
        T.card ≤ n^J ∧ Z.card ≤ n^J ∧ G ⊆ A ×ˢ A ∧
        (((A ×ˢ A) \ G).card : ℝ) ≤ κ * (n : ℝ)^2 ∧
        ((G.image color).card : ℝ) ≤ (n : ℝ)^ζ ∧
        ∀ x ∈ G, ∀ y ∈ G, color x = color y →
          (x.1 + x.2 = y.1 + y.2 →
            (n : ℝ)^(-η) * T.card ≤ ((T ∩ T.image (· + (y.1 - x.1))).card : ℝ)) ∧
          (x.1 * x.2 = y.1 * y.2 →
            (n : ℝ)^(-θ) * Z.card ≤ ((Z ∩ Z.image (y.1 / x.1 * ·)).card : ℝ)) := by
  obtain ⟨J,N,h⟩ := smooth_covers η θ (ζ/2) (κ/2) hη hθ (by positivity) (by positivity)
  refine ⟨J,N+1,?_⟩
  intro n hn A hA hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨T,Z,hT,hZ,hpZ,ht,hz,a,m,ha,hm⟩ := h n (by omega) A hA hp
  let G := (A ×ˢ A) ∩ (a.good ∩ m.good)
  let color := fun x => (a.color x,m.color x)
  have good {x} (hx : x ∈ G) := mem_inter.mp (mem_inter.mp hx).2
  refine ⟨T,Z,G,color,hT,hZ,hpZ,ht,hz,inter_subset_left,?_,?_,?_⟩
  · have hs : (A ×ˢ A) \ G ⊆ ((A ×ˢ A) \ a.good) ∪ ((A ×ˢ A) \ m.good) := by
      intro x hx
      obtain ⟨hx,hbad⟩ := mem_sdiff.mp hx
      by_cases hax : x ∈ a.good
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,fun hmx =>
          hbad (mem_inter.mpr ⟨hx,mem_inter.mpr ⟨hax,hmx⟩⟩)⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hax⟩)
    have hb := (card_le_card hs).trans (card_union_le _ _)
    have hr := (Nat.cast_le (α := ℝ)).mpr hb
    rw [Nat.cast_add] at hr
    exact hr.trans ((add_le_add ha.1 hm.1).trans_eq (by ring))
  · have hs : G.image color ⊆ (a.good.image a.color) ×ˢ (m.good.image m.color) := by
      intro p h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨mem_image_of_mem _ (good hx).1,mem_image_of_mem _ (good hx).2⟩
    have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_card hs)
    rw [card_product,Nat.cast_mul] at hc
    apply hc.trans
    apply (mul_le_mul ha.2 hm.2 (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_add hn',add_halves]
  · intro x hx y hy he
    obtain ⟨hea,hem⟩ := Prod.mk.inj he
    exact ⟨fun hsum => a.same _ (good hx).1 _ (good hy).1 hsum hea,
      fun hprod => (m.same _ (good hx).2 _ (good hy).2 hprod hem).2⟩

end Erdos52
end SourceJointSmoothing

/- Main.lean -/
section SourceMain
/-! # Integer sum–product over ℤ. Reader's entry point

* Erdos52.joint_smoothing is unconditional. Its statement only uses
  ordinary finite sets, cardinalities, real powers and rational arithmetic.
* Erdos52.sampling_extraction discharges the full sampling requirement.
* Erdos52.Review.conditional_sum_product has two explicit hypotheses.
  Its conclusion uses Mathlib's pointwise operations on finite sets.
  This file makes no claim to have proved the two geometric hypotheses.

The checks below run automatically at the end of this file.
-/

open scoped Pointwise
namespace Erdos52.Review

/-- The conditional reduction in ordinary sumset and product-set notation. -/
theorem conditional_sum_product
    (gp : CommonPrimeSupportGeneralPosition)
    (hl : Congruence.LaurentCancellation) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ, A.Nonempty →
        c * (A.card : ℝ)^(2-ε) ≤ max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
  intro ε hε hε'
  obtain ⟨c,hc,h⟩ := integer_sum_product_of_geometry gp hl ε hε hε'
  refine ⟨c,hc,?_⟩
  intro A hA
  have hadd : sumset A = A + A :=
    Finset.ext fun _ => mem_sumset.trans Finset.mem_add.symm
  have hmul : prodset A = A * A :=
    Finset.ext fun _ => mem_prodset.trans Finset.mem_mul.symm
  rw [← hadd,← hmul]
  exact h A hA

end Erdos52.Review

-- The theorem types record the hypotheses. The dependency checks alone
-- cannot determine whether the result is conditional.
#check Erdos52.joint_smoothing
#print axioms Erdos52.joint_smoothing
#check Erdos52.integer_sum_product_of_two_estimates
#print axioms Erdos52.integer_sum_product_of_two_estimates
#print Erdos52.CommonPrimeSupportGeneralPosition
#print Erdos52.Congruence.LaurentCancellation
#print Erdos52.SamplingExtraction
#check Erdos52.sampling_extraction
#print axioms Erdos52.sampling_extraction
#check Erdos52.Review.conditional_sum_product
#print axioms Erdos52.Review.conditional_sum_product
end SourceMain
