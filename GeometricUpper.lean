module

public import GenericField
public import RepChart

@[expose] public section

open Finset Filter OAI.NumberTheory.Vojta.Geometry
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Boundary

open Selector
variable {l r d : ℕ} {A E S : Type} [Fintype A] [Nonempty A] [Field E]
    [CharZero E] [Algebra ℚ E] {u : Ultrafilter S} {f : A → Fin r → Exponent d}
    {P : S → Moduli} {X : S → Rows l r d}

set_option maxHeartbeats 900000 in
lemma from_charts (bound : RationalLogJacobianBound) (s : Selector (flatten f))
    {c : A → ℚ} (hc : ∀ a, c a ≠ 0)
    {C : ℝ} (hb : ∀ t i j, (P t).Bounded C (X t i j))
    (hH : Tendsto (fun t => (P t).total) (u : Filter S) atTop)
    (φ : E →+* Germ (u : Filter S) ℚ) (ev : E → S → ℚ)
    (hev : ∀ a, φ a = (ev a : Germ (u : Filter S) ℚ))
    (hh : ∀ a, ∃ B : ℝ, ∀ᶠ t in (u : Filter S), height (ev a t) ≤ B * (P t).total)
    (x : Slots l r d → E) (hi : AlgebraicIndependent ℚ x)
    (ht : IntermediateField.adjoin ℚ (Set.range x) = ⊤)
    (hx : ∀ j, Rep φ (x j) (fun t => coords (X t) j)) :
    ∀ᶠ t in (u : Filter S),
      (∀ i, (∑ a, term f c (X t i) a) ≠ 0) ∧
      (∑ i, s.bill (P t) (term f c (X t i))) ≤ 2 * (P t).total := by
  obtain ⟨F⟩ := frame hi ht
  let Z := Fin l → Choice A
  let J (z : Z) := ∏ k, s.ratio (atom x (flatten f) c k) (z k)
  have jnz (z : Z) : J z ≠ 0 := prod_ne_zero_iff.mpr fun k _ => s.ratio_ne F hc k (z k)
  have hu := bound S u _ hH E φ ev hev hh _ x hi ht F.base Z
    (s.chart x c) J (fun z => (s.chart_det F hc z).symm) jnz
    (Real.log 2) (Real.log_pos (by norm_num))
  have stage_ev : ∀ᶠ t in (u : Filter S), ∀ k a T, s.stage (term f c (X t k)) a T ≠ 0 :=
    Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun a =>
      Filter.eventually_all.mpr fun T =>
        (rep_stage hx s c k a T).nonzero (s.formal_ne F hc k a T)
  have id_ev : ∀ᶠ t in (u : Filter S), ∀ j, ev (x j) t = coords (X t) j :=
    Filter.eventually_all.mpr fun j => Rep.agree (hev _) (hx j)
  have det_ev : ∀ᶠ t in (u : Filter S), ∀ z : Z,
      ev (J z) t = ∏ k, s.ratio (term f c (X t k)) (z k) :=
    Filter.eventually_all.mpr fun z => Rep.agree (hev _) (rep_det hx s c z)
  filter_upwards [hu,stage_ev,id_ev,det_ev] with t hu' hn hid hj
  constructor
  · intro k
    have hh' := hn k (Classical.arbitrary A) ∅
    rwa [s.start] at hh'
  let y (z : Z) (j : Slots l r d) := ev (s.chart x c z j) t
  have hy (j : Slots l r d) : y (fun _ => none) j = coords (X t) j := hid j
  apply s.settled (P t) _ hn y
  · intro j
    rw [hy]
    exact ((hb t j.1 j.2.1).1 j.2.2).ne'
  · intro p hp j
    rw [hy]
    have he := congrFun ((hb t j.1 j.2.1).2.1 p hp) j.2.2
    change (valVec (coords (X t) j) p : ℚ) = 0 at he
    exact_mod_cast he
  · intro g
    have hv := hu' g
    simp_rw [hj] at hv
    exact hv

set_option maxHeartbeats 600000 in
theorem upper_of_jacobian (bound : RationalLogJacobianBound) : GenericUpper := by
  intro l r d A inst ne f s c hc S u P X C _ hb hH hi
  let H (t : S) := (P t).total
  let x := germCoords u (fun t => coords (X t))
  have hx (j : Slots l r d) : ModerateGerm u H (x j) := by
    refine ⟨fun t => coords (X t) j,rfl,C * Real.log 2,Eventually.of_forall fun t => ?_⟩
    rw [height_eq,Module.finrank_self,Nat.cast_one,div_one]
    exact height_bound (hb t j.1 j.2.1) j.2.2
  let E := IntermediateField.adjoin ℚ (Set.range x)
  obtain ⟨y,ev,hy,ht,hr,he,hh⟩ := select_field H hH x hx hi
  exact from_charts bound s hc hb hH E.val.toRingHom ev he hh y hy ht hr

end
end Erdos52.Jacobian
