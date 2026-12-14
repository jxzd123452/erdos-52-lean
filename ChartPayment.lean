import PrimePlace

open Finset Filter OAI.NumberTheory.Vojta.Geometry
open scoped BigOperators Classical
namespace Erdos52.Jacobian
open Erdos52.Congruence Erdos52.Path
noncomputable section

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Boundary

namespace Selector
variable {I A L : Type} [Fintype A] {e : A → I → ℤ} (s : Selector e)

lemma poly_rat (t : A → ℚ) (a : A) (S : Finset A) :
    s.poly t a S = s.stage t a S := by simp [poly,stage]

lemma win (w : FinPlace ℚ) (t : A → ℚ) (hn : ∀ a S, s.stage t a S ≠ 0) :
    ∃ z : Choice A, s.ratio t z ≠ 0 ∧
      Real.log (w.abv (s.ratio t z)) =
        (s.peak t w.resPrime.val:ℝ) * Real.log w.resPrime.val := by
  rcases s.maximizer t w.resPrime.val with he|⟨a,b,S,hb,hne,he⟩
  · exact ⟨none,one_ne_zero,by simp [ratio,he]⟩
  refine ⟨some ⟨(a,S,b),hb,hne⟩,?_⟩
  simp only [ratio,poly_rat]
  have h := div_ne_zero (hn a (insert b S)) (hn a S)
  let _ : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  refine ⟨h,?_⟩
  rw [log_abv w h,padicValRat.div (hn _ _) (hn _ _),he,gain,Int.cast_sub,Int.cast_sub,neg_sub]

variable [Fintype L]
lemma wins (P : Moduli) (p : ↥P.places) (t : L → A → ℚ)
    (hn : ∀ k a S, s.stage (t k) a S ≠ 0) :
    ∃ z : L → Choice A,
      Real.log ((address P p).abv (∏ k, s.ratio (t k) (z k))) =
        (∑ k, (s.peak (t k) p.val:ℝ)) * Real.log p.val := by
  choose z hz he using fun k => s.win (slot P p) (t k) (hn k)
  refine ⟨z,?_⟩
  change Real.log ((slot P p).abv _) = _
  rw [map_prod,Real.log_prod,sum_mul]
  · apply sum_congr rfl
    intro k _
    simpa only [slot_index] using he k
  · exact fun k _ => (slot P p).abv.pos (hz k) |>.ne'

set_option maxHeartbeats 650000 in
lemma settled {J : Type} (P : Moduli) (t : L → A → ℚ)
    (hn : ∀ k a S, s.stage (t k) a S ≠ 0) (y : (L → Choice A) → J → ℚ)
    (hx : ∀ j, y (fun _ => none) j ≠ 0)
    (hs : ∀ p, p ∉ P.places → ∀ j, valVec (y (fun _ => none) j) p = 0)
    (hu : ∀ f : Place ℚ → L → Choice A, ∑ᶠ v,
      (Real.log (v.abv (∏ k, s.ratio (t k) (f v k))) - charge v (y (f v))) ≤
        Real.log 2 * P.total) :
    (∑ k, s.bill P (t k)) ≤ 2 * P.total := by
  simp only [bill]
  rw [sum_comm]
  simp_rw [← sum_mul]
  let q : (L → Choice A) → ℚ := fun z => ∏ k, s.ratio (t k) (z k)
  let B : ℕ → ℝ := fun p => ∑ k, (s.peak (t k) p:ℝ)
  have pick : ∀ p : ↥P.places, ∃ z : L → Choice A,
      Real.log ((address P p).abv (q z)) = B p.val * Real.log p.val := by
    intro p
    exact s.wins P p t hn
  have he : q (fun _ => none) = 1 := by simp [q,ratio]
  exact payment P B q y _ he hx hs pick hu

end Selector

end
end Erdos52.Jacobian
