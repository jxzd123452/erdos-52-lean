import FlagChart
import MaskBudget
import RowHeight

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
variable {I E : Type} [Field E] {l r : ℕ}
    {x : Fin l → Fin r → E}

/-! Keep the original support and height scale fixed as we vary the
finite set of functions to specialize. -/
structure Scene (x : Fin l → Fin r → E) where
  φ : E →+* World
  ev : E → ℕ → ℚ
  P : ℕ → Finset ℕ
  H : ℕ → ℝ
  rep : ∀ a, φ a = (ev a : World)
  primes : ∀ n p, p ∈ P n → p.Prime
  lim : Tendsto H (U : Filter ℕ) atTop
  moderate : ∀ a, ∃ C : ℝ, ∀ᶠ n in (U : Filter ℕ), height (ev a n) ≤ C * H n
  units : ∀ᶠ n in (U : Filter ℕ), ∀ i j p, p ∉ P n → valVec (ev (x i j) n) p = 0

namespace Scene
variable (D : Scene x)

def mass (a : Fin l → E) (n : ℕ) := ∑ i, height (D.ev (a i) n)

lemma represents (a : E) : Rep D.φ a (D.ev a) := D.rep a

lemma eq_zero : ∀ᶠ n in (U : Filter ℕ), D.ev 0 n = 0 :=
  (is_eval D.rep).zero
lemma eq_one : ∀ᶠ n in (U : Filter ℕ), D.ev 1 n = 1 :=
  (is_eval D.rep).one

lemma masked_ev (z : Fin l → E) (m : Mask l) :
    ∀ᶠ n in (U : Filter ℕ), D.ev (masked z m) n = masked (fun i => D.ev (z i) n) m := by
  let f (n : ℕ) (i : Fin l) := if m i = true ∧ z i ≠ 0 then D.ev (z i) n else 1
  have hp : Rep D.φ (masked z m) (fun n => ∏ i, f n i) := by
    unfold masked
    apply Rep.prod
    intro i
    unfold f
    split
    · exact D.rep _
    · exact Rep.one _
  have hn : ∀ᶠ n in (U : Filter ℕ), ∀ i, D.ev (z i) n = 0 ↔ z i = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hz : z i = 0
    · filter_upwards [D.eq_zero] with n h using by simp [hz,h]
    · filter_upwards [(D.represents (z i)).nonzero hz] with n h using by simp [hz,h]
  filter_upwards [(D.represents _).agree hp,hn] with n h h'
  rw [h]
  simp only [masked,f,ne_eq,h']

end Scene

namespace Scene
variable (D : Scene x) [CharZero E] [Fintype I] [Algebra.EssFiniteType ℚ E]

set_option maxHeartbeats 750000 in
lemma changes (F : Flag x I) {a z : Fin l → E}
    (ha : ∀ i, F.Local i (a i)) (hc : ∀ i, F.Change i (a i) (z i))
    (b : Fin l → E)
    (hpay : ∀ᶠ n in (U : Filter ℕ), ∀ i,
      (∀ p, p ∉ D.P n → valVec (D.ev (a i) n) p = 0) ∨ a i = b i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (U : Filter ℕ),
      D.mass z n ≤ 2 * weight (D.P n) + 2 * D.mass b n + ε * D.H n := by
  choose y hy htype hdet using F.active_exists ha hc
  have hj : ∀ m, masked z m = F.frame.base.det (fun j => dlog ℚ (y m j)) :=
    fun m => (hdet m).symm
  have hi := arithmetic D.rep D.lim D.moderate F.frame.base y hy
    (masked z) hj (masked_ne z) hε
  have hn : ∀ᶠ n in (U : Filter ℕ), ∀ m j, D.ev (y m j) n ≠ 0 :=
    Filter.eventually_all.mpr fun m => Filter.eventually_all.mpr fun j =>
      (D.represents _).nonzero (hy m j)
  filter_upwards [hi,hn,D.units,hpay,Filter.eventually_all.mpr (D.masked_ev z)]
    with n hi' hn' hs hp he
  let q (m : Mask l) (j : I) := D.ev (y m j) n
  let w (i : Fin l) := D.ev (b i) n
  have hy' (m : Mask l) (j : I) : Paid (D.P n) w (q m j) := by
    refine ⟨hn' m j,?_⟩
    unfold q
    rcases htype m j with h|h
    · rw [h]
      exact Or.inl (hs _ _)
    rw [h]
    exact (hp _).imp_right fun hh => ⟨_,by rw [hh]⟩
  rw [mass,mass,mul_sum]
  apply mask_budget (D.primes n) w _ q hy'
  intro f
  have hb := hi' f
  simp_rw [he,penalty_eq_charge] at hb
  exact hb

end Scene

end
end Erdos52.Cover
