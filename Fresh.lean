import GenericField
import Representatives
import Mathlib.RingTheory.Algebraic.Cardinality

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


/-! Failure of a bound gives a sequence of sets that avoid arbitrary
lists of n homogeneous linear equations. Choose a point avoiding all
equations over a countable field by diagonalizing along this sequence. -/
variable {r : ℕ}

abbrev Point (r : ℕ) := Fin r → ℚ
def Escapes (E : Finset (Point r)) (n : ℕ) : Prop :=
  ∀ L : Finset (Point r), L.card ≤ n → (∀ c ∈ L, c ≠ 0) →
    ∃ x ∈ E, ∀ c ∈ L, ∑ j, c j * x j ≠ 0

structure Family (r : ℕ) (C : ℝ) where
  pts : ℕ → Finset (Point r)
  torus : ∀ n x, x ∈ pts n → InHyperplaneTorus x
  common : ∀ n x, x ∈ pts n → commonPrimeWeight (pts n) ≤ C * ratTupleHeight x
  escapes : ∀ n, Escapes (pts n) n

theorem obstruction (h : ¬ CommonPrimeSupportGeneralPosition) :
    ∃ (r : ℕ) (C : ℝ), 2 ≤ r ∧ 0 < C ∧ Nonempty (Family r C) := by
  unfold CommonPrimeSupportGeneralPosition at h
  push Not at h
  obtain ⟨r,hr,C,hC,h⟩ := h
  choose E hne ht hw hf using h
  refine ⟨r,C,hr,hC,⟨⟨E,ht,?_,?_⟩⟩⟩
  · intro n x hx
    exact (hw n).trans <| mul_le_mul_of_nonneg_left
      (inf'_le ratTupleHeight hx) hC.le
  · intro n L hl hn
    exact hf n L hl hn

abbrev U := Ultrafilter.of (atTop : Filter ℕ)
abbrev World := Germ (U : Filter ℕ) ℚ
def point (x : ℕ → Point r) : Fin r → World := germCoords U x

def Free {K : Type} [Field K] [Algebra ℚ K] (T : Set K) (x : Fin r → K) : Prop :=
  ∀ c : Fin r → K, (∀ j, c j ∈ (adjoin ℚ T).acl) →
    (∑ j, c j*x j) = 0 → c = 0

lemma lift_row (c : Fin r → World) :
    ∃ w : ℕ → Point r, point w = c := by
  have h (j : Fin r) : ∃ f : ℕ → ℚ, (f : World) = c j := by
    induction c j using Germ.inductionOn with
    | _ f => exact ⟨f,rfl⟩
  choose f hf using h
  exact ⟨fun n j => f j n,funext hf⟩

lemma row_vanish {w x : ℕ → Point r} (h : ∑ j, point w j * point x j = 0) :
    ∀ᶠ n in (U : Filter ℕ), ∑ j, w n j * x n j = 0 := by
  let φ := RingHom.id World
  have hh : Rep φ (∑ j, point w j * point x j) (fun n => ∑ j, w n j * x n j) :=
    Rep.sum (y := fun n j => w n j * x n j)
      (fun j => Rep.mul (a := point w j) (b := point x j)
        (g := fun n => w n j) (h := fun n => x n j) rfl rfl)
  rw [h] at hh
  exact hh.agree (map_zero φ)

lemma row_nonzero {w : ℕ → Point r} (hn : point w ≠ 0) :
    ∀ᶠ n in (U : Filter ℕ), w n ≠ 0 := by
  rcases U.em (fun n => w n = 0) with he|he
  · apply False.elim
    apply hn
    funext j
    exact Germ.coe_eq.mpr (he.mono fun n he' => congrFun he' j)
  · exact he

open Cardinal in
lemma countable_base {T : Set World} (hT : T.Countable) :
    Countable ↥(adjoin ℚ T).acl := by
  let _ : Countable T := Set.countable_coe_iff.mpr hT
  have hc : Countable ↥(adjoin ℚ T) := mk_le_aleph0_iff.mp
    ((cardinalMk_adjoin_le ℚ T).trans
      (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  change Countable ↥(algebraicClosure (adjoin ℚ T) World)
  exact mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max (adjoin ℚ T) _).trans (max_le mk_le_aleph0 le_rfl))

variable {C : ℝ}

lemma fresh (F : Family r C) {T : Set World} (hT : T.Countable) :
    ∃ x : ℕ → Point r, (∀ n, x n ∈ F.pts n) ∧ Free T (point x) := by
  let K := (adjoin ℚ T).acl
  let _ : Countable ↥K := countable_base hT
  obtain ⟨forms,hs⟩ := exists_surjective_nat (Fin r → ↥K)
  choose w hw using fun k : ℕ => lift_row (fun j => (forms k j).val)
  let test (n : ℕ) := ((range n).image fun k => w k n).erase 0
  have small (n : ℕ) : (test n).card ≤ n :=
    card_erase_le.trans (card_image_le.trans (card_range n).le)
  choose x hx he using fun n => F.escapes n (test n) (small n)
    (fun c hc => (mem_erase.mp hc).1)
  refine ⟨x,hx,fun c hc hz => ?_⟩
  obtain ⟨k,hk⟩ := hs (fun j => ⟨c j,hc j⟩)
  have hh : point (w k) = c := by rw [hw,hk]
  rw [← hh] at hz ⊢
  by_contra hn
  have hl : ∀ᶠ n in (U : Filter ℕ), k < n :=
    (eventually_gt_atTop k).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n,⟨hkn,hwn⟩,hzero⟩ := ((hl.and (row_nonzero hn)).and (row_vanish hz)).exists
  exact he n _ (mem_erase.mpr ⟨hwn,mem_image.mpr ⟨k,mem_range.mpr hkn,rfl⟩⟩) hzero

end
end Erdos52.Cover
