module

public import GreedyBasis

@[expose] public section

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


open OAI.NumberTheory.Transcendence.Fields OAI.NumberTheory.Vojta.Geometry
open KaehlerDifferential
variable {E I : Type} [Field E] [Algebra ℚ E] [CharZero E] {l r : ℕ}

/-! Coordinates are read in row order. Keep precisely those whose
differentials create a new dimension. Each coordinate of a row can
therefore be differentiated using only that row and earlier directions. -/

def listEntries (x : Fin l → Fin r → E) (j : Fin l ×ₗ Fin r) :=
  x (ofLex j).1 (ofLex j).2

structure Flag (x : Fin l → Fin r → E) (I : Type) where
  row : I → Fin l
  col : I → Fin r
  basis : IsTranscendenceBasis ℚ (fun i => x (row i) (col i))
  frame : Frame (fun i => x (row i) (col i))
  lower : ∀ (j : I) (i : Fin l) (k : Fin r), i < row j → frame.D j (x i k) = 0

lemma make_flag (x : Fin l → Fin r → E) (ht : adjoin ℚ (Set.range (listEntries x)) = ⊤) :
    ∃ I : Type, Nonempty (Fintype I) ∧ Nonempty (Flag x I) := by
  let v := D ℚ E ∘ listEntries x
  let I := ↥(Pivots E v)
  let z (i : I) := listEntries x i.val
  have hs : Submodule.span E (Set.range v) = ⊤ := by
    rw [← dSpan_range,dSpan_eq_top]
    exact eq_top_iff.mpr (ht.ge.trans (le_acl _))
  have hb : IsTranscendenceBasis ℚ z :=
    tb_iff_li_span.mpr ⟨greedy_independent E v,(greedy_span E v).trans hs⟩
  let u (j : I) := Units.mk0 (z j)⁻¹ (inv_ne_zero (hb.1.ne_zero j))
  have hh : ∀ j, ((kaehlerBasis hb).unitsSMul u) j = dlog ℚ (z j) := by
    intro j
    rw [Module.Basis.unitsSMul_apply,kaehlerBasis_apply]
    rfl
  let F : Frame z := ⟨_,hh,hb.1.ne_zero⟩
  refine ⟨I,⟨inferInstance⟩,⟨⟨fun i => (ofLex i.val).1,fun i => (ofLex i.val).2,hb,F,?_⟩⟩⟩
  intro j i k h
  change v (toLex (i,k)) ∈ LinearMap.ker (F.base.coord j)
  apply greedy_closed E v
  intro t ht'
  have hn : j ≠ t := by
    intro he
    have hl : (ofLex t.val).1 ≤ i := by
      rcases Prod.Lex.le_iff.mp ht' with hh'|⟨hh',_⟩
      · exact hh'.le
      · exact hh'.le
    exact h.not_ge (he.symm ▸ hl)
  change F.D j (z t) = 0
  rw [F.DX,ite_eq_right hn]

namespace Flag
variable {x : Fin l → Fin r → E} (F : Flag x I)

lemma commute (i j : I) (y : E) : F.frame.D i (F.frame.D j y) = F.frame.D j (F.frame.D i y) := by
  have hz : ⁅F.frame.D i,F.frame.D j⁆ = 0 := by
    apply deriv_ext F.basis
    intro k
    let z (t : I) := x (F.row t) (F.col t)
    change ⁅F.frame.D i,F.frame.D j⁆ (z k) = 0
    rw [Derivation.commutator_apply]
    have he (a b : I) : F.frame.D a (z b) = if a = b then z b else 0 := F.frame.DX a b
    by_cases h : i = k <;> by_cases h' : j = k <;> simp [he,h,h']
  rw [← sub_eq_zero,← Derivation.commutator_apply,hz]
  rfl

lemma constant_before [Fintype I] (i : Fin l) (y : E)
    (h : ∀ t, i ≤ F.row t → F.frame.D t y = 0) :
    y ∈ (adjoin ℚ (earlier x i)).acl := by
  apply (mem_dSpan (F := ℚ)).mp
  have he := F.frame.base.sum_repr (D ℚ E y)
  rw [← he]
  apply Submodule.sum_mem
  intro t _
  by_cases hlt : F.row t < i
  · apply Submodule.smul_mem
    rw [F.frame.log_eq,dlog]
    exact Submodule.smul_mem _ _ (D_mem_dSpan ⟨F.row t,hlt,F.col t,rfl⟩)
  have hz : F.frame.base.repr (D ℚ E y) t = 0 := h t (le_of_not_gt hlt)
  rw [hz,zero_smul]
  exact Submodule.zero_mem _

end Flag

end
end Erdos52.Cover
