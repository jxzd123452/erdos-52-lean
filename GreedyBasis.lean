import FreshRows
import Mathlib.Data.Prod.Lex
import Mathlib.RingTheory.Derivation.Lie

open Finset Filter IntermediateField
open scoped BigOperators Classical
namespace Erdos52.Cover
open Erdos52.Jacobian
noncomputable section


/-! Choose a basis successively in the order of the given generators.
The prefix property gives triangular Jacobians later. -/

variable (E : Type) {V J : Type} [Field E] [AddCommGroup V] [Module E V]
    [LinearOrder J] [Fintype J] (v : J → V)

def Before (j : J) := Submodule.span E (v '' Set.Iio j)
def Pivots := {j : J | v j ∉ Before E v j}

lemma greedy_independent :
    LinearIndependent E (fun j : ↥(Pivots E v) => v j.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra h
  let A := univ.filter fun j : ↥(Pivots E v) => c j ≠ 0
  have ha : A.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let i := A.max' ha
  have hi : c i ≠ 0 := (mem_filter.mp (max'_mem A ha)).2
  have hv : ∑ k ∈ univ.erase i, c k • v k.val ∈ Before E v i.val := by
    apply Submodule.sum_mem
    intro k hk
    by_cases hz : c k = 0
    · rw [hz,zero_smul]; exact Submodule.zero_mem _
    have hki : k < i := lt_of_le_of_ne (le_max' A k (mem_filter.mpr ⟨mem_univ _,hz⟩))
      (mem_erase.mp hk).1
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.val,hki,rfl⟩)
  have hh : c i • v i.val + ∑ k ∈ univ.erase i, c k • v k.val = 0 := by
    rw [add_sum_erase univ (fun k => c k • v k.val) (mem_univ i)]
    exact hc
  have hm : c i • v i.val ∈ Before E v i.val :=
    (eq_neg_of_add_eq_zero_left hh).symm ▸ Submodule.neg_mem _ hv
  exact i.property ((Submodule.smul_mem_iff _ hi).mp hm)

variable [WellFoundedLT J]

omit [Fintype J] in
lemma greedy_closed (W : Submodule E V) (k : J)
    (h : ∀ i : ↥(Pivots E v), i.val ≤ k → v i.val ∈ W) : v k ∈ W := by
  revert h
  refine wellFounded_lt.induction (C := fun a : J =>
    (∀ i : ↥(Pivots E v), i.val ≤ a → v i.val ∈ W) → v a ∈ W) k ?_
  · intro k ih h
    by_cases hp : v k ∈ Before E v k
    · have ht : Before E v k ≤ W := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,hi,rfl⟩
        have hlt : i < k := Set.mem_Iio.mp hi
        exact ih i hlt (fun j hj => h j (hj.trans hlt.le))
      exact ht hp
    exact h ⟨k,hp⟩ le_rfl

omit [Fintype J] in
lemma greedy_span :
    Submodule.span E (Set.range (fun j : ↥(Pivots E v) => v j.val)) =
      Submodule.span E (Set.range v) := by
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact Set.mem_range_self _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact greedy_closed E v _ j fun i _ => Submodule.subset_span ⟨i,rfl⟩

end
end Erdos52.Cover
