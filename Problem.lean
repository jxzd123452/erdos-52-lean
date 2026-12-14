module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Two independent descriptions of the integer problem. This module imports
only Mathlib and does not use the namespaces or instances from the proof. -/

open scoped Pointwise

namespace IntegerSumProductCheck

def Statement : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε)

def Direct : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
      C * Real.rpow (A.card : ℝ) (2 - ε) ≤
        max (((A ×ˢ A).image (fun z => z.1 + z.2)).card : ℝ)
            (((A ×ˢ A).image (fun z => z.1 * z.2)).card : ℝ)

theorem to_direct (h : Statement) : Direct := by
  intro ε he he'
  obtain ⟨C,hC,hA⟩ := h ε he he'
  refine ⟨C,hC,fun A => ?_⟩
  have hs : (A ×ˢ A).image (fun z => z.1 + z.2) = A + A := by
    ext z
    simp only [Finset.mem_image,Finset.mem_product,Prod.exists,Finset.mem_add]
    exact ⟨fun ⟨a,b,⟨ha,hb⟩,hz⟩ => ⟨a,ha,b,hb,hz⟩,
      fun ⟨a,ha,b,hb,hz⟩ => ⟨a,b,⟨ha,hb⟩,hz⟩⟩
  have hm : (A ×ˢ A).image (fun z => z.1 * z.2) = A * A := by
    ext z
    simp only [Finset.mem_image,Finset.mem_product,Prod.exists,Finset.mem_mul]
    exact ⟨fun ⟨a,b,⟨ha,hb⟩,hz⟩ => ⟨a,ha,b,hb,hz⟩,
      fun ⟨a,ha,b,hb,hz⟩ => ⟨a,b,⟨ha,hb⟩,hz⟩⟩
  rw [hs,hm]
  exact hA A

end IntegerSumProductCheck
