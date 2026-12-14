module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

/-!
# Erdős problem 52 for the integers

If A is a finite set of N integers then either its sumset or its product set
has at least C times N to the power 2 − ε elements, for any fixed real ε
strictly between zero and one. The same C works for all finite sets.
This formalization treats integers. The analogue for sets of real numbers
is outside its scope.
-/

/-- The integer Erdős–Szemerédi sum–product bound for every finite set, including
the empty set. The positive constant may depend on ε and is uniform in A.
Both images count distinct integers, with no restriction on their signs. -/
theorem Erdos52Registry.integer_sum_product :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
        C * Real.rpow (A.card : ℝ) (2 - ε) ≤
          max (((A ×ˢ A).image (fun z => z.1 + z.2)).card : ℝ)
              (((A ×ˢ A).image (fun z => z.1 * z.2)).card : ℝ) := by
  sorry
