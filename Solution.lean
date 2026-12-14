module

public import Problem
public import Answer

public section

/-- The integer Erdős–Szemerédi sum–product bound for every finite set, including
the empty set. The positive constant may depend on ε and is uniform in A.
Both images count distinct integers, with no restriction on their signs. -/
theorem Erdos52Registry.integer_sum_product :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
        C * Real.rpow (A.card : ℝ) (2 - ε) ≤
          max (((A ×ˢ A).image (fun z => z.1 + z.2)).card : ℝ)
              (((A ×ˢ A).image (fun z => z.1 * z.2)).card : ℝ) := by
  exact IntegerSumProductCheck.to_direct Erdos52.erdos_52

#print axioms Erdos52Registry.integer_sum_product
