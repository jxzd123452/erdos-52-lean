module

public import Problem
public import Answer

@[expose] public section

/-! The target is defined and elaborated in a Mathlib-only module before
the proof is imported. Both statements include the empty set. -/

namespace IntegerSumProductCheck

theorem checked_statement : Statement := Erdos52.erdos_52
theorem checked_direct : Direct := to_direct checked_statement

#print Statement
#print Direct
#print Erdos52.erdos_52
#print axioms checked_statement
#print axioms checked_direct
#print axioms Erdos52.sum_product_nonempty
#print axioms Erdos52.sum_product_all_positive
#print axioms Erdos52.sampling_extraction
#print axioms Erdos52.laurent_cancellation
#print axioms Erdos52.common_prime_support
#print axioms Erdos52.Cover.impossible
#print axioms Erdos52.Cover.Scene.changes
#print axioms Erdos52.Cover.Flag.recover
#print axioms Erdos52.Cover.fresh
#print axioms Erdos52.Cover.bounded_degree
#print axioms Erdos52.rational_log_jacobian

end IntegerSumProductCheck
