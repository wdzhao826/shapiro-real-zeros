import Shapiro
import Lean.Util.CollectAxioms

/-!
Inspect the mathematical propositions and reject every non-standard axiom in the
transitive dependencies of public Shapiro declarations. External mathematical
inputs to conditional results are arguments in their types, not new axioms.
-/

#print Shapiro.UniformBound
#check Shapiro.formula
#check Shapiro.explicit_counterexample
#check Shapiro.five_term_counterexample
#check Shapiro.no_uniform_bound
#check Shapiro.shapiro_conjecture_false
#check Shapiro.exactly_s_terms
#check Shapiro.interval_estimate_f
#check Shapiro.interval_estimate_mult
#check Shapiro.sharp_error
#check Shapiro.zero_spectral_limit
#print Shapiro.StripBoundFive
#print Shapiro.LindemannWeierstrass
#print Shapiro.GelfondSchneider
#print Shapiro.Lattice.SchmidtBound
#check Shapiro.extremal_limits
#check Shapiro.arithmetic_f
#check Shapiro.many_arithmetic
#check Shapiro.Lattice.grid_zero_bound

#print axioms Shapiro.explicit_counterexample
#print axioms Shapiro.five_term_counterexample
#print axioms Shapiro.no_uniform_bound
#print axioms Shapiro.shapiro_conjecture_false
#print axioms Shapiro.exactly_s_terms
#print axioms Shapiro.interval_estimate_f
#print axioms Shapiro.interval_estimate_mult
#print axioms Shapiro.rootOrder_spec
#print axioms Shapiro.sharp_error_closed
#print axioms Shapiro.distribution_limit
#print axioms Shapiro.distribution_limit_mult
#print axioms Shapiro.zero_spectral_limit
#print axioms Shapiro.zero_spectral_limit_mult
#print axioms Shapiro.extremal_limits
#print axioms Shapiro.arithmetic_f
#print axioms Shapiro.many_arithmetic
#print axioms Shapiro.Lattice.sampling_recurrence
#print axioms Shapiro.Lattice.grid_zero_bound
#print axioms Shapiro.third_order_example
#print axioms Shapiro.third_order_exact
#print axioms Shapiro.two_term_bound
#print axioms Shapiro.M_one
#print axioms Shapiro.M_two

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`Shapiro).isPrefixOf n then acc.push n else acc) (#[] : Array Name)
  if names.isEmpty then throwError "No Shapiro declarations found"
  let visit : CollectAxioms.M Unit := do
    for n in names do
      CollectAxioms.collect n
  let (_, state) := (visit.run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in state.axioms do
    unless allowed.contains ax do throwError "Unexpected axiom: {ax}"
  logInfo m!"AUDIT PASS. Checked {names.size} declarations in Shapiro. Axioms: {state.axioms}."
