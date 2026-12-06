import PaperFormalization

/-!
# Axiom audit of the 22 numbered results

Run with `lake env lean scripts/AxiomAudit.lean` after `lake build`. Each `#guard_msgs` fails
unless `#print axioms` reports exactly the axioms shown: the three standard axioms `propext`,
`Classical.choice` and `Quot.sound`, plus, for the conditional results, the named external inputs
`PaperFormalization.External.*` (each a published theorem stated as an axiom in its own module,
see `README.md`). No `sorryAx` may appear.
-/

-- Theorem 1.1 (conditional on external inputs)
/-- info: 'PaperFormalization.Section5.thm_upperbound' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.DYZ62Decay, PaperFormalization.External.Dong27Laminate, PaperFormalization.External.GT811Smooth, PaperFormalization.External.GT822Holder, PaperFormalization.External.GT836Variable, PaperFormalization.External.dongli_thm26_identity, PaperFormalization.External.evans_morrey] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section5.thm_upperbound

-- Theorem 1.2 (conditional on external inputs)
/-- info: 'PaperFormalization.Section7.main_thm' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.DYZ62Decay, PaperFormalization.External.Dong27Laminate, PaperFormalization.External.GT811Smooth, PaperFormalization.External.GT822Holder, PaperFormalization.External.GT836Variable, PaperFormalization.External.dongli_thm26_identity, PaperFormalization.External.evans_morrey] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section7.main_thm

-- Theorem 1.4 (conditional on external inputs)
/-- info: 'PaperFormalization.Section6.thm_upperbound_3' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.DYZ62Decay, PaperFormalization.External.Dong27Laminate, PaperFormalization.External.GT811Smooth, PaperFormalization.External.GT822Holder, PaperFormalization.External.GT836Variable, PaperFormalization.External.dongli_thm26_identity, PaperFormalization.External.evans_morrey] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section6.thm_upperbound_3

-- Theorem 1.5 (conditional on external inputs)
/-- info: 'PaperFormalization.Section5.thm_upperbound_2' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.DYZ62Decay, PaperFormalization.External.Dong27Laminate, PaperFormalization.External.GT811Smooth, PaperFormalization.External.GT822Holder, PaperFormalization.External.GT836Variable, PaperFormalization.External.dongli_thm26_identity, PaperFormalization.External.evans_morrey] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section5.thm_upperbound_2

-- Lemma 2.1, maximum principle (standard axioms only)
/-- info: 'PaperFormalization.Section2.maximum_principle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section2.maximum_principle

-- Lemma 2.2, variational formulation and unique solvability (standard axioms only)
/-- info: 'PaperFormalization.Section2.variational_equivalence_and_unique_solvability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section2.variational_equivalence_and_unique_solvability

-- Lemma 2.3, preliminary regularity (conditional on external inputs)
/-- info: 'PaperFormalization.Section2.preliminary_regularity' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.GT836Variable, PaperFormalization.External.dongli_thm26_identity, PaperFormalization.External.evans_morrey] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section2.preliminary_regularity

-- Theorem 3.1 (conditional on external inputs)
/-- info: 'PaperFormalization.Section3.section3_local_estimates' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.Dong27Laminate] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section3.section3_local_estimates

-- Lemma 4.1 (standard axioms only)
/-- info: 'PaperFormalization.Section4.dimensional_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section4.dimensional_reduction

-- Proposition 5.1, corrected (see docs/ERRATA-AND-DEVIATIONS.md) (conditional on external inputs)
/-- info: 'PaperFormalization.Section5.section5_reduced_decay_gap_controlled' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.DYZ62Decay, PaperFormalization.External.GT811Smooth, PaperFormalization.External.GT822Holder] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section5.section5_reduced_decay_gap_controlled

-- Lemma 5.2 (conditional on external inputs)
/-- info: 'PaperFormalization.Section5.section5_homogeneous_decay' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.DYZ62Decay, PaperFormalization.External.GT811Smooth] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section5.section5_homogeneous_decay

-- Lemma 5.3, corrected (see docs/ERRATA-AND-DEVIATIONS.md) (standard axioms only)
/-- info: 'PaperFormalization.Section5.section5_inhomogeneous_nonnegative_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section5.section5_inhomogeneous_nonnegative_s

-- Lemma 5.4 (conditional on external inputs)
/-- info: 'PaperFormalization.Section5.section5_zero_mode' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.GT811Smooth] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section5.section5_zero_mode

-- Lemma 5.5 (conditional on external inputs)
/-- info: 'PaperFormalization.Section5.section5_uniform_holder' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.DYZ62Decay, PaperFormalization.External.Dong27Laminate, PaperFormalization.External.GT811Smooth, PaperFormalization.External.GT822Holder, PaperFormalization.External.GT836Variable, PaperFormalization.External.dongli_thm26_identity, PaperFormalization.External.evans_morrey] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section5.section5_uniform_holder

-- Lemma 5.6 (conditional on external inputs)
/-- info: 'PaperFormalization.Section5.section5_normalized_reduction' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.DYZ62Decay, PaperFormalization.External.Dong27Laminate, PaperFormalization.External.GT811Smooth, PaperFormalization.External.GT822Holder, PaperFormalization.External.GT836Variable, PaperFormalization.External.dongli_thm26_identity, PaperFormalization.External.evans_morrey] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section5.section5_normalized_reduction

-- Lemma 6.1 (standard axioms only)
/-- info: 'PaperFormalization.Section6.section6_zero_mode_2d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section6.section6_zero_mode_2d

-- Proposition 6.2, corrected (see docs/ERRATA-AND-DEVIATIONS.md) (standard axioms only)
/-- info: 'PaperFormalization.Section6.section6_reduced_decay_2d_gap_controlled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section6.section6_reduced_decay_2d_gap_controlled

-- Lemma 7.1 (standard axioms only)
/-- info: 'PaperFormalization.exists_unique_radial_ode_solution_with_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.exists_unique_radial_ode_solution_with_bounds

-- Lemma 7.2, corrected (see docs/ERRATA-AND-DEVIATIONS.md) (standard axioms only)
/-- info: 'PaperFormalization.radial_ode_solution_lower_barrier_and_two_sided_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.radial_ode_solution_lower_barrier_and_two_sided_bounds

-- Lemma 7.3 (standard axioms only)
/-- info: 'PaperFormalization.Section7.linear_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section7.linear_lower

-- Theorem 8.1 (conditional on external inputs)
/-- info: 'PaperFormalization.Section8.thm_variable_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.DYZ62Decay, PaperFormalization.External.Dong27Laminate, PaperFormalization.External.GT811Smooth, PaperFormalization.External.GT822Holder, PaperFormalization.External.GT836Variable, PaperFormalization.External.dongli_thm26_identity, PaperFormalization.External.evans_morrey] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section8.thm_variable_symmetric

-- Theorem 8.2, corrected (see docs/ERRATA-AND-DEVIATIONS.md) (conditional on external inputs)
/-- info: 'PaperFormalization.Section8.thm_variable_general' depends on axioms: [propext, Classical.choice, Quot.sound, PaperFormalization.External.DYZ62Decay, PaperFormalization.External.Dong27Laminate, PaperFormalization.External.GT811Smooth, PaperFormalization.External.GT822Holder, PaperFormalization.External.GT836Variable, PaperFormalization.External.dongli_thm26_identity, PaperFormalization.External.evans_morrey] -/
#guard_msgs (whitespace := lax) in
#print axioms PaperFormalization.Section8.thm_variable_general
