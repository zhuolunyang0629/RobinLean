import PaperFormalization.Frozen.Alpha
import PaperFormalization.Frozen.AlphaZero
import PaperFormalization.Frozen.RadialODE
import PaperFormalization.Frozen.RadialODEBounds
import PaperFormalization.Frozen.CriticalRadialODE
import PaperFormalization.Frozen.WeakGradient
import PaperFormalization.Frozen.H1Membership
import PaperFormalization.Frozen.H1Subspace
import PaperFormalization.Frozen.PiecewiseH1Subspace
import PaperFormalization.Frozen.LipschitzBoundary
import PaperFormalization.Frozen.C11Boundary
import PaperFormalization.Frozen.TraceExistence
import PaperFormalization.Frozen.Section2BoundaryTrace
import PaperFormalization.Frozen.Section2BoundaryTraceCharacterization
import PaperFormalization.Frozen.Section2HhalfBoundary
import PaperFormalization.Frozen.Section2Energy
import PaperFormalization.Frozen.Section2Admissible
import PaperFormalization.Frozen.Section2RobinSolution
import PaperFormalization.Frozen.Section2RobinSubsolution
import PaperFormalization.Frozen.Section2MaximumPrinciple
import PaperFormalization.Frozen.Section2VariationalEquivalence
import PaperFormalization.Frozen.Section3SupNorm
import PaperFormalization.Frozen.Section3HolderSeminorm
import PaperFormalization.Frozen.Section3GapSet
import PaperFormalization.Frozen.Section3Graph
import PaperFormalization.Frozen.Section3DatumPatch
import PaperFormalization.Frozen.Section3Scale
import PaperFormalization.Frozen.EvansC1Boundary
import PaperFormalization.Frozen.GTC1AlphaNorm
import PaperFormalization.Frozen.LiebermanAlphaIncreasing
import PaperFormalization.Frozen.Section3AverageL2
import PaperFormalization.Frozen.Section3Mean
import PaperFormalization.Frozen.LiebermanDini
import PaperFormalization.Frozen.Section3HolderNorm
import PaperFormalization.Frozen.Section3GraphGeometry
import PaperFormalization.Frozen.Section3LocalRobinSolution
import PaperFormalization.Frozen.GTInteriorC1Alpha
import PaperFormalization.Frozen.Section3LocalEstimates
import PaperFormalization.Frozen.Section4C2Graph
import PaperFormalization.Frozen.Section4C2HolderNorm
import PaperFormalization.Frozen.Section4DimensionalReduction
import PaperFormalization.Frozen.Section2C1BetaNorm
import PaperFormalization.Frozen.Section2C1BetaBoundary
import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
import PaperFormalization.Frozen.Section2LocalRegularity
import PaperFormalization.Frozen.Section2InclusionHolder
import PaperFormalization.Frozen.Section2PreliminaryRegularity
import PaperFormalization.Frozen.Section5WeightedNorm
import PaperFormalization.Frozen.Section5SphereProbability
import PaperFormalization.Frozen.Section5ReducedSolution
import PaperFormalization.Frozen.Section5H10
import PaperFormalization.Frozen.Section5QuadraticGap
import PaperFormalization.Frozen.Section5AffineCoefficients
import PaperFormalization.Frozen.Section5ReducedDecay
import PaperFormalization.Frozen.Section5HomogeneousDecay
import PaperFormalization.Frozen.Section5InhomogeneousBound
import PaperFormalization.Frozen.Section5ZeroModeDecay
import PaperFormalization.Frozen.Section5UniformHolder
import PaperFormalization.Frozen.Section5NormalizedReduction
import PaperFormalization.Frozen.Section5PhysicalReduction
import PaperFormalization.Frozen.Section5UpperBound
import PaperFormalization.Frozen.Section5UpperBound2
import PaperFormalization.Frozen.DongLiIdentityOscillation
import PaperFormalization.Frozen.DongLiLipschitzDomain
import PaperFormalization.Frozen.DongLiSurface
import PaperFormalization.Frozen.DongLiSmoothTests
import PaperFormalization.Frozen.DongLiW1p
import PaperFormalization.Frozen.DongLiW1pNorm
import PaperFormalization.Frozen.DongLiAssumptionIdentity
import PaperFormalization.Frozen.DongLiBoundaryNorm
import PaperFormalization.Frozen.DongLiBoundaryDatum
import PaperFormalization.Frozen.DongLiDualNorm
import PaperFormalization.Frozen.DongLiWeakIdentity
import PaperFormalization.Frozen.Section8RobinVariable
import PaperFormalization.Frozen.Section6UpperBound
import PaperFormalization.Frozen.Section6ZeroModeDecay
import PaperFormalization.Frozen.Section6ReducedDecay
import PaperFormalization.Frozen.Section7Optimality
import PaperFormalization.Frozen.Section7LinearComparison
import PaperFormalization.Frozen.Section8VariableSymmetric
import PaperFormalization.Frozen.Section8VariableGeneral
import PaperFormalization.Internal.DYZ62Nonvacuity
import PaperFormalization.Internal.Dong27Nonvacuity
import PaperFormalization.Internal.DongLiNonvacuity
import PaperFormalization.Internal.EvansNonvacuity
import PaperFormalization.Internal.GT811Nonvacuity
import PaperFormalization.Internal.GT822Nonvacuity
import PaperFormalization.Internal.GT836NonvacuityTwoLe

/-!
# Root module

Imports the exact statements of the library: the 22 numbered results of the paper, the other
claims proved along the way, and the literal definitions they use (all in `PaperFormalization.Frozen`),
together with the non-vacuity witnesses of the external inputs (in `PaperFormalization.Internal`).

## Conditional results

The following theorems are conditional: they are proved relative to the listed external inputs
(published results that are not formalized here), each a named axiom in its own
`PaperFormalization.External` module and reached only through the theorem's provider in
`PaperFormalization.Providers`. Apart from these
theorems, their provider theorems and the external axioms themselves, the declarations reachable
from this root are meant to depend only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. `scripts/AxiomAudit.lean` checks this for the 22 results; `#print axioms` checks any other declaration.

Counts: of the 22 numbered results, 9 are unconditional and 13 are conditional; overall, 14 of the
statements are unconditional theorems, 16 are conditional theorems and 52 are definitions.

- `PaperFormalization.Section3.section3_local_estimates`: inputs
  `Dong27Laminate`
- `PaperFormalization.Section2.preliminary_local_regularity`:
  inputs `dongli_thm26_identity`, `evans_morrey`, `GT836Variable`
- `PaperFormalization.Section2.preliminary_inclusion_holder`:
  inputs `dongli_thm26_identity`, `evans_morrey`
- `PaperFormalization.Section2.preliminary_regularity`:
  inputs `dongli_thm26_identity`, `evans_morrey`, `GT836Variable`
- `PaperFormalization.Section5.section5_reduced_decay_gap_controlled`:
  inputs `DYZ62Decay`, `GT811Smooth`, `GT822Holder`
- `PaperFormalization.Section5.section5_homogeneous_decay`: inputs
  `DYZ62Decay`, `GT811Smooth`
- `PaperFormalization.Section5.section5_zero_mode`: inputs
  `GT811Smooth`
- `PaperFormalization.Section5.section5_uniform_holder`: inputs
  `Dong27Laminate`, `dongli_thm26_identity`, `DYZ62Decay`, `evans_morrey`,
  `GT811Smooth`, `GT822Holder`, `GT836Variable`
- `PaperFormalization.Section5.section5_normalized_reduction`:
  inputs `Dong27Laminate`, `dongli_thm26_identity`, `DYZ62Decay`, `evans_morrey`,
  `GT811Smooth`, `GT822Holder`, `GT836Variable`
- `PaperFormalization.Section5.section5_physical_reduction`:
  inputs `Dong27Laminate`, `dongli_thm26_identity`, `DYZ62Decay`, `evans_morrey`,
  `GT811Smooth`, `GT822Holder`, `GT836Variable`
- `PaperFormalization.Section5.thm_upperbound`: inputs `Dong27Laminate`,
  `dongli_thm26_identity`, `DYZ62Decay`, `evans_morrey`, `GT811Smooth`,
  `GT822Holder`, `GT836Variable`
- `PaperFormalization.Section5.thm_upperbound_2`: inputs
  `Dong27Laminate`, `dongli_thm26_identity`, `DYZ62Decay`, `evans_morrey`,
  `GT811Smooth`, `GT822Holder`, `GT836Variable`
- `PaperFormalization.Section6.thm_upperbound_3`: inputs
  `Dong27Laminate`, `dongli_thm26_identity`, `DYZ62Decay`, `evans_morrey`,
  `GT811Smooth`, `GT822Holder`, `GT836Variable`
- `PaperFormalization.Section7.main_thm`: inputs `Dong27Laminate`,
  `dongli_thm26_identity`, `DYZ62Decay`, `evans_morrey`, `GT811Smooth`,
  `GT822Holder`, `GT836Variable`
- `PaperFormalization.Section8.thm_variable_symmetric`: inputs
  `Dong27Laminate`, `dongli_thm26_identity`, `DYZ62Decay`, `evans_morrey`,
  `GT811Smooth`, `GT822Holder`, `GT836Variable`
- `PaperFormalization.Section8.thm_variable_general`: inputs
  `Dong27Laminate`, `dongli_thm26_identity`, `DYZ62Decay`, `evans_morrey`,
  `GT811Smooth`, `GT822Holder`, `GT836Variable`
-/
