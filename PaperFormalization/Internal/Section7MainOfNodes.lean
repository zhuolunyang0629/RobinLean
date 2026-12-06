module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.C11Boundary
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2HhalfBoundary
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5MainStatements5
public import PaperFormalization.Internal.Section7MainStatementsUnit
public import PaperFormalization.Internal.Section7MainStatementsGeo
public import PaperFormalization.Internal.Section7MainStatementsSetup
public import PaperFormalization.Internal.Section7MainStatementsRadial
public import PaperFormalization.Internal.Section7MainStatementsBranch
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic

/-! # Theorem 1.2: statements of intermediate claims (Section7MainOfNodes)

The top-level composition of the intermediate claims (the proof is a plain application).

Proof-free statements of the intermediate claims in the proof of Theorem 1.2.
The only theorem composes the intermediate statements; it asserts none of them. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem main_thm_of_nodes
    (hGR : t7_ball_regularity_statement) (hGC : t7_geometry_of_regularity_statement)
    (hSIGN : t7_pointwise_linear_statement) (hREP : t7_rep_of_geometry_statement)
    (hBASE : t7_baseline_of_sign_statement) (hPATH : t7_path_statement)
    (hFACE : t7_face_datum_of_sign_statement)
    (hCORE : t7_setup_core_of_nodes_statement) (hSET : t7_setup_of_core_statement)
    (hRES : t7_rescale_statement) (hPROJ : t7_first_mode_statement) (hVW : t7_vw_to_int_statement)
    (hHOM : t7_ode_homogeneous_statement)
    (hODES : t7_ode_super_of_hom_statement) (hODEC : t7_ode_crit_of_hom_statement)
    (hS34S : t7_step34_super_statement) (hS34C : t7_step34_crit_statement)
    (hSUP : t7_super_of_nodes_statement) (hCRIT : t7_crit_of_nodes_statement)
    (hUNIT : t7_unit_of_nodes_statement)
    (hDILA1 : dilation_h1_trace_statement) (hDILA2 : t7_robin_dilation_of_transport_statement)
    (hDILB : t7_dilation_of_transport_statement) :
    main_thm_of_inputs_statement := by
  intro hL7 hL56 hL55 hTi hS3 hGT811 hODE hODEB hCODE
  have hGeo : t7_geometry_statement := hGC hGR
  have hSetup : t7_setup_statement := hSET hGeo (hCORE hGeo (hFACE hSIGN)) hSIGN
  exact hDILB (hDILA2 hDILA1)
    (hUNIT (hREP hGeo) (hBASE hSIGN)
      (hSUP hSetup hRES hPROJ hVW (hODES hHOM) hS34S hPATH hSIGN)
      (hCRIT hSetup hRES hPROJ hVW (hODEC hHOM) hS34C hPATH hSIGN)
      hL7 hL56 hL55 hTi hS3 hGT811 hODE hODEB hCODE)

end PaperFormalization.Internal

end
