module

public import PaperFormalization.Internal.Section7MainOfNodes
public import PaperFormalization.Internal.Section7MainGeoR
public import PaperFormalization.Internal.Section7MainGeoC
public import PaperFormalization.Internal.Section7MainSign
public import PaperFormalization.Internal.Section7MainRep
public import PaperFormalization.Internal.Section7MainBase
public import PaperFormalization.Internal.Section7MainPath
public import PaperFormalization.Internal.Section7MainFace
public import PaperFormalization.Internal.Section7MainSetupCore
public import PaperFormalization.Internal.Section7MainSetup7
public import PaperFormalization.Internal.Section7MainRescaleMain
public import PaperFormalization.Internal.Section7MainProjFirstMode
public import PaperFormalization.Internal.Section7MainVwToInt
public import PaperFormalization.Internal.Section7MainOdeHom
public import PaperFormalization.Internal.Section7MainOdeSuper
public import PaperFormalization.Internal.Section7MainOdeCrit
public import PaperFormalization.Internal.Section7MainStep34Super
public import PaperFormalization.Internal.Section7MainStep34Crit
public import PaperFormalization.Internal.Section7MainSuper
public import PaperFormalization.Internal.Section7MainCrit
public import PaperFormalization.Internal.Section7MainUnit
public import PaperFormalization.Internal.Section7MainDilTrace
public import PaperFormalization.Internal.Section7MainDilRobinGeneric
public import PaperFormalization.Internal.Section7MainDilB

/-! # Theorem 1.2: production assembly

`section7_main_thm_of_inputs: main_thm_of_inputs_statement`: the kernel-checked composition `main_thm_of_nodes`
(`Section7MainOfNodes`) applied to the 23 intermediate theorems. Theorem 1.2 is then conditional only on the
declared inputs of `main_thm_of_inputs_statement` (Lemma 7.3, Lemma 5.6, Lemma 5.5, the Section 2 inclusion Hölder estimate, Theorem 3.1, GT 8.11 and the three
radial-ODE lemma copies). -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- Theorem 1.2 (unit-form assembly over the intermediate steps): conditional only on the declared inputs. -/
theorem section7_main_thm_of_inputs : main_thm_of_inputs_statement :=
  main_thm_of_nodes section7_t7_ball_regularity section7_t7_geometry_of_regularity
    section7_t7_pointwise_linear section7_t7_rep_of_geometry section7_t7_baseline_of_sign
    section7_t7_path section7_t7_face_datum_of_sign section7_t7_setup_core_of_nodes
    section7_t7_setup_of_core section7_t7_rescale section7_first_mode section7_vw_to_int
    section7_ode_homogeneous section7_ode_super_of_hom section7_ode_crit_of_hom
    section7_t7_step34_super section7_t7_step34_crit section7_t7_super_of_nodes
    section7_t7_crit_of_nodes section7_t7_unit_of_nodes section7_dilation_h1_trace
    section7_t7_robin_dilation_of_transport section7_t7_dilation_of_transport

end PaperFormalization.Internal

end
