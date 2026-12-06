module

public import PaperFormalization.Internal.Section2SepRegularityStatement
import PaperFormalization.Internal.Section2SepRegularityCore
import PaperFormalization.Internal.GT836LocalConormal
import PaperFormalization.Internal.Section5UHLocalTrace
import PaperFormalization.Internal.Section2FixedShapeCharacter
import PaperFormalization.Internal.Section2InclusionNeumannTranslate
import PaperFormalization.Internal.Section5UHStatementsT1A5
import PaperFormalization.Internal.Section2FixedShapeStatement

/-! # `section2_separated_local_regularity`

The separated regularity is the separated Hölder estimate combined with the local conormal estimate,
the interior estimate and the gluing of representatives. The reduction `section2_sep_reg_of_parts`
is discharged by the local conormal estimate (`gt836_local_conormal`), the local trace
continuity (`section5_local_trace_continuous`), the fixed-shape character
(`section2_fixed_shape_character`) and the translation invariance of the frozen `C¹,β` character
(`section2_inclusion_neumann_character_translate`). GT 8.36, Dong–Li 2.6 and Evans–Morrey enter
only as the premises of the statement. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Separated regularity: near `x₀ ∈ ∂Dᵢ` with `B(x₀, 4r) ⊆ Ω` missing the other inclusion,
the plus phase is `C¹,β` on `U ∩ B(x₀, r)` with bound `C (1 + 1/kᵢ) ‖φ‖∞`, `C` chosen before the
placement, the domain, the coefficients and the solution. -/
theorem section2_separated_local_regularity : section2_separated_local_regularity_statement :=
  section2_sep_reg_of_parts gt836_local_conormal section5_local_trace_continuous
    section2_fixed_shape_character
    (fun _ β r M _ _ _ hD h => section2_inclusion_neumann_character_translate β r M hD h)

end PaperFormalization.Internal

end
