module

public import PaperFormalization.Internal.Section5ReducedDecayInterfaces
import PaperFormalization.Internal.Section5ZeroBoundaryScaledOfUnitBall
import PaperFormalization.Internal.Section5LinftyBoundLemma53

/-! # Lemma 5.3 on `B_R` by dilation

The dilation argument `section5_zero_boundary_scaled_bound_of_unit_ball`
applied to the internal Lemma 5.3 `section5_inhomogeneous_nonnegative_s_internal`.
-/

set_option autoImplicit false

public section

open PaperFormalization

namespace PaperFormalization.Internal

/-- `‖u‖_{L∞(B_R)} ≤ C (‖F‖ + ‖G‖) R ^ (1 + σ - 2 s)` for zero-boundary reduced
solutions on `B_R`, with `C` chosen before `ε, γ, R`. -/
theorem section5_zero_boundary_scaled_bound : section5_zero_boundary_scaled_bound_statement :=
  section5_zero_boundary_scaled_bound_of_unit_ball section5_inhomogeneous_nonnegative_s_internal

end PaperFormalization.Internal

end
