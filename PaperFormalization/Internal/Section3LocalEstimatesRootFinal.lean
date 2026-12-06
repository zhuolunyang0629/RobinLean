module

public import PaperFormalization.Internal.Section3LocalEstimatesRoot
public import PaperFormalization.Internal.Section3MeanControl

/-! # Section 3 root, final form

`section3_local_estimates_of_dong27_of_mean_control` takes `section3_local_estimates_root_mean_input`,
whose body is identical to `section3_mean_control_statement`, so the proved mean control theorem
`section3_mean_control` discharges it definitionally. Only the Dong premise remains, as the first
hypothesis of `section3_local_estimates_of_dong27_statement`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Theorem 3.1 conditional only on the Dong premise. -/
theorem section3_local_estimates_of_dong27 : section3_local_estimates_of_dong27_statement :=
  section3_local_estimates_of_dong27_of_mean_control section3_mean_control

end PaperFormalization.Internal

end
