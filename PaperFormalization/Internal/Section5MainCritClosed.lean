module

public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5MainStatements7
public import PaperFormalization.Internal.Section5MainDir
public import PaperFormalization.Internal.Section5MainCrit

/-! # Theorem 1.1, critical case: `main_critical_symmetric_statement`, closed

`section5_main_critical_symmetric_of_dir` applied to the reduced Dirichlet
problem (`section5_reduced_dirichlet_exists`, module `Section5MainDir`). -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The critical case of Theorem 1.1 (`μγ = 1`, thin core). -/
theorem section5_main_critical_symmetric : main_critical_symmetric_statement :=
  section5_main_critical_symmetric_of_dir section5_reduced_dirichlet_exists

end PaperFormalization.Internal

end
