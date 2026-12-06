module

public import PaperFormalization.Internal.Section5UHStatementsB6B12
public import PaperFormalization.Internal.Section5UHReflection

/-! # Section 5 (Lemma 5.5): odd continuous representative -/

set_option autoImplicit false

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
theorem section5_odd_continuous_representative : section5_odd_continuous_representative_statement := by
  intro n a Q j S v w refl hS hSi hv hvw hw x hx
  have e : refl = fun x => a + section5ReflL Q j (x - a) := by
    funext x; exact section5Refl_eq a Q j x
  rw [e] at hSi hw ⊢
  exact section5_odd_aux _ (section5Refl_measurePreserving a Q j)
    (by fun_prop) S v w hS hSi hv hvw hw x hx

end PaperFormalization.Internal
