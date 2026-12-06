module

public import PaperFormalization.Internal.Section7LinearNodeStatements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Section 7, Lemma 7.3: odd symmetry from the transport and uniqueness steps -/

set_option autoImplicit false

public section

open MeasureTheory Filter

namespace PaperFormalization.Internal

/-- **Odd symmetry from the transport and uniqueness steps.** -/
theorem section7_linear_reflection_of_nodes (htr : section7_linear_solution_reflection_statement)
    (huniq : section7_linear_uniqueness_statement) : section7_linear_reflection_statement := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap hΩc hDc γ hγ k hk
    j s hs hΩR hDR U V SΩ φ g hg hφ u hu
  obtain ⟨w, hw, h1, h2, h3, h4⟩ := htr n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap γ hγ k hk j s hs hΩR hDR φ g hg hφ u hu
  have heq : u = w := huniq n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance
    hgap hΩc hDc γ hγ k hk φ φ (ae_eq_refl _) u w hu hw
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  subst heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h1] with x hx
    linear_combination (-s) * hx - u.val.fst.fst (gt836ReflectionIsometry j x) * hss
  · filter_upwards [h2] with x hx
    have e := congrArg (fun z => s • gt836ReflectionIsometry j z) hx
    simp only [map_smul, gt836ReflectionIsometry_involution, smul_smul, hss, one_smul] at e
    exact e.symm
  · filter_upwards [h3] with x hx
    linear_combination (-s) * hx - u.val.snd.fst (gt836ReflectionIsometry j x) * hss
  · filter_upwards [h4] with x hx
    have e := congrArg (fun z => s • gt836ReflectionIsometry j z) hx
    simp only [map_smul, gt836ReflectionIsometry_involution, smul_smul, hss, one_smul] at e
    exact e.symm

end PaperFormalization.Internal

end
