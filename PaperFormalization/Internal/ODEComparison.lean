module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# A scalar interval maximum principle

This conditional calculus lemma does not construct an ODE solution. Applications must
establish the regularity, coefficient sign, differential inequality, and endpoint bounds.
No derivative at an interval endpoint is required.
-/

public section

open Set Filter
open scoped Topology

namespace PaperFormalization.Internal

/-- A function satisfying a scalar second-order differential inequality with a strictly
negative zeroth-order coefficient and nonpositive endpoint values is nonpositive. -/
theorem nonpos_on_Icc_of_deriv2_add_mul_deriv_sub_mul_nonneg
    (a b : ℝ) (f p q : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hdf : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hddf : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv f) x)
    (hq : ∀ x ∈ Ioo a b, 0 < q x)
    (hL : ∀ x ∈ Ioo a b,
      0 ≤ deriv (deriv f) x + p x * deriv f x - q x * f x)
    (ha : f a ≤ 0) (hb : f b ≤ 0) :
    ∀ x ∈ Icc a b, f x ≤ 0 := by
  intro x hx
  by_contra hfx
  have hxpos : 0 < f x := lt_of_not_ge hfx
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hf
  have hcpos : 0 < f c := lt_of_lt_of_le hxpos (hmax hx)
  have hac : a < c := by
    rcases lt_or_eq_of_le hc.1 with h | h
    · exact h
    · exact False.elim (hcpos.not_ge (h ▸ ha))
  have hcb : c < b := by
    rcases lt_or_eq_of_le hc.2 with h | h
    · exact h
    · exact False.elim (hcpos.not_ge (h.symm ▸ hb))
  have hcopen : c ∈ Ioo a b := ⟨hac, hcb⟩
  have hlocalmax : IsLocalMax f c := hmax.isLocalMax (Icc_mem_nhds hac hcb)
  have hfirst : deriv f c = 0 :=
    hlocalmax.hasDerivAt_eq_zero (hdf c hcopen).hasDerivAt
  have hineq := hL c hcopen
  rw [hfirst, mul_zero, add_zero] at hineq
  have hsecondpos : 0 < deriv (deriv f) c :=
    lt_of_lt_of_le (mul_pos (hq c hcopen) hcpos) (sub_nonneg.mp hineq)
  have hlocalmin : IsLocalMin f c :=
    isLocalMin_of_deriv_deriv_pos hsecondpos hfirst (hdf c hcopen).continuousAt
  have hconstant : f =ᶠ[𝓝 c] (fun _ => f c) :=
    (hlocalmax.and hlocalmin).mono (fun _ hy => le_antisymm hy.1 hy.2)
  have hderivconstant : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 c] deriv f := by
    exact hconstant.deriv.symm.mono (fun _ hy => by
      simpa only [deriv_const] using hy)
  have hzero : deriv (deriv f) c = 0 :=
    ((hddf c hcopen).hasDerivAt.congr_of_eventuallyEq hderivconstant).unique
      (hasDerivAt_const c (0 : ℝ))
  exact hsecondpos.ne' hzero

end PaperFormalization.Internal
