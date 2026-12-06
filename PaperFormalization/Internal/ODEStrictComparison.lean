module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import PaperFormalization.Internal.ODEComparison
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-! # A strict scalar interval maximum principle

This ordinary conditional comparison supplies the strict interior inequality
needed for a strict subsolution. Applications must prove every input premise.
-/

set_option autoImplicit false
public section
open Set Filter
open scoped Topology
namespace PaperFormalization.Internal

/-- A strictly positive differential residual and nonpositive boundary values
force strict negativity throughout the open interval. -/
theorem neg_on_Ioo_of_deriv2_add_mul_deriv_sub_mul_pos
    (a b : ℝ) (f p q : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hdf : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hddf : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv f) x)
    (hq : ∀ x ∈ Ioo a b, 0 < q x)
    (hL : ∀ x ∈ Ioo a b,
      0 < deriv (deriv f) x + p x * deriv f x - q x * f x)
    (ha : f a ≤ 0) (hb : f b ≤ 0) :
    ∀ x ∈ Ioo a b, f x < 0 := by
  have hnonpos := nonpos_on_Icc_of_deriv2_add_mul_deriv_sub_mul_nonneg
    a b f p q hf hdf hddf hq (fun x hx => (hL x hx).le) ha hb
  intro x hx
  by_contra hnot
  have hxzero : f x = 0 := le_antisymm (hnonpos x ⟨hx.1.le, hx.2.le⟩)
    (le_of_not_gt hnot)
  have hmax : IsMaxOn f (Icc a b) x := by
    intro y hy
    rw [hxzero]
    exact hnonpos y hy
  have hlocalmax : IsLocalMax f x := hmax.isLocalMax (Icc_mem_nhds hx.1 hx.2)
  have hfirst : deriv f x = 0 :=
    hlocalmax.hasDerivAt_eq_zero (hdf x hx).hasDerivAt
  have hsecondpos : 0 < deriv (deriv f) x := by
    simpa only [hfirst, hxzero, mul_zero, add_zero, sub_zero] using hL x hx
  have hlocalmin : IsLocalMin f x :=
    isLocalMin_of_deriv_deriv_pos hsecondpos hfirst (hdf x hx).continuousAt
  have hconstant : f =ᶠ[𝓝 x] (fun _ => f x) :=
    (hlocalmax.and hlocalmin).mono (fun _ hy => le_antisymm hy.1 hy.2)
  have hderivconstant : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] deriv f :=
    hconstant.deriv.symm.mono (fun _ hy => by simpa only [deriv_const] using hy)
  have hzero : deriv (deriv f) x = 0 :=
    ((hddf x hx).hasDerivAt.congr_of_eventuallyEq hderivconstant).unique
      (hasDerivAt_const x (0 : ℝ))
  exact hsecondpos.ne' hzero

end PaperFormalization.Internal
