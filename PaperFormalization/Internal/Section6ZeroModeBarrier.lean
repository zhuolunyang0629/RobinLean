module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PaperFormalization.Internal.ODEComparison
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Lemma 6.1: the power barrier `r ^ a` and the one-sided comparison

For `n = 2` the radial zero-mode operator is
`L₀ w = w'' + (2 r / (ε + r²)) w' - 2 / (γ (ε + r²)) w` (the `(d - 1) / r` term vanishes, `d = 1`).
For `0 < a ≤ 1` with `a² + a ≤ 2 / γ` (in particular `a = min α 1`, `α (α + 1) = 2 / γ`),
`(ε + r²) r^{2-a} L₀ (r ^ a) = a (a - 1) ε + (a² + a - 2 / γ) r² ≤ 0` on `(0, ∞)`.
The comparison lemma applies the interval maximum principle to `f = s V - c₀ - k r ^ a`.
-/

set_option autoImplicit false

public section

open Set
open scoped ContDiff

namespace PaperFormalization.Internal

/-- The barrier residual of `r ^ a` for the `d = 1` radial operator is nonpositive. -/
theorem section6_power_barrier (d : ℕ) (hd : (d : ℝ) = 1) (ε γ a : ℝ) (hε : 0 < ε)
    (hγ : 0 < γ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hquad : a ^ 2 + a ≤ 2 / γ) (x : ℝ) (hx : 0 < x) :
    a * ((a - 1) * x ^ (a - 1 - 1)) + (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
        (a * x ^ (a - 1)) - 2 / (γ * (ε + x ^ 2)) * x ^ a ≤ 0 := by
  have hE : 0 < ε + x ^ 2 := by positivity
  have hP : 0 < x ^ (a - 1 - 1) := Real.rpow_pos_of_pos hx _
  have h1 : x ^ (a - 1) = x ^ (a - 1 - 1) * x := by
    rw [Real.rpow_sub_one hx.ne' (a - 1)]
    field_simp
  have h2 : x ^ a = x ^ (a - 1 - 1) * x * x := by
    rw [← h1, Real.rpow_sub_one hx.ne' a]
    field_simp
  have hkey : a * ((a - 1) * x ^ (a - 1 - 1)) + (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
        (a * x ^ (a - 1)) - 2 / (γ * (ε + x ^ 2)) * x ^ a =
      x ^ (a - 1 - 1) / (ε + x ^ 2) *
        (a * (a - 1) * ε + (a ^ 2 + a - 2 / γ) * x ^ 2) := by
    rw [h1, h2, hd]
    field_simp
    ring
  rw [hkey]
  apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg hP.le hE.le)
  apply add_nonpos
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ha0.le (by linarith)) hε.le
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)

/-- One-sided comparison with the power barrier: if `s V - c₀ - k r ^ a ≤ 0` at `r = 0` and
`r = R`, with `c₀, k ≥ 0`, then it is `≤ 0` on `[0, R]`. -/
theorem section6_power_comparison_core (d : ℕ) (hd : (d : ℝ) = 1)
    (R₀ ε γ a : ℝ) (hε : 0 < ε) (hγ : 0 < γ) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hquad : a ^ 2 + a ≤ 2 / γ) (V : ℝ → ℝ)
    (hV : ContDiffOn ℝ 2 V (Ioo (-R₀) R₀))
    (hode : ∀ r ∈ Ioo 0 R₀,
      deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
        2 / (γ * (ε + r ^ 2)) * V r = 0)
    (s c₀ k R : ℝ) (hc₀ : 0 ≤ c₀) (hk : 0 ≤ k) (hR : 0 < R) (hRR : R < R₀)
    (h0 : s * V 0 - c₀ ≤ 0) (hend : s * V R - c₀ - k * R ^ a ≤ 0) :
    ∀ x ∈ Icc 0 R, s * V x - c₀ ≤ k * x ^ a := by
  let f : ℝ → ℝ := fun y => s * V y - c₀ - k * y ^ a
  have hsub : Ioo 0 R ⊆ Ioo (-R₀) R₀ := fun x hx =>
    ⟨(show -R₀ < 0 by linarith).trans hx.1, hx.2.trans hRR⟩
  have hVreg : ContDiffOn ℝ 2 V (Ioo 0 R) := hV.mono hsub
  have hVcont : ContinuousOn V (Icc 0 R) :=
    hV.continuousOn.mono (fun x hx =>
      ⟨(show -R₀ < 0 by linarith).trans_le hx.1, lt_of_le_of_lt hx.2 hRR⟩)
  have hVdiff : ∀ x ∈ Ioo 0 R, DifferentiableAt ℝ V x := fun x hx =>
    (hVreg.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0)).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hVderiv : ContDiffOn ℝ 1 (deriv V) (Ioo 0 R) :=
    hVreg.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hVddiff : ∀ x ∈ Ioo 0 R, DifferentiableAt ℝ (deriv V) x := fun x hx =>
    (hVderiv.differentiableOn (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hfirstAt (x : ℝ) (hx : x ∈ Ioo 0 R) :
      HasDerivAt f (s * deriv V x - k * (a * x ^ (a - 1))) x :=
    ((((hVdiff x hx).hasDerivAt.const_mul s).sub_const c₀).sub
      ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul k))
  have hfirst : EqOn (deriv f) (fun y => s * deriv V y - k * (a * y ^ (a - 1))) (Ioo 0 R) :=
    fun x hx => (hfirstAt x hx).deriv
  have hsecond (x : ℝ) (hx : x ∈ Ioo 0 R) :
      deriv (deriv f) x = s * deriv (deriv V) x - k * (a * ((a - 1) * x ^ (a - 1 - 1))) := by
    rw [hfirst.deriv isOpen_Ioo hx]
    exact (((hVddiff x hx).hasDerivAt.const_mul s).sub
      (((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul a).const_mul k)).deriv
  have hdf : ∀ x ∈ Ioo 0 R, DifferentiableAt ℝ f x := fun x hx =>
    (hfirstAt x hx).differentiableAt
  have hddf : ∀ x ∈ Ioo 0 R, DifferentiableAt ℝ (deriv f) x := by
    intro x hx
    have hg : DifferentiableAt ℝ (fun y => s * deriv V y - k * (a * y ^ (a - 1))) x :=
      (((hVddiff x hx).hasDerivAt.const_mul s).sub
        (((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul a).const_mul k)).differentiableAt
    exact hg.congr_of_eventuallyEq (hfirst.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))
  have hcont : ContinuousOn f (Icc 0 R) :=
    ((continuousOn_const.mul hVcont).sub continuousOn_const).sub
      (continuousOn_const.mul (Real.continuous_rpow_const ha0.le).continuousOn)
  have hqcoef (x : ℝ) : 0 < 2 / (γ * (ε + x ^ 2)) := by positivity
  have hL (x : ℝ) (hx : x ∈ Ioo 0 R) :
      0 ≤ deriv (deriv f) x + (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) * deriv f x -
        2 / (γ * (ε + x ^ 2)) * f x := by
    have hVe := hode x ⟨hx.1, hx.2.trans hRR⟩
    have hbar := section6_power_barrier d hd ε γ a hε hγ ha0 ha1 hquad x hx.1
    have hc : 0 ≤ 2 / (γ * (ε + x ^ 2)) * c₀ := mul_nonneg (hqcoef x).le hc₀
    rw [hsecond x hx, hfirst hx]
    have hlin :
        s * deriv (deriv V) x - k * (a * ((a - 1) * x ^ (a - 1 - 1))) +
            (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
              (s * deriv V x - k * (a * x ^ (a - 1))) -
            2 / (γ * (ε + x ^ 2)) * f x =
          s * (deriv (deriv V) x + (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
              deriv V x - 2 / (γ * (ε + x ^ 2)) * V x) +
          2 / (γ * (ε + x ^ 2)) * c₀ -
          k * (a * ((a - 1) * x ^ (a - 1 - 1)) + (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
              (a * x ^ (a - 1)) - 2 / (γ * (ε + x ^ 2)) * x ^ a) := by
      simp only [f]
      ring
    rw [hlin, hVe, mul_zero, zero_add]
    have hkb : k * (a * ((a - 1) * x ^ (a - 1 - 1)) +
        (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) * (a * x ^ (a - 1)) -
          2 / (γ * (ε + x ^ 2)) * x ^ a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk hbar
    linarith
  have hstart : f 0 ≤ 0 := by
    simp only [f]
    rw [Real.zero_rpow ha0.ne', mul_zero, sub_zero]
    exact h0
  have hmax := nonpos_on_Icc_of_deriv2_add_mul_deriv_sub_mul_nonneg
    0 R f
    (fun x => ((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2))
    (fun x => 2 / (γ * (ε + x ^ 2)))
    hcont hdf hddf (fun x _ => hqcoef x) (fun x hx => hL x hx) hstart hend
  intro x hx
  have hfx := hmax x hx
  simp only [f] at hfx
  linarith

end PaperFormalization.Internal

end
