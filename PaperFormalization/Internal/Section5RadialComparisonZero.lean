module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperFormalization.Internal.ODEComparison
import PaperFormalization.Internal.Section5ScalarCalculusBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Zero-initial-value radial comparison

The `B = 0` branch of the radial comparison follows from the interval
maximum principle and the strict supersolution residual of the regularized radial barrier.
-/

set_option autoImplicit false

public section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace PaperFormalization.Internal

theorem section5_radial_zero_comparison_at_zero
    (d : ℕ) (hd : 1 ≤ d)
    (R₀ ε γ a : ℝ) (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ) (ha : 0 < a)
    (hquad : a ^ 2 + (d : ℝ) * a = 2 / γ) (V : ℝ → ℝ)
    (hV : ContDiffOn ℝ 2 V (Ioo (-R₀) R₀)) (_hV0' : deriv V 0 = 0)
    (hV0 : V 0 = 0)
    (hode : ∀ r ∈ Ioo 0 R₀,
      deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
        2 / (γ * (ε + r ^ 2)) * V r = 0) :
    ∀ (ρ R : ℝ), 0 < ρ → ρ < R → R < R₀ →
      |V ρ - V 0| ≤ ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * |V R - V 0| := by
  intro ρ R hρ hρR hRR
  let w : ℝ → ℝ := fun r => (ε + r ^ 2) ^ (a / 2)
  let k : ℝ := |V R| / w R
  have hqpos (r : ℝ) : 0 < ε + r ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg r)
  have hwpos (r : ℝ) : 0 < w r := Real.rpow_pos_of_pos (hqpos r) _
  have hk : 0 ≤ k := div_nonneg (abs_nonneg _) (hwpos R).le
  have hbar := section5_zero_barrier d ε γ a hε hγ hquad
  have hRmem (x : ℝ) (hx : x ∈ Ioo 0 R) : x ∈ Ioo (-R₀) R₀ :=
    ⟨(show -R₀ < 0 by linarith).trans hx.1, hx.2.trans hRR⟩
  have hVreg : ContDiffOn ℝ 2 V (Ioo 0 R) := hV.mono (fun x hx => hRmem x hx)
  have hbase : ContDiff ℝ ∞ (fun r : ℝ => ε + r ^ 2) := by fun_prop
  have hwreg : ContDiff ℝ ∞ w := by
    dsimp [w]
    exact hbase.rpow_const_of_ne (fun r => (hqpos r).ne')
  have hVcont : ContinuousOn V (Icc 0 R) :=
    hV.continuousOn.mono (by
      intro x hx
      exact ⟨(show -R₀ < 0 by linarith).trans_le hx.1, lt_of_le_of_lt hx.2 hRR⟩)
  have hwcont : ContinuousOn w (Icc 0 R) := hwreg.continuous.continuousOn
  have hVdiff : ∀ x ∈ Ioo 0 R, DifferentiableAt ℝ V x := by
    intro x hx
    exact (hVreg.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0)).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hVddiff : ∀ x ∈ Ioo 0 R, DifferentiableAt ℝ (deriv V) x := by
    intro x hx
    have hVderiv : ContDiffOn ℝ 1 (deriv V) (Ioo 0 R) :=
      hVreg.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    exact (hVderiv.differentiableOn (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hwDiff : ∀ x : ℝ, DifferentiableAt ℝ w x :=
    fun x => (hwreg.differentiable (by norm_num : (∞ : ℕ∞ω) ≠ 0)).differentiableAt
  have hwddiff : ∀ x ∈ Ioo 0 R, DifferentiableAt ℝ (deriv w) x := by
    intro x hx
    have hwderiv : ContDiffOn ℝ 1 (deriv w) (Ioo 0 R) :=
      hwreg.contDiffOn.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ ∞)
    exact (hwderiv.differentiableOn (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hfirst (s : ℝ) : EqOn (deriv (fun y => s * V y - k * w y))
      (fun x => s * deriv V x - k * deriv w x) (Ioo 0 R) := by
    intro x hx
    rw [deriv_fun_sub ((hVdiff x hx).const_mul s) ((hwDiff x).const_mul k)]
    rw [deriv_const_mul_field' s, deriv_const_mul_field' k]
  have hsecond (s : ℝ) : ∀ x ∈ Ioo 0 R,
      deriv (deriv (fun y => s * V y - k * w y)) x =
        s * deriv (deriv V) x - k * deriv (deriv w) x := by
    intro x hx
    rw [(hfirst s).deriv isOpen_Ioo hx]
    rw [deriv_fun_sub ((hVddiff x hx).const_mul s) ((hwddiff x hx).const_mul k)]
    rw [deriv_const_mul_field' s, deriv_const_mul_field' k]
  have hqcoef (x : ℝ) : 0 < 2 / (γ * (ε + x ^ 2)) :=
    div_pos (by norm_num) (mul_pos hγ (hqpos x))
  have hcont (s : ℝ) : ContinuousOn (fun x => s * V x - k * w x) (Icc 0 R) :=
    (continuousOn_const.mul hVcont).sub (continuousOn_const.mul hwcont)
  have hreg (s : ℝ) : ContDiffOn ℝ 2 (fun x => s * V x - k * w x) (Ioo 0 R) := by
    have hwregOn : ContDiffOn ℝ 2 w (Ioo 0 R) :=
      (hwreg.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffOn
    exact (contDiffOn_const.mul hVreg).sub (contDiffOn_const.mul hwregOn)
  have hdf (s : ℝ) : ∀ x ∈ Ioo 0 R, DifferentiableAt ℝ (fun y => s * V y - k * w y) x := by
    intro x hx
    exact (hreg s).differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0) |>.differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hddf (s : ℝ) : ∀ x ∈ Ioo 0 R,
      DifferentiableAt ℝ (deriv (fun y => s * V y - k * w y)) x := by
    intro x hx
    have hderivReg := (hreg s).deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    exact hderivReg.differentiableOn (by norm_num : (1 : ℕ∞ω) ≠ 0) |>.differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hL (s : ℝ) (x : ℝ) (hx : x ∈ Ioo 0 R) :
      0 ≤ deriv (deriv (fun y => s * V y - k * w y)) x +
        (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
          deriv (fun y => s * V y - k * w y) x -
        2 / (γ * (ε + x ^ 2)) * (s * V x - k * w x) := by
    have hVe := hode x ⟨hx.1, hx.2.trans hRR⟩
    have hWe := (hbar x hx.1).2
    have hpow : 0 < (ε + x ^ 2) ^ (a / 2 - 2) := Real.rpow_pos_of_pos (hqpos x) _
    rw [hsecond s x hx, hfirst s (x := x) hx]
    have hlin :
        s * deriv (deriv V) x - k * deriv (deriv w) x +
            (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
              (s * deriv V x - k * deriv w x) -
            2 / (γ * (ε + x ^ 2)) * (s * V x - k * w x) =
          s * (deriv (deriv V) x + (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
              deriv V x - 2 / (γ * (ε + x ^ 2)) * V x) -
          k * (deriv (deriv w) x + (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
              deriv w x - 2 / (γ * (ε + x ^ 2)) * w x) := by ring
    rw [hlin, hVe, hWe]
    calc
      0 ≤ k * (a ^ 2 * ε * (ε + x ^ 2) ^ (a / 2 - 2)) :=
        by positivity
      _ = s * 0 - k * (-a ^ 2 * ε * (ε + x ^ 2) ^ (a / 2 - 2)) := by ring
  have hstart (s : ℝ) (hs : s = 1 ∨ s = -1) : s * V 0 - k * w 0 ≤ 0 := by
    simpa [hV0] using
      (neg_nonpos.mpr (mul_nonneg hk (hwpos 0).le))
  have hwRpos : 0 < (ε + R ^ 2) ^ (a / 2) :=
    Real.rpow_pos_of_pos (hqpos R) _
  have hkwR : k * w R = |V R| := by
    dsimp [k, w]
    field_simp [ne_of_gt hwRpos]
  have hend (s : ℝ) (hs : s = 1 ∨ s = -1) : s * V R - k * w R ≤ 0 := by
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsV : s * V R ≤ |V R| := by
      calc
        s * V R ≤ |s * V R| := le_abs_self _
        _ = |V R| := by rw [abs_mul, habs]; simp
    linarith
  have hbound (s : ℝ) (hs : s = 1 ∨ s = -1) : s * V ρ - k * w ρ ≤ 0 := by
    have hmax := nonpos_on_Icc_of_deriv2_add_mul_deriv_sub_mul_nonneg
      0 R (fun x => s * V x - k * w x)
      (fun x => ((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2))
      (fun x => 2 / (γ * (ε + x ^ 2)))
      (hcont s) (hdf s) (hddf s) (fun x _ => hqcoef x) (fun x hx => hL s x hx)
      (hstart s hs) (hend s hs)
    exact hmax ρ ⟨hρ.le, hρR.le⟩
  have hkw : 0 ≤ k * w ρ := mul_nonneg hk (hwpos ρ).le
  have habs : |V ρ| ≤ k * w ρ := by
    apply abs_le.mpr
    constructor
    · have h := hbound (-1) (Or.inr rfl)
      norm_num at h
      linarith
    · have h := hbound 1 (Or.inl rfl)
      norm_num at h
      linarith
  have hratio : k * w ρ =
      ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * |V R| := by
    dsimp [k, w]
    rw [Real.div_rpow (le_of_lt (hqpos ρ)) (le_of_lt (hqpos R)) (a / 2)]
    field_simp [ne_of_gt hwRpos]
  simpa [hV0] using habs.trans_eq hratio

end PaperFormalization.Internal
