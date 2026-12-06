module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperFormalization.Internal.ODEComparison
import PaperFormalization.Internal.Section5ScalarCalculusBarrier
import PaperFormalization.Internal.Section5RadialComparisonSign
import PaperFormalization.Internal.Section5RadialComparisonZero
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radial comparison for arbitrary center value, using the regularized radial barrier. -/

set_option autoImplicit false
public section
open Set
open scoped ContDiff
namespace PaperFormalization.Internal


theorem section5_radial_zero_comparison_of_positive_initial
    (d : ℕ) (hd : 1 ≤ d)
    (R₀ ε γ a : ℝ) (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ) (ha : 0 < a)
    (hquad : a ^ 2 + (d : ℝ) * a = 2 / γ) (V : ℝ → ℝ)
    (hV : ContDiffOn ℝ 2 V (Ioo (-R₀) R₀)) (hV0' : deriv V 0 = 0)
    (hV0 : 0 < V 0)
    (hode : ∀ r ∈ Ioo 0 R₀,
      deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
        2 / (γ * (ε + r ^ 2)) * V r = 0) :
    ∀ (ρ R : ℝ), 0 < ρ → ρ < R → R < R₀ →
      |V ρ - V 0| ≤ ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * |V R - V 0| := by
  intro ρ R hρ hρR hRR
  let w : ℝ → ℝ := fun r => (ε + r ^ 2) ^ (a / 2)
  let k : ℝ := (V R - V 0) / w R
  let f : ℝ → ℝ := fun r => V r - V 0 - k * w r
  have hqpos (r : ℝ) : 0 < ε + r ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg r)
  have hwpos (r : ℝ) : 0 < w r := Real.rpow_pos_of_pos (hqpos r) _
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr (le_of_lt (section5_radial_positive_initial_strict_increase
    d hd R₀ ε γ hR₀ hε hγ V hV hV0' hV0 hode R ⟨lt_trans hρ hρR, hRR⟩))) (hwpos R).le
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
      exact ⟨(show -R₀ < 0 by linarith).trans_le hx.1,
        lt_of_le_of_lt hx.2 hRR⟩)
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
  have hfirst : EqOn (deriv f) (fun x => deriv V x - k * deriv w x) (Ioo 0 R) := by
    intro x hx
    change deriv (fun y => V y - V 0 - k * w y) x = _
    rw [deriv_fun_sub ((hVdiff x hx).sub_const (V 0)) ((hwDiff x).const_mul k)]
    rw [deriv_sub_const, deriv_const_mul_field' k]
  have hsecond (x : ℝ) (hx : x ∈ Ioo 0 R) :
      deriv (deriv f) x = deriv (deriv V) x - k * deriv (deriv w) x := by
    rw [(hfirst.deriv isOpen_Ioo hx)]
    rw [deriv_fun_sub (hVddiff x hx) ((hwddiff x hx).const_mul k)]
    rw [deriv_const_mul_field' k]
  have hqcoef (x : ℝ) : 0 < 2 / (γ * (ε + x ^ 2)) :=
    div_pos (by norm_num) (mul_pos hγ (hqpos x))
  have hL (x : ℝ) (hx : x ∈ Ioo 0 R) :
      0 ≤ deriv (deriv f) x + (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
          deriv f x - 2 / (γ * (ε + x ^ 2)) * f x := by
    have hxR : x ∈ Ioo 0 R₀ := ⟨hx.1, hx.2.trans hRR⟩
    have hVe := hode x hxR
    have hWe := (hbar x hx.1).2
    rw [hsecond x hx, hfirst hx]
    have hlin :
        deriv (deriv V) x - k * deriv (deriv w) x +
            (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
              (deriv V x - k * deriv w x) -
            2 / (γ * (ε + x ^ 2)) * (V x - V 0 - k * w x) =
          (deriv (deriv V) x + (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
              deriv V x - 2 / (γ * (ε + x ^ 2)) * V x) +
          2 / (γ * (ε + x ^ 2)) * V 0 - k *
            (deriv (deriv w) x + (((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2)) *
              deriv w x - 2 / (γ * (ε + x ^ 2)) * w x) := by ring
    rw [hlin, hVe, hWe]
    have hforce : 0 ≤ 2 / (γ * (ε + x ^ 2)) * V 0 := by positivity
    have hbarforce : 0 ≤ k * (a ^ 2 * ε * (ε + x ^ 2) ^ (a / 2 - 2)) := by positivity
    nlinarith
  have hstart : f 0 ≤ 0 := by
    dsimp [f]
    simp only [sub_self, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hk (hwpos 0).le)
  have hwRpos : 0 < (ε + R ^ 2) ^ (a / 2) := Real.rpow_pos_of_pos (hqpos R) _
  have hkwR : k * w R = V R - V 0 := by
    dsimp [k, w]
    field_simp [ne_of_gt hwRpos]
  have hend : f R ≤ 0 := by
    dsimp [f]
    rw [hkwR]
    ring_nf
    norm_num
  have hVcont' (x : ℝ) (hx : x ∈ Ioo 0 R) : x ∈ Ioo 0 R₀ :=
    ⟨hx.1, hx.2.trans hRR⟩
  have hVrho : V 0 < V ρ :=
    section5_radial_positive_initial_strict_increase d hd R₀ ε γ hR₀ hε hγ V
      hV hV0' hV0 hode ρ ⟨hρ, lt_trans hρR hRR⟩
  have hVR : V 0 < V R :=
    section5_radial_positive_initial_strict_increase d hd R₀ ε γ hR₀ hε hγ V
      hV hV0' hV0 hode R ⟨lt_trans hρ hρR, hRR⟩
  have hcont : ContinuousOn f (Icc 0 R) := by
    dsimp [f]
    exact (hVcont.sub continuousOn_const).sub (continuousOn_const.mul hwcont)
  have hreg : ContDiffOn ℝ 2 f (Ioo 0 R) := by
    have hwregOn : ContDiffOn ℝ 2 w (Ioo 0 R) :=
      (hwreg.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffOn
    dsimp [f]
    exact (hVreg.sub contDiffOn_const).sub (contDiffOn_const.mul hwregOn)
  have hdf : ∀ x ∈ Ioo 0 R, DifferentiableAt ℝ f x := by
    intro x hx
    exact (hreg.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0)).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hddf : ∀ x ∈ Ioo 0 R, DifferentiableAt ℝ (deriv f) x := by
    intro x hx
    have hderivReg := hreg.deriv_of_isOpen isOpen_Ioo
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    exact hderivReg.differentiableOn (by norm_num : (1 : ℕ∞ω) ≠ 0) |>.differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hmax := nonpos_on_Icc_of_deriv2_add_mul_deriv_sub_mul_nonneg
    0 R f
    (fun x => ((d : ℝ) - 1) / x + 2 * x / (ε + x ^ 2))
    (fun x => 2 / (γ * (ε + x ^ 2)))
    hcont hdf hddf (fun x hx => hqcoef x) (fun x hx => hL x hx) hstart hend
  have hfρ := hmax ρ ⟨hρ.le, hρR.le⟩
  have hboundρ : V ρ - V 0 ≤ k * w ρ := by
    dsimp [f] at hfρ
    linarith
  have hqρpos : 0 < ε + ρ ^ 2 := hqpos ρ
  have hratio : k * w ρ =
      ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * (V R - V 0) := by
    dsimp [k, w]
    rw [Real.div_rpow (le_of_lt hqρpos) (le_of_lt (hqpos R)) (a / 2)]
    field_simp [ne_of_gt hwRpos]
  calc
    |V ρ - V 0| = V ρ - V 0 := abs_of_nonneg (sub_nonneg.mpr hVrho.le)
    _ ≤ k * w ρ := hboundρ
    _ = ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * |V R - V 0| := by
      rw [hratio, abs_of_nonneg (sub_nonneg.mpr hVR.le)]


theorem section5_radial_zero_comparison
    (d : ℕ) (hd : 1 ≤ d)
    (R₀ ε γ a : ℝ) (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ) (ha : 0 < a)
    (hquad : a ^ 2 + (d : ℝ) * a = 2 / γ) (V : ℝ → ℝ)
    (hV : ContDiffOn ℝ 2 V (Ioo (-R₀) R₀)) (hV0' : deriv V 0 = 0)
    (hode : ∀ r ∈ Ioo 0 R₀,
      deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
        2 / (γ * (ε + r ^ 2)) * V r = 0) :
    ∀ (ρ R : ℝ), 0 < ρ → ρ < R → R < R₀ →
      |V ρ - V 0| ≤ ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * |V R - V 0| := by
  intro ρ R hρ hρR hRR
  by_cases hV0zero : V 0 = 0
  · exact section5_radial_zero_comparison_at_zero d hd R₀ ε γ a hR₀ hε hγ ha hquad
      V hV hV0' hV0zero hode ρ R hρ hρR hRR
  by_cases hV0pos : 0 < V 0
  · exact section5_radial_zero_comparison_of_positive_initial d hd R₀ ε γ a hR₀ hε hγ ha
      hquad V hV hV0' hV0pos hode ρ R hρ hρR hRR
  · have hV0neg : V 0 < 0 := by
      by_contra hnot
      have hle : V 0 ≤ 0 := le_of_not_gt hV0pos
      have hge : 0 ≤ V 0 := le_of_not_gt hnot
      exact hV0zero (le_antisymm hle hge)
    let W : ℝ → ℝ := fun r => -V r
    have hWreg : ContDiffOn ℝ 2 W (Ioo (-R₀) R₀) := by
      simpa [W] using hV.neg
    have hW0' : deriv W 0 = 0 := by
      change deriv (-V) 0 = 0
      rw [deriv.neg, hV0']
      simp
    have hW0 : 0 < W 0 := by
      simpa [W] using neg_pos.mpr hV0neg
    have hWfirst : deriv (-V) = -deriv V := by
      funext r
      exact deriv.neg
    have hWsecond : deriv (deriv (-V)) = -deriv (deriv V) := by
      rw [hWfirst, deriv.neg']
      rfl
    have hWode : ∀ r ∈ Ioo 0 R₀,
        deriv (deriv W) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv W r -
          2 / (γ * (ε + r ^ 2)) * W r = 0 := by
      intro r hr
      change deriv (deriv (-V)) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) *
        deriv (-V) r - 2 / (γ * (ε + r ^ 2)) * (-V r) = 0
      rw [hWsecond, hWfirst]
      change -deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) *
        (-deriv V r) - 2 / (γ * (ε + r ^ 2)) * (-V r) = 0
      calc
        _ = -(deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) *
            deriv V r - 2 / (γ * (ε + r ^ 2)) * V r) := by ring
        _ = 0 := by rw [hode r hr]; simp
    have hcomp := section5_radial_zero_comparison_of_positive_initial d hd R₀ ε γ a hR₀ hε hγ ha
      hquad W hWreg hW0' hW0 hWode ρ R hρ hρR hRR
    have hleftArg : W ρ - W 0 = -(V ρ - V 0) := by dsimp [W]; ring
    have hleft : |W ρ - W 0| = |V ρ - V 0| := by
      calc
        |W ρ - W 0| = |-(V ρ - V 0)| := congrArg abs hleftArg
        _ = |V ρ - V 0| := abs_neg _
    have hrightArg : W R - W 0 = -(V R - V 0) := by dsimp [W]; ring
    have hright : |W R - W 0| = |V R - V 0| := by
      calc
        |W R - W 0| = |-(V R - V 0)| := congrArg abs hrightArg
        _ = |V R - V 0| := abs_neg _
    calc
      |V ρ - V 0| = |W ρ - W 0| := hleft.symm
      _ ≤ ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * |W R - W 0| := hcomp
      _ = ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * |V R - V 0| := by rw [hright]

end PaperFormalization.Internal
