module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperFormalization.Internal.EulerParameters
import PaperFormalization.Internal.NormalizedEulerBasic
import PaperFormalization.Internal.NormalizedEulerLinear
import PaperFormalization.Internal.NormalizedEulerPower
import PaperFormalization.Internal.NormalizedEulerODE
import PaperFormalization.Internal.RadialEulerAlgebra
import PaperFormalization.Internal.ODEUniqueness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped ContDiff

public section

namespace PaperFormalization.Providers

open MeasureTheory Set Internal

theorem radial_ode_result
    (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 1 < γ →
        let α : ℝ :=
          (-((n : ℝ) - 1) +
            Real.sqrt (((n : ℝ) - 1) ^ 2 +
              4 * ((n : ℝ) - 2 + 2 / γ))) / 2
        let L : (ℝ → ℝ) → ℝ → ℝ := fun f r =>
          deriv (deriv f) r +
            (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv f r -
            (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * f r
        ∃ h : ℝ → ℝ,
          ContinuousOn h (Set.Icc 0 (1 / 2 : ℝ)) ∧
          ContDiffOn ℝ ∞ h (Set.Ioc 0 (1 / 2 : ℝ)) ∧
          (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L h r = 0) ∧
          h 0 = 0 ∧
          h (1 / 2) = 1 / 2 ∧
          (∀ k : ℝ → ℝ,
            ContinuousOn k (Set.Icc 0 (1 / 2 : ℝ)) →
            ContDiffOn ℝ ∞ k (Set.Ioc 0 (1 / 2 : ℝ)) →
            (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ), L k r = 0) →
            k 0 = 0 →
            k (1 / 2) = 1 / 2 →
            Set.EqOn k h (Set.Icc 0 (1 / 2 : ℝ))) ∧
          (∀ r ∈ Set.Ioo 0 (1 / 2 : ℝ),
            r < h r ∧ h r < min (C * r) (Real.rpow r α)) ∧
          StrictMonoOn h (Set.Icc 0 (1 / 2 : ℝ)) := by
  refine ⟨1 + Real.sqrt (1 + 1 / (4 * ε)), ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  intro γ hγ
  let α : ℝ :=
    (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
  let a : ℝ := (1 - α) / 2
  let b : ℝ := ((n : ℝ) + α) / 2
  let Y : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1,
    Real.rpow t (b - 1) * Real.rpow (1 - t) (a - 1) * Real.rpow (1 + x * t) (-a)
  let D : ℝ := Y ((1 / 2 : ℝ) ^ 2 / ε)
  let h : ℝ → ℝ := fun r => r * Y (r ^ 2 / ε) / D
  let L : (ℝ → ℝ) → ℝ → ℝ := fun f r =>
    deriv (deriv f) r +
      (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) * deriv f r -
      (((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2))) * f r
  change ∃ h : ℝ → ℝ,
    ContinuousOn h (Icc 0 (1 / 2 : ℝ)) ∧
    ContDiffOn ℝ ∞ h (Ioc 0 (1 / 2 : ℝ)) ∧
    (∀ r ∈ Ioo 0 (1 / 2 : ℝ), L h r = 0) ∧
    h 0 = 0 ∧ h (1 / 2) = 1 / 2 ∧
    (∀ k : ℝ → ℝ,
      ContinuousOn k (Icc 0 (1 / 2 : ℝ)) →
      ContDiffOn ℝ ∞ k (Ioc 0 (1 / 2 : ℝ)) →
      (∀ r ∈ Ioo 0 (1 / 2 : ℝ), L k r = 0) →
      k 0 = 0 → k (1 / 2) = 1 / 2 → EqOn k h (Icc 0 (1 / 2 : ℝ))) ∧
    (∀ r ∈ Ioo 0 (1 / 2 : ℝ),
      r < h r ∧ h r < min ((1 + Real.sqrt (1 + 1 / (4 * ε))) * r) (Real.rpow r α)) ∧
    StrictMonoOn h (Icc 0 (1 / 2 : ℝ))
  have hparams : 0 < a ∧ a < 1 / 2 ∧ 1 < b ∧
      a + b = ((n : ℝ) + 1) / 2 ∧ a * b = (1 - 1 / γ) / 2 :=
    euler_parameters_pos_and_identities n hn γ hγ
  obtain ⟨ha, ha_half, hb, _, _⟩ := hparams
  have hp : -a < 0 := neg_neg_of_pos ha
  have hbasic : ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ h (1 / 2) = 1 / 2 :=
    normalized_radial_eulerKernel_contDiff_and_endpoints a b (-a) ε ha hb.le hp.le hε
  have hode : ∀ r ∈ Ioo 0 (1 / 2 : ℝ), L h r = 0 := by
    intro r hr
    exact normalized_radial_eulerKernel_ode n hn γ ε r hγ hε hr.1
  refine ⟨h, hbasic.1.continuous.continuousOn, hbasic.1.contDiffOn, hode,
    hbasic.2.1, hbasic.2.2, ?_, ?_, ?_⟩
  · intro k hkcont hksmooth hkeq hk0 hkR
    exact eqOn_Icc_of_deriv2_add_mul_deriv_sub_mul_eq_zero
      0 (1 / 2 : ℝ) k h
      (fun r => ((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2))
      (fun r => ((n : ℝ) - 2) / r ^ 2 + (2 / γ) * (1 / (ε + r ^ 2)))
      hkcont hbasic.1.continuous.continuousOn
      (hksmooth.mono (fun _ hr => ⟨hr.1, hr.2.le⟩)) hbasic.1.contDiffOn
      (fun r _ => radial_ode_zeroth_coefficient_pos n hn γ ε r
        (zero_lt_one.trans hγ) hε)
      hkeq hode (hk0.trans hbasic.2.1.symm) (hkR.trans hbasic.2.2.symm)
  · intro r hr
    refine ⟨lt_normalized_radial_eulerKernel a b (-a) ε r ha hb.le hp hε hr,
      lt_min ?_ ?_⟩
    · exact normalized_eulerKernel_lt_linear a b ε r ha ha_half.le hb.le hε hr.1
    · have hexp : 1 - 2 * a = α := by dsimp only [a]; ring
      have hpower := normalized_radial_eulerKernel_lt_rpow a b ε r ha ha_half hb.le hε hr
      simpa only [hexp] using hpower
  · exact (strictMono_normalized_radial_eulerKernel a b (-a) ε ha hb.le hp.le
      (by linarith only [ha_half]) hε).strictMonoOn (Icc 0 (1 / 2 : ℝ))

end PaperFormalization.Providers
