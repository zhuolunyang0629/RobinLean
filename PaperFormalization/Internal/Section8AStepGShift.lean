module

public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsSphere
public import PaperFormalization.Internal.Section5UHThinSymmetricArith
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # ASTEP-G (Section 8): the tangential shift `ℓ`

The weighted input `s8WeightedInput` gives the reduced solution `vb = b − ℓ` (`b` the fibre average of `V`) only
almost everywhere, with `|ℓ t| ≤ L₀‖t‖` and `ℓ` not assumed continuous. With the continuous representative `v` of
Proposition 5.1: `b − v` is continuous and `= ℓ` a.e. on `ball 0 R`, hence `|b − v| ≤ L₀ρ` on
`ball 0 ρ` (`ρ ≤ R`); so `|v| ≤ K + L₀R` on `ball 0 R`, and the pointed sphere norm of `b − b(0)` at radius `ρ` is at
most that of `v − v(0)` plus `2·L₀·2ρ`; the extra term is `≤ 4L₀ max(1, R₀²) (ε + ρ²)^{m/2}` (`m ≤ 1`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section5

/-- `|b − v| ≤ L₀ρ` on `ball 0 ρ` from continuity and `v = b − ℓ` a.e. on `ball 0 R`, `|ℓ t| ≤ L₀‖t‖`. -/
theorem section8_astepg_shift_ball {d : ℕ} {R ρ L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R)
    (b v ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hb : ContinuousOn b (ball 0 R))
    (hv : ContinuousOn v (ball 0 R)) (hℓ : ∀ t, |ℓ t| ≤ L₀ * ‖t‖)
    (hae : v =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)] fun t => b t - ℓ t) :
    ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ, |b t - v t| ≤ L₀ * ρ := by
  refine section5_abs_le_of_ae_of_continuousOn (ball 0 ρ) isOpen_ball (fun t => b t - v t)
    ((hb.sub hv).mono (ball_subset_ball hρR)) (L₀ * ρ) (mul_nonneg hL₀ hρ) ?_
  have h1 : ∀ᵐ t ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) ρ)), v t = b t - ℓ t :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρR) hae
  filter_upwards [h1, ae_restrict_mem measurableSet_ball] with t ht hmem
  show |b t - v t| ≤ L₀ * ρ
  rw [ht, sub_sub_cancel]
  exact (hℓ t).trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hmem).le hL₀)

/-- `|v| ≤ K + L₀R` on `ball 0 R` when `|b| ≤ K` there. -/
theorem section8_astepg_v_le {d : ℕ} {R K L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hR : 0 ≤ R)
    (b v ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hb : ContinuousOn b (ball 0 R))
    (hv : ContinuousOn v (ball 0 R)) (hℓ : ∀ t, |ℓ t| ≤ L₀ * ‖t‖)
    (hae : v =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)] fun t => b t - ℓ t)
    (hbK : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, |b t| ≤ K) :
    ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, |v t| ≤ K + L₀ * R := by
  intro t ht
  have h1 := section8_astepg_shift_ball hL₀ hR le_rfl b v ℓ hb hv hℓ hae t ht
  have h2 := hbK t ht
  have h3 : |v t| ≤ |b t| + |b t - v t| := by
    calc |v t| = |b t - (b t - v t)| := by rw [sub_sub_cancel]
      _ ≤ |b t| + |b t - v t| := abs_sub _ _
  linarith

/-- The pointed sphere norm of `b − b(0)` at radius `ρ` (`2ρ ≤ R`) versus that of `v − v(0)`. -/
theorem section8_astepg_sphere_shift {d : ℕ} (hd : 1 ≤ d) {R ρ L₀ : ℝ} (hρ : 0 < ρ)
    (h2ρ : 2 * ρ ≤ R) (hL₀ : 0 ≤ L₀) (b v ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hb : ContinuousOn b (ball 0 R)) (hv : ContinuousOn v (ball 0 R))
    (hℓ : ∀ t, |ℓ t| ≤ L₀ * ‖t‖)
    (hae : v =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) R)] fun t => b t - ℓ t) :
    eLpNorm (fun t => b t - b 0) 2 (section5SphereProbability d hd ρ hρ) ≤
      eLpNorm (fun t => v t - v 0) 2 (section5SphereProbability d hd ρ hρ) +
        2 * ENNReal.ofReal (L₀ * (2 * ρ)) := by
  have hball := section8_astepg_shift_ball hL₀ (by positivity : (0 : ℝ) ≤ 2 * ρ) h2ρ b v ℓ hb hv
    hℓ hae
  have := section5_sphere_isProbability d hd ρ hρ
  have hρ2 : ρ < 2 * ρ := by linarith
  have hbm := (section5_sphere_memLp_of_continuousOn d hd hρ hρ2 b
    (hb.mono (ball_subset_ball h2ρ))).aestronglyMeasurable
  have hvm := (section5_sphere_memLp_of_continuousOn d hd hρ hρ2 v
    (hv.mono (ball_subset_ball h2ρ))).aestronglyMeasurable
  refine section5_pointed_eLpNorm_le_of_bound _ b v 0 hbm hvm (L₀ * (2 * ρ)) ?_
    (hball 0 (mem_ball_self (by positivity)))
  filter_upwards [section5_sphere_ae_mem_ball d hd hρ hρ2] with t ht
  exact hball t ht

/-- The extra cost of the shift: `A₁ q^{m/2} + 2·L₀·2ρ ≤ (A₁ + 4L₀ max(1, R²)) q^{m/2}`, `q = ε + ρ² ≤ R²`. -/
theorem section8_astepg_decay_arith {A₁ L₀ R ε ρ m : ℝ} (hA₁ : 0 ≤ A₁) (hL₀ : 0 ≤ L₀)
    (hε : 0 < ε) (hρ : 0 < ρ) (hq : ε + ρ ^ 2 ≤ R ^ 2) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ENNReal.ofReal (A₁ * (ε + ρ ^ 2) ^ (m / 2)) + 2 * ENNReal.ofReal (L₀ * (2 * ρ)) ≤
      ENNReal.ofReal ((A₁ + 4 * L₀ * max 1 (R ^ 2)) * (ε + ρ ^ 2) ^ (m / 2)) := by
  have hq0 : 0 < ε + ρ ^ 2 := by positivity
  have h1 : ρ ≤ (ε + ρ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ.le).symm
      _ ≤ Real.sqrt (ε + ρ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have h2 : (ε + ρ ^ 2) ^ (1 / 2 : ℝ) ≤ max 1 (R ^ 2) * (ε + ρ ^ 2) ^ (m / 2) :=
    section5_ts_rpow_shift hq0 hq (by linarith) (by linarith)
  have hp : 0 ≤ (ε + ρ ^ 2) ^ (m / 2) := (Real.rpow_pos_of_pos hq0 _).le
  have h4 : 4 * L₀ * ρ ≤ 4 * L₀ * (max 1 (R ^ 2) * (ε + ρ ^ 2) ^ (m / 2)) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have e3 : (2 : ℝ≥0∞) * ENNReal.ofReal (L₀ * (2 * ρ)) = ENNReal.ofReal (2 * (L₀ * (2 * ρ))) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [e3, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (A₁ + 4 * L₀ * max 1 (R ^ 2)) * (ε + ρ ^ 2) ^ (m / 2) =
      A₁ * (ε + ρ ^ 2) ^ (m / 2) + 4 * L₀ * (max 1 (R ^ 2) * (ε + ρ ^ 2) ^ (m / 2)) := by ring
  rw [e]
  linarith

end PaperFormalization.Internal

end
