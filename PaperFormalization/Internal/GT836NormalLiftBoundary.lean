module

public import PaperFormalization.Internal.GT836NormalLiftAveraging
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Exact boundary differential of the variable-scale jet -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

/-- The variable-scale normal extension, including its value at the plane. -/
@[expose] noncomputable def gt836_normalJet {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (h : EuclideanSpace ℝ (Fin d) → F)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : F :=
  p.2 • gt836_mollify ρ h |p.2| p.1

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
/-- The extension vanishes exactly on the flat interface. -/
theorem gt836_normalJet_zero (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → F) (y : EuclideanSpace ℝ (Fin d)) :
    gt836_normalJet ρ h (y, 0) = 0 := by
  simp only [gt836_normalJet, zero_smul]

/-- The boundary jet remainder has order one plus beta. -/
theorem gt836_normalJet_remainder
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1) (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β) {h : EuclideanSpace ℝ (Fin d) → F}
    (hh : HolderWith K β h) (y v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖gt836_normalJet ρ h (y + v, t) - t • h y‖ ≤
      |t| * K * (‖v‖ + |t|) ^ (β : ℝ) := by
  have hb := gt836_mollify_joint_bound hρ hc hn hs hm hβ hh |t| 0 (y + v) y
  rw [gt836_mollify_zero_scale hm] at hb
  simp only [add_sub_cancel_left, sub_zero, abs_abs] at hb
  calc
    ‖gt836_normalJet ρ h (y + v, t) - t • h y‖ =
        |t| * ‖gt836_mollify ρ h |t| (y + v) - h y‖ := by
      rw [gt836_normalJet, ← smul_sub, norm_smul, Real.norm_eq_abs]
    _ ≤ |t| * (K * (‖v‖ + |t|) ^ (β : ℝ)) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg t)
    _ = |t| * K * (‖v‖ + |t|) ^ (β : ℝ) := (mul_assoc _ _ _).symm

/-- The normal derivative is exactly the datum; all tangential derivatives vanish.
Only beta>0 is needed for this boundary assertion. -/
theorem gt836_normalJet_hasFDerivAt
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1) (hm : (∫ z, ρ z) = 1)
    {β K : ℝ≥0} (hβ : 0 < β) {h : EuclideanSpace ℝ (Fin d) → F}
    (hh : HolderWith K β h) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gt836_normalJet ρ h)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).smulRight (h y))
      (y, 0) := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hbpos : (0 : ℝ) < β := hβ
  have ht : Filter.Tendsto
      (fun a : EuclideanSpace ℝ (Fin d) × ℝ =>
        (K : ℝ) * (2 * ‖a‖) ^ (β : ℝ)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin d) × ℝ =>
        (2 * ‖a‖) ^ (β : ℝ)) :=
      (Real.continuous_rpow_const β.coe_nonneg).comp (continuous_const.mul continuous_norm)
    have hh0 := hcont.tendsto (0 : EuclideanSpace ℝ (Fin d) × ℝ)
    have hlim : Filter.Tendsto
        (fun a : EuclideanSpace ℝ (Fin d) × ℝ => (2 * ‖a‖) ^ (β : ℝ))
        (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero, mul_zero, Real.zero_rpow hbpos.ne'] using hh0
    simpa only [mul_zero] using hlim.const_mul (K : ℝ)
  filter_upwards [(Filter.Tendsto.eventually_lt_const hε ht)] with a ha
  have hrem := gt836_normalJet_remainder hρ hc hn hs hm hβ hh y a.1 a.2
  have hsum : ‖a.1‖ + |a.2| ≤ 2 * ‖a‖ := by
    have ht' : |a.2| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le a
    linarith only [norm_fst_le a, ht']
  have hheight : |a.2| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le a
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ ‖a.1‖ + |a.2|) hsum β.coe_nonneg
  have hbound : |a.2| * K * (‖a.1‖ + |a.2|) ^ (β : ℝ) ≤
      ((K : ℝ) * (2 * ‖a‖) ^ (β : ℝ)) * ‖a‖ := by
    calc
      |a.2| * K * (‖a.1‖ + |a.2|) ^ (β : ℝ) ≤
          ‖a‖ * K * (2 * ‖a‖) ^ (β : ℝ) := by gcongr
      _ = ((K : ℝ) * (2 * ‖a‖) ^ (β : ℝ)) * ‖a‖ := by ring
  have hfinal := hrem.trans (hbound.trans (mul_le_mul_of_nonneg_right ha.le (norm_nonneg a)))
  have heq : (y, (0 : ℝ)) + a = (y + a.1, a.2) := by
    ext <;> simp
  change ‖gt836_normalJet ρ h ((y, 0) + a) - gt836_normalJet ρ h (y, 0) -
    a.2 • h y‖ ≤ ε * ‖a‖
  rw [gt836_normalJet_zero, sub_zero, heq]
  exact hfinal

end PaperFormalization.Internal

end
