module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsilon
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Radial integrability thresholds for normalized forcing -/

set_option autoImplicit false

public section
open MeasureTheory
open scoped ENNReal
open PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

/-- A radial power is integrable on the unit ball exactly above the origin threshold
(the sufficiency direction needed for the inhomogeneous data). -/
theorem section5_linfty_radial_integrable
    (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ : 0 < (d : ℝ) + τ) :
    IntegrableOn (fun x : E d => ‖x‖ ^ τ) (Metric.ball 0 1) volume := by
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  apply (integrableOn_fun_norm_addHaar (volume : Measure (E d)) (f := fun r : ℝ => r ^ τ) (r := 1)).2
  have hrad : IntegrableOn (fun r : ℝ => r ^ (((d - 1 : ℕ) : ℝ) + τ)) (Set.Ioo 0 1) volume := by
    apply (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    rw [hcast]
    linarith only [hτ]
  apply hrad.congr_fun _ measurableSet_Ioo
  intro r hr
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  change r ^ (((d - 1 : ℕ) : ℝ) + τ) = r ^ (d - 1) * r ^ τ
  rw [Real.rpow_add hr.1, Real.rpow_natCast]

/-- Pointwise radial control gives L¹ data, including the d=1 singular-forcing case. -/
theorem section5_linfty_radial_data_integrable
    (d : ℕ) (hd : 1 ≤ d) (τ M : ℝ) (hτ : 0 < (d : ℝ) + τ)
    (V : Type) [NormedAddCommGroup V]
    (F : E d → V) (hF : AEStronglyMeasurable F (volume.restrict (Metric.ball 0 1)))
    (hbound : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), ‖F x‖ ≤ M * ‖x‖ ^ τ) :
    Integrable F (volume.restrict (Metric.ball 0 1)) :=
  ((section5_linfty_radial_integrable d hd τ hτ).const_mul M).mono' hF hbound

/-- Pointwise radial control above the square-integrability threshold gives L² data. -/
theorem section5_linfty_radial_data_memLp_two
    (d : ℕ) (hd : 1 ≤ d) (τ M : ℝ) (hτ : 0 < (d : ℝ) + 2 * τ)
    (V : Type) [NormedAddCommGroup V]
    (F : E d → V) (hF : AEStronglyMeasurable F (volume.restrict (Metric.ball 0 1)))
    (hbound : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), ‖F x‖ ≤ M * ‖x‖ ^ τ) :
    MemLp F 2 (volume.restrict (Metric.ball 0 1)) := by
  apply (memLp_two_iff_integrable_sq_norm hF).2
  apply ((section5_linfty_radial_integrable d hd (2 * τ) hτ).const_mul (M ^ 2)).mono'
    (hF.norm.pow 2)
  filter_upwards [hbound] with x hx
  change ‖‖F x‖ ^ 2‖ ≤ M ^ 2 * ‖x‖ ^ (2 * τ)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖F x‖ ^ 2 ≤ (M * ‖x‖ ^ τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ = M ^ 2 * ‖x‖ ^ (2 * τ) := by
      have hpow : (‖x‖ ^ τ) ^ 2 = ‖x‖ ^ (2 * τ) := by
        simpa only [Nat.cast_ofNat, mul_comm τ 2] using
          (Real.rpow_mul_natCast (norm_nonneg x) τ 2).symm
      rw [mul_pow, hpow]

/-- Large-ε normalized data are L² above the radial square-integrability threshold. -/
theorem section5_linfty_large_epsilon_data_memLp_two
    (d : ℕ) (hd : 1 ≤ d) (ε τ s : ℝ) (hε : 0 < ε) (hε1 : 1 ≤ ε) (hs : 0 ≤ s)
    (hτ : 0 < (d : ℝ) + 2 * τ)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E d → V) (hF : LocallyIntegrableOn F (Metric.ball 0 1) volume)
    (hfinite : section5WeightedNorm ε hε τ s (Metric.ball 0 1) F < ⊤) :
    MemLp (fun x => ε⁻¹ • F x) 2 (volume.restrict (Metric.ball 0 1)) := by
  exact section5_linfty_radial_data_memLp_two d hd τ _ hτ V _
    (hF.aestronglyMeasurable.const_smul ε⁻¹)
    (section5_linfty_large_epsilon_forcing_ball d hd ε τ s hε hε1 hs V F hF hfinite)

/-- Radial data are in L^p whenever d+pτ>0, for every finite positive real p. -/
theorem section5_linfty_radial_data_memLp
    (d : ℕ) (hd : 1 ≤ d) (τ M p : ℝ) (hM : 0 ≤ M) (hp : 0 < p)
    (hτ : 0 < (d : ℝ) + τ * p)
    (V : Type) [NormedAddCommGroup V]
    (F : E d → V) (hF : AEStronglyMeasurable F (volume.restrict (Metric.ball 0 1)))
    (hbound : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), ‖F x‖ ≤ M * ‖x‖ ^ τ) :
    MemLp F (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 1)) := by
  apply (integrable_norm_rpow_iff hF (ne_of_gt (ENNReal.ofReal_pos.mpr hp))
    ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal hp.le]
  apply ((section5_linfty_radial_integrable d hd (τ * p) hτ).const_mul (M ^ p)).mono'
    ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hF.norm)
  filter_upwards [hbound] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    ‖F x‖ ^ p ≤ (M * ‖x‖ ^ τ) ^ p := Real.rpow_le_rpow (norm_nonneg _) hx hp.le
    _ = M ^ p * ‖x‖ ^ (τ * p) := by
      rw [Real.mul_rpow hM (Real.rpow_nonneg (norm_nonneg x) τ),
        ← Real.rpow_mul (norm_nonneg x)]

/-- Finite-Lp membership for the normalized large-ε forcing. -/
theorem section5_linfty_large_epsilon_data_memLp
    (d : ℕ) (hd : 1 ≤ d) (ε τ s p : ℝ) (hε : 0 < ε) (hε1 : 1 ≤ ε)
    (hs : 0 ≤ s) (hp : 0 < p) (hτ : 0 < (d : ℝ) + τ * p)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E d → V) (hF : LocallyIntegrableOn F (Metric.ball 0 1) volume)
    (hfinite : section5WeightedNorm ε hε τ s (Metric.ball 0 1) F < ⊤) :
    MemLp (fun x => ε⁻¹ • F x) (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 1)) := by
  exact section5_linfty_radial_data_memLp d hd τ _ p
    (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hp hτ V _
    (hF.aestronglyMeasurable.const_smul ε⁻¹)
    (section5_linfty_large_epsilon_forcing_ball d hd ε τ s hε hε1 hs V F hF hfinite)

end PaperFormalization.Internal

end
