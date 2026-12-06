module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOnePrimitiveScalar
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # One-dimensional I01: OnePrimitive -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => EuclideanSpace ℝ (Fin 1)

theorem section5_linfty_i01_one_exists_primitive
    (ε σ s : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hσ : 0 < σ) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (G : E → ℝ) (hG : LocallyIntegrableOn G (Metric.ball 0 1) volume)
    (hGN : section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤) :
    ∃ H : E → E, Continuous H ∧
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) H ≤
        ENNReal.ofReal (1 / σ) * section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G ∧
      ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball (0 : E) 1 →
        (∫ x, fderiv ℝ ψ x (H x) ∂volume.restrict (Metric.ball 0 1)) =
          -(∫ x, G x * ψ x ∂volume.restrict (Metric.ball 0 1)) := by
  let B : Set E := Metric.ball 0 1
  let m := volume.restrict B
  let M := (section5WeightedNorm ε hε (σ - 1) s B G).toReal
  have hG1 : Integrable G m :=
    section5_linfty_radial_data_integrable 1 (by omega) (σ - 1) (2 * M)
      (by norm_num; linarith only [hσ]) ℝ G hG.aestronglyMeasurable
      (section5_linfty_i01_forcing_ball 1 (by omega) ε (σ - 1) s hε hε1 hs hs1 ℝ G hG hGN)
  let Gext : E → ℝ := B.indicator G
  have hGext : Integrable Gext volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hG1
  let j := section5_a01_line
  let g : ℝ → ℝ := fun t => Gext (j t)
  have hg : Integrable g volume := j.measurePreserving.integrable_comp_of_integrable hGext
  let P : E → ℝ := fun x => ∫ t in (0 : ℝ)..j.symm x, g t
  let H : E → E := fun x => j (P x)
  have hPc : Continuous P :=
    (intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable) 0).comp
      j.symm.continuous
  have hHc : Continuous H := j.continuous.comp hPc
  have hmb := section5_linfty_restrict_puncture 1 (by omega) B
  have hGp : AEStronglyMeasurable G (volume.restrict (B \ {0})) := by
    rw [hmb]
    exact hG.aestronglyMeasurable
  have hb := (section5_weighted_ae_bound 1 ε hε (σ - 1) s M B ℝ G
    ENNReal.toReal_nonneg hGp).mp (by
      dsimp only [M]
      rw [ENNReal.ofReal_toReal hGN.ne])
  rw [hmb] at hb
  have hbext : ∀ᵐ x ∂volume, ‖Gext x‖ ≤
      M * (‖x‖ ^ (σ - 1) * (ε + ‖x‖ ^ 2) ^ (1 - s)) := by
    have hh := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hb
    filter_upwards [hh] with x hx
    by_cases hxB : x ∈ B
    · simpa only [Gext, Set.indicator_of_mem hxB] using hx hxB
    · rw [show Gext x = 0 from Set.indicator_of_notMem hxB G, norm_zero]
      positivity
  have hbg : ∀ᵐ t ∂volume, ‖g t‖ ≤
      M * |t| ^ (σ - 1) * (ε + t ^ 2) ^ (1 - s) := by
    have hh := j.measurePreserving.quasiMeasurePreserving.ae hbext
    simpa only [j.norm_map, Real.norm_eq_abs, sq_abs, mul_assoc] using hh
  have hHbound (x : E) : ‖H x‖ ≤
      (M / σ) * (‖x‖ ^ σ * (ε + ‖x‖ ^ 2) ^ (1 - s)) := by
    have hh := section5_linfty_i01_one_primitive_bound ε σ s M hε hσ
      (by linarith only [hs1]) ENNReal.toReal_nonneg g hbg (j.symm x)
    have hcabs : |j.symm x| = ‖x‖ := by
      simpa only [Real.norm_eq_abs] using j.symm.norm_map x
    have hcsq : j.symm x ^ 2 = ‖x‖ ^ 2 := by rw [← hcabs, sq_abs]
    simpa only [H, j.norm_map, P, hcabs, hcsq, mul_assoc] using hh
  have hHnorm : section5WeightedNorm ε hε σ s B H ≤
      ENNReal.ofReal (1 / σ) * section5WeightedNorm ε hε (σ - 1) s B G := by
    have hh := (section5_weighted_ae_bound 1 ε hε σ s (M / σ) B E H
      (div_nonneg ENNReal.toReal_nonneg hσ.le) hHc.aestronglyMeasurable).mpr
        (.of_forall hHbound)
    have he : ENNReal.ofReal (M / σ) = ENNReal.ofReal (1 / σ) *
        section5WeightedNorm ε hε (σ - 1) s B G := by
      rw [show M / σ = (1 / σ) * M by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hGN.ne]
    exact hh.trans_eq he
  refine ⟨H, hHc, hHnorm, ?_⟩
  intro ψ hψ hc hsub
  let φ : ℝ → ℝ := ψ ∘ j
  have hφ : ContDiff ℝ 1 φ := (hψ.of_le (by simp)).comp
    j.toLinearIsometry.toContinuousLinearMap.contDiff
  have hcφ : HasCompactSupport φ := hc.comp_homeomorph j.toHomeomorph
  have hid := section5_a01_primitive_ibp hg hφ hcφ
  have hder (t : ℝ) : deriv φ t = fderiv ℝ ψ (j t) (j 1) :=
    ((hψ.differentiable (by simp) (j t)).hasFDerivAt.comp_hasDerivAt t
      j.toLinearIsometry.toContinuousLinearMap.hasDerivAt).deriv
  have hleft : (∫ x, fderiv ℝ ψ x (H x) ∂m) =
      ∫ t, deriv φ t * (∫ r in (0 : ℝ)..t, g r) := by
    have hsupp : Function.support (fun x => fderiv ℝ ψ x (H x)) ⊆ B := by
      intro x hx
      apply hsub
      by_contra hn
      have hz : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hh => hn ((tsupport_fderiv_subset ℝ) hh))
      exact hx (by simp only [hz, ContinuousLinearMap.zero_apply])
    rw [show (∫ x, fderiv ℝ ψ x (H x) ∂m) = ∫ x, fderiv ℝ ψ x (H x) from
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => Function.notMem_support.mp (fun hh => hx (hsupp hh)))]
    rw [← j.measurePreserving.integral_comp j.toHomeomorph.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with t
    rw [hder]
    change fderiv ℝ ψ (j t) (j (∫ r in (0 : ℝ)..j.symm (j t), g r)) = _
    rw [j.symm_apply_apply]
    have hv (a : ℝ) : j a = a • j 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hv (∫ r in (0 : ℝ)..t, g r), map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hright : (∫ x, G x * ψ x ∂m) = ∫ t, φ t * g t := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    rw [← j.measurePreserving.integral_comp j.toHomeomorph.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with t
    dsimp only [φ, Function.comp_apply, g, Gext]
    by_cases ht : j t ∈ B
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, mul_comm]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]
  rw [hleft, hright]
  linarith only [hid]

end PaperFormalization.Internal

end
