module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import PaperFormalization.Internal.Section5SphereBallPolar
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! # Radial ray estimates, polar slabs and the smooth spherical Cauchy estimate for Section 5 (A02). -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

namespace PaperFormalization.Internal

theorem section5_radial_lintegral_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞)
    (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 := pow_le_pow_left' h 2
  have e : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [mul_pow, e, e] at h2
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two] at h2
  rwa [mul_comm] at h2

theorem section5_radial_ray_sq_le {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hF : ∀ x, HasGradientAt F (G x) x) (hG : Continuous G)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ = 1) {r s : ℝ} (hrs : r ≤ s) :
    ‖F (s • θ) - F (r • θ)‖ₑ ^ 2 ≤
      ENNReal.ofReal (s - r) * ∫⁻ ρ in Ioc r s, ‖G (ρ • θ)‖ₑ ^ 2 := by
  let φ : ℝ → ℝ := fun ρ => F (ρ • θ)
  let φ' : ℝ → ℝ := fun ρ => inner ℝ (G (ρ • θ)) θ
  have hd : ∀ ρ, HasDerivAt φ (φ' ρ) ρ := by
    intro ρ
    have h1 : HasDerivAt (fun t : ℝ => t • θ) θ ρ := by
      simpa using (hasDerivAt_id ρ).smul_const θ
    have h2 : HasDerivAt (fun t : ℝ => F (t • θ))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (G (ρ • θ))) θ) ρ :=
      (hF (ρ • θ)).hasFDerivAt.comp_hasDerivAt ρ h1
    simpa [φ, φ', InnerProductSpace.toDual_apply_apply] using h2
  have hcont : Continuous φ' := by
    unfold φ'
    exact (hG.comp (continuous_id.smul continuous_const)).inner continuous_const
  have hint : IntervalIntegrable φ' volume r s := hcont.intervalIntegrable r s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hint
  rw [intervalIntegral.integral_of_le hrs] at hftc
  have h1 : ‖F (s • θ) - F (r • θ)‖ₑ ≤ ∫⁻ ρ in Ioc r s, ‖G (ρ • θ)‖ₑ := by
    have : F (s • θ) - F (r • θ) = ∫ ρ in Ioc r s, φ' ρ := hftc.symm
    rw [this]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ρ => ?_)
    rw [enorm_le_iff_norm_le] 
    simpa [φ', hθ, Real.norm_eq_abs] using abs_real_inner_le_norm (G (ρ • θ)) θ
  have hmeas : Measurable fun ρ : ℝ => ‖G (ρ • θ)‖ₑ :=
    (hG.comp (continuous_id.smul continuous_const)).enorm.measurable
  calc ‖F (s • θ) - F (r • θ)‖ₑ ^ 2 ≤ (∫⁻ ρ in Ioc r s, ‖G (ρ • θ)‖ₑ) ^ 2 := by gcongr
    _ ≤ (volume.restrict (Ioc r s)) univ * ∫⁻ ρ in Ioc r s, ‖G (ρ • θ)‖ₑ ^ 2 :=
      section5_radial_lintegral_sq_le _ _ hmeas.aemeasurable
    _ = _ := by simp

theorem section5_radial_polar_slab (d : ℕ) (hd : 1 ≤ d) {r s : ℝ} (hr : 0 < r)
    (K : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hK : Measurable K) :
    ENNReal.ofReal (r ^ (d - 1)) *
      ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫⁻ ρ in Ioc r s, K (ρ • (θ : EuclideanSpace ℝ (Fin d))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ≤
      ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) s, K x := by
  set ν := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere with hν
  set f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := (closedBall 0 s).indicator K with hf
  have hfm : Measurable f := hK.indicator measurableSet_closedBall
  rw [← lintegral_indicator measurableSet_closedBall, PaperFormalization.Internal.section5_lintegral_polar d hd f hfm]
  let Φ : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞ :=
    fun p => f (p.1 • (p.2 : EuclideanSpace ℝ (Fin d)))
  have hΦ : Measurable Φ :=
    hfm.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable
  let A : ℝ → ℝ≥0∞ := fun ρ => ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    f (ρ • (θ : EuclideanSpace ℝ (Fin d))) ∂ν
  have hA : Measurable A := hΦ.lintegral_prod_right'
  have h1 : (∫⁻ ρ : Ioi (0 : ℝ), A ρ ∂Measure.volumeIoiPow (d - 1)) =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) * A ρ := by
    unfold Measure.volumeIoiPow
    have h := lintegral_withDensity_eq_lintegral_mul
      (Measure.comap Subtype.val (volume : Measure ℝ))
      (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1)))
      (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _))
      (hA.comp measurable_subtype_coe)
    refine h.trans ?_
    exact lintegral_subtype_comap measurableSet_Ioi
      (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (d - 1)) * A ρ)
  rw [h1]
  have hmem : ∀ ρ ∈ Ioc r s, ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      f (ρ • (θ : EuclideanSpace ℝ (Fin d))) = K (ρ • (θ : EuclideanSpace ℝ (Fin d))) := by
    intro ρ hρ θ
    apply indicator_of_mem
    have hρ0 : 0 ≤ ρ := (hr.trans hρ.1).le
    simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ0,
      mem_sphere_zero_iff_norm.mp θ.property, mul_one]
    exact hρ.2
  have hmono : ∫⁻ ρ in Ioc r s, ENNReal.ofReal (r ^ (d - 1)) * A ρ ≤
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) * A ρ := by
    calc _ ≤ ∫⁻ ρ in Ioc r s, ENNReal.ofReal (ρ ^ (d - 1)) * A ρ := by
          refine setLIntegral_mono' measurableSet_Ioc (fun ρ hρ => ?_)
          gcongr
          exact hρ.1.le
      _ ≤ _ := lintegral_mono_set (fun ρ hρ => lt_trans hr hρ.1)
  have hK2 : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ =>
      K (p.2 • (p.1 : EuclideanSpace ℝ (Fin d)))) :=
    hK.comp ((continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable)
  calc ENNReal.ofReal (r ^ (d - 1)) *
        ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫⁻ ρ in Ioc r s, K (ρ • (θ : EuclideanSpace ℝ (Fin d)))) ∂ν
      = ENNReal.ofReal (r ^ (d - 1)) *
        ∫⁻ ρ in Ioc r s, ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          K (ρ • (θ : EuclideanSpace ℝ (Fin d))) ∂ν := by
        congr 1
        exact lintegral_lintegral_swap hK2.aemeasurable
    _ = ∫⁻ ρ in Ioc r s, ENNReal.ofReal (r ^ (d - 1)) * A ρ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioc (fun ρ hρ => ?_)
        congr 1
        exact lintegral_congr (fun θ => (hmem ρ hρ θ).symm)
    _ ≤ _ := hmono

theorem section5_radial_smooth_sq_le (d : ℕ) (hd : 1 ≤ d) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (hF : ContDiff ℝ 1 F) :
    ENNReal.ofReal (r ^ (d - 1)) *
      ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖F (s • (θ : EuclideanSpace ℝ (Fin d))) - F (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ≤
      ENNReal.ofReal (s - r) *
        ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) s, ‖gradient F x‖ₑ ^ 2 := by
  have hG : Continuous (gradient F) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hF.continuous_fderiv one_ne_zero)
  have hGd : ∀ x, HasGradientAt F (gradient F x) x := fun x =>
    (hF.differentiable one_ne_zero x).hasGradientAt
  calc ENNReal.ofReal (r ^ (d - 1)) *
        ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖F (s • (θ : EuclideanSpace ℝ (Fin d))) - F (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
      ≤ ENNReal.ofReal (r ^ (d - 1)) *
        ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ENNReal.ofReal (s - r) *
            (∫⁻ ρ in Ioc r s, ‖gradient F (ρ • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ 2)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
        gcongr with θ
        exact section5_radial_ray_sq_le F (gradient F) hGd hG (mem_sphere_zero_iff_norm.mp θ.property) hrs
    _ = ENNReal.ofReal (s - r) * (ENNReal.ofReal (r ^ (d - 1)) *
        ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫⁻ ρ in Ioc r s, ‖gradient F (ρ • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ 2)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ _ := by
        gcongr
        exact section5_radial_polar_slab d hd hr (fun x => ‖gradient F x‖ₑ ^ 2) (hG.enorm.measurable.pow_const 2)

end PaperFormalization.Internal
