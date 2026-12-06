module

public import PaperFormalization.Internal.Section5RadialTraceMollify
public import PaperFormalization.Internal.Section5SphereBall
public import PaperFormalization.Internal.Section5SphereMass
public import PaperFormalization.Frozen.Section5SphereProbability
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! # Spherical Cauchy estimate for the slices of a continuous H1 function. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Metric PaperFormalization.Sobolev PaperFormalization.Section5
open scoped ENNReal NNReal ContDiff Topology

namespace PaperFormalization.Internal

theorem section5_radial_cauchy (d : ℕ) (hd : 1 ≤ d) {R r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hsR : s < R) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgm : Measurable g)
    (hv : ContinuousOn v (ball 0 R))
    (hvg : has_weak_gradient_on ⟨ball (0 : EuclideanSpace ℝ (Fin d)) R, isOpen_ball⟩ v g) :
    ENNReal.ofReal (r ^ (d - 1)) *
      ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖v (s • (θ : EuclideanSpace ℝ (Fin d))) - v (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ≤
      ENNReal.ofReal (s - r) * ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖g x‖ₑ ^ 2 := by
  obtain ⟨F, hFs, hFlim, hFb⟩ := section5_radial_mollify hsR v g hgm hv hvg
  set ν := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere with hν
  set M := ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖g x‖ₑ ^ 2 with hM
  let f : ℕ → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞ := fun n θ =>
    ENNReal.ofReal (r ^ (d - 1)) *
      ‖F n (s • (θ : EuclideanSpace ℝ (Fin d))) - F n (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ 2
  have hmeas : ∀ n, Measurable (f n) := fun n => by
    have hc : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        F n (s • (θ : EuclideanSpace ℝ (Fin d))) - F n (r • (θ : EuclideanSpace ℝ (Fin d))) :=
      ((hFs n).continuous.comp ((continuous_const_smul s).comp continuous_subtype_val)).sub
        ((hFs n).continuous.comp ((continuous_const_smul r).comp continuous_subtype_val))
    exact (hc.enorm.measurable.pow_const 2).const_mul _
  have hmem : ∀ (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (c : ℝ), 0 ≤ c → c ≤ s →
      c • (θ : EuclideanSpace ℝ (Fin d)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) s := by
    intro θ c hc0 hcs
    simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0,
      mem_sphere_zero_iff_norm.mp θ.property, mul_one]
    exact hcs
  have hlim : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Tendsto (fun n => f n θ) atTop (𝓝 (ENNReal.ofReal (r ^ (d - 1)) *
        ‖v (s • (θ : EuclideanSpace ℝ (Fin d))) - v (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ 2)) := by
    intro θ
    have h1 := hFlim _ (hmem θ s (hr.le.trans hrs) le_rfl)
    have h2 := hFlim _ (hmem θ r hr.le hrs)
    exact ENNReal.Tendsto.const_mul
      (((ENNReal.continuous_pow 2).tendsto _).comp ((h1.sub h2).enorm))
      (Or.inr ENNReal.ofReal_ne_top)
  have hbound : ∀ n, ∫⁻ θ, f n θ ∂ν ≤ ENNReal.ofReal (s - r) * M := fun n => by
    calc ∫⁻ θ, f n θ ∂ν = ENNReal.ofReal (r ^ (d - 1)) *
          ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ‖F n (s • (θ : EuclideanSpace ℝ (Fin d))) -
              F n (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ 2 ∂ν :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (s - r) *
          ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) s, ‖gradient (F n) x‖ₑ ^ 2 :=
          section5_radial_smooth_sq_le d hd hr hrs (F n) ((hFs n).of_le (by simp))
      _ ≤ ENNReal.ofReal (s - r) * M := by gcongr; exact hFb n
  calc ENNReal.ofReal (r ^ (d - 1)) *
        ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖v (s • (θ : EuclideanSpace ℝ (Fin d))) - v (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ 2 ∂ν
      = ∫⁻ θ, ENNReal.ofReal (r ^ (d - 1)) *
          ‖v (s • (θ : EuclideanSpace ℝ (Fin d))) - v (r • (θ : EuclideanSpace ℝ (Fin d)))‖ₑ ^ 2
          ∂ν := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ θ, liminf (fun n => f n θ) atTop ∂ν :=
        lintegral_congr fun θ => (hlim θ).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ θ, f n θ ∂ν) atTop := lintegral_liminf_le hmeas
    _ ≤ _ := liminf_le_of_frequently_le' (Filter.Eventually.of_forall hbound).frequently

theorem section5_radial_sphere_ae_norm (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) :
    ∀ᵐ x ∂(section5SphereProbability d hd R hR), ‖x‖ = R := by
  change ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure (d - 1)) (sphere (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ •
      (Measure.euclideanHausdorffMeasure (d - 1)).restrict (sphere 0 R), ‖x‖ = R
  apply Measure.ae_smul_measure
  exact (ae_restrict_mem isClosed_sphere.measurableSet).mono fun x hx =>
    mem_sphere_zero_iff_norm.mp hx

theorem section5_radial_memLp_slice (d : ℕ) (hd : 1 ≤ d) {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (hv : ContinuousOn v (ball 0 R)) :
    MemLp (fun x => v (r • x)) 2 (section5SphereProbability d hd 1 zero_lt_one) := by
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) => v (r • x))
      (closedBall 0 1) := by
    refine hv.comp (continuous_const_smul r).continuousOn (fun x hx => ?_)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc r * ‖x‖ ≤ r * 1 := by gcongr; exact mem_closedBall_zero_iff.mp hx
      _ < R := by linarith
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
    hcont
  have hms : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => v (r • x))
      (section5SphereProbability d hd 1 zero_lt_one) := by
    change AEStronglyMeasurable _ (((Measure.euclideanHausdorffMeasure (d - 1))
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
      (Measure.euclideanHausdorffMeasure (d - 1)).restrict (sphere 0 1))
    exact ((hcont.mono sphere_subset_closedBall).aestronglyMeasurable
      isClosed_sphere.measurableSet).smul_measure _
  have : IsProbabilityMeasure (section5SphereProbability d hd 1 zero_lt_one) :=
    ⟨(section5_sphere_mass d hd 1 zero_lt_one).2.2⟩
  exact MemLp.of_bound hms C ((section5_radial_sphere_ae_norm d hd 1 zero_lt_one).mono fun x hx =>
    hC x (mem_closedBall_zero_iff.mpr hx.le))

theorem section5_radial_slice_dist (d : ℕ) (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgm : Measurable g)
    (hv : ContinuousOn v (ball 0 R))
    (hvg : has_weak_gradient_on ⟨ball (0 : EuclideanSpace ℝ (Fin d)) R, isOpen_ball⟩ v g)
    (hM : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖g x‖ₑ ^ 2 ≠ ⊤) :
    ∃ c0 : ℝ, 0 ≤ c0 ∧ ∀ r s : ℝ, R / 2 ≤ r → r ≤ s → s < R →
      (eLpNorm (fun x => v (s • x) - v (r • x)) 2
        (section5SphereProbability d hd 1 zero_lt_one)).toReal ^ 2 ≤ c0 * (s - r) := by
  set ν := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere with hν
  set M := ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖g x‖ₑ ^ 2 with hMdef
  have : IsProbabilityMeasure (section5SphereProbability d hd 1 zero_lt_one) :=
    ⟨(section5_sphere_mass d hd 1 zero_lt_one).2.2⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hν0 : ν univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume)
  have hνt : ν univ ≠ ⊤ := measure_ne_top ν univ
  have hR2 : 0 < R / 2 := half_pos hR
  set a : ℝ≥0∞ := ENNReal.ofReal ((R / 2) ^ (d - 1)) with ha
  have ha0 : a ≠ 0 := by simp [ha]; positivity
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  set C0 : ℝ≥0∞ := (ν univ)⁻¹ * (a⁻¹ * M) with hC0
  have hC0t : C0 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hν0)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha0) hM)
  refine ⟨C0.toReal, ENNReal.toReal_nonneg, fun r s hr hrs hsR => ?_⟩
  have hr0 : 0 < r := hR2.trans_le hr
  have hrR : r < R := lt_of_le_of_lt hrs hsR
  have hsl1 := section5_radial_memLp_slice d hd (hr0.trans_le hrs) hsR v hv
  have hsl2 := section5_radial_memLp_slice d hd hr0 hrR v hv
  have hP : MemLp (fun x => v (s • x) - v (r • x)) 2
      (section5SphereProbability d hd 1 zero_lt_one) := hsl1.sub hsl2
  have hcone := section5_sphere_cone_lintegral_sq d hd 1 one_pos
    (fun x => v (s • x) - v (r • x)) hP.aestronglyMeasurable
  simp only [one_smul, ENNReal.rpow_two] at hcone
  have hcau := section5_radial_cauchy d hd hr0 hrs hsR v g hgm hv hvg
  have har : a ≤ ENNReal.ofReal (r ^ (d - 1)) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR2.le hr _)
  set E := eLpNorm (fun x => v (s • x) - v (r • x)) 2
    (section5SphereProbability d hd 1 zero_lt_one) with hE
  have hE2 : E ^ 2 ≤ ENNReal.ofReal (s - r) * C0 := by
    have h1 : a * (ν univ * E ^ 2) ≤ ENNReal.ofReal (s - r) * M :=
      (mul_le_mul' har le_rfl).trans (by rw [hcone] at hcau; exact hcau)
    calc E ^ 2 = (ν univ)⁻¹ * (a⁻¹ * (a * (ν univ * E ^ 2))) := by
          rw [← mul_assoc a⁻¹, ENNReal.inv_mul_cancel ha0 hat, one_mul,
            ← mul_assoc, ENNReal.inv_mul_cancel hν0 hνt, one_mul]
      _ ≤ (ν univ)⁻¹ * (a⁻¹ * (ENNReal.ofReal (s - r) * M)) := by gcongr
      _ = ENNReal.ofReal (s - r) * C0 := by rw [hC0]; ring
  have hEt : E ≠ ⊤ := hP.eLpNorm_lt_top.ne
  calc E.toReal ^ 2 = (E ^ 2).toReal := (ENNReal.toReal_pow _ _).symm
    _ ≤ (ENNReal.ofReal (s - r) * C0).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC0t) hE2
    _ = C0.toReal * (s - r) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]; ring

end PaperFormalization.Internal
