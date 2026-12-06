module

public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.OpenPos
import PaperFormalization.Internal.Section5RadialTraceCauchy
import PaperFormalization.Internal.Section5SphereMass
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Centred and pointed `L²` sphere norms under bounded perturbations; continuity on spheres (helpers for the sphere decay recurrences).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Metric
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section5
/-- The centred `L²` norm is `2`-Lipschitz for the `L²` distance on a probability space. -/
theorem section5_centered_eLpNorm_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    eLpNorm (fun t => f t - average μ f) 2 μ ≤
      eLpNorm (fun t => g t - average μ g) 2 μ + 2 * eLpNorm (fun t => f t - g t) 2 μ := by
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hgi : Integrable g μ := hg.integrable (by norm_num)
  have hm : AEStronglyMeasurable (fun t => f t - g t) μ :=
    hf.aestronglyMeasurable.sub hg.aestronglyMeasurable
  have hc : average μ f - average μ g = ∫ t, (f t - g t) ∂μ := by
    rw [average_eq_integral, average_eq_integral, integral_sub hfi hgi]
  have hsplit : (fun t => f t - average μ f) = (fun t => g t - average μ g) +
      ((fun t => f t - g t) - fun _ => average μ f - average μ g) := by
    funext t; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hconst : eLpNorm (fun _ : α => average μ f - average μ g) 2 μ ≤
      eLpNorm (fun t => f t - g t) 2 μ := by
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one, hc]
    calc ‖∫ t, (f t - g t) ∂μ‖ₑ ≤ ∫⁻ t, ‖f t - g t‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm (fun t => f t - g t) 1 μ := (eLpNorm_one_eq_lintegral_enorm hm).symm
      _ ≤ eLpNorm (fun t => f t - g t) 2 μ :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  calc eLpNorm (fun t => f t - average μ f) 2 μ
      ≤ eLpNorm (fun t => g t - average μ g) 2 μ +
        eLpNorm ((fun t => f t - g t) - fun _ => average μ f - average μ g) 2 μ := by
        rw [hsplit]; exact eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm (fun t => g t - average μ g) 2 μ +
        (eLpNorm (fun t => f t - g t) 2 μ + eLpNorm (fun t => f t - g t) 2 μ) := by
        gcongr
        exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add le_rfl hconst)
    _ = _ := by rw [two_mul]

/-- An a.e. bound `|f - g| ≤ K` bounds the `L²` distance on a probability space. -/
theorem section5_eLpNorm_sub_le_of_ae_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f g : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (K : ℝ) (hK : ∀ᵐ t ∂μ, |f t - g t| ≤ K) :
    eLpNorm (fun t => f t - g t) 2 μ ≤ ENNReal.ofReal K := by
  have hm : AEStronglyMeasurable (fun t => f t - g t) μ := hf.sub hg
  have h := eLpNorm_le_of_ae_bound (p := 2) hm (C := K)
    (hK.mono fun t ht => by rw [Real.norm_eq_abs]; exact ht)
  refine h.trans_eq ?_
  simp [measure_univ]

/-- Pointed version: `‖f - f x₀‖₂ ≤ ‖g - g x₀‖₂ + 2K` when `|f - g| ≤ K` a.e. and at `x₀`. -/
theorem section5_pointed_eLpNorm_le_of_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f g : α → ℝ) (x₀ : α) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (K : ℝ) (hK : ∀ᵐ t ∂μ, |f t - g t| ≤ K)
    (h0 : |f x₀ - g x₀| ≤ K) :
    eLpNorm (fun t => f t - f x₀) 2 μ ≤
      eLpNorm (fun t => g t - g x₀) 2 μ + 2 * ENNReal.ofReal K := by
  have hsplit : (fun t => f t - f x₀) = (fun t => g t - g x₀) +
      fun t => (f t - g t) - (f x₀ - g x₀) := by
    funext t; simp only [Pi.add_apply]; ring
  have hK0 : 0 ≤ K := (abs_nonneg _).trans h0
  have hb : eLpNorm (fun t => (f t - g t) - (f x₀ - g x₀)) 2 μ ≤ ENNReal.ofReal (2 * K) := by
    have hm : AEStronglyMeasurable (fun t => (f t - g t) - (f x₀ - g x₀)) μ :=
      (hf.sub hg).sub aestronglyMeasurable_const
    have h := eLpNorm_le_of_ae_bound (p := 2) hm
      (C := 2 * K) (hK.mono fun t ht => by
        rw [Real.norm_eq_abs]
        calc |f t - g t - (f x₀ - g x₀)| ≤ |f t - g t| + |f x₀ - g x₀| := abs_sub _ _
          _ ≤ 2 * K := by linarith)
    refine h.trans_eq ?_
    simp [measure_univ]
  rw [hsplit]
  refine (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl (hb.trans_eq ?_))
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- Centred version: `D(f) ≤ D(g) + 2K` when `|f - g| ≤ K` a.e. -/
theorem section5_centered_eLpNorm_le_of_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (K : ℝ)
    (hK : ∀ᵐ t ∂μ, |f t - g t| ≤ K) :
    eLpNorm (fun t => f t - average μ f) 2 μ ≤
      eLpNorm (fun t => g t - average μ g) 2 μ + 2 * ENNReal.ofReal K :=
  (section5_centered_eLpNorm_le μ f g hf hg).trans (add_le_add le_rfl
    (mul_le_mul_right (section5_eLpNorm_sub_le_of_ae_bound μ f g hf.aestronglyMeasurable
      hg.aestronglyMeasurable K hK) 2))

/-- A continuous function on an open set with an a.e. bound satisfies the bound everywhere. -/
theorem section5_abs_le_of_ae_of_continuousOn {d : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContinuousOn f U) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ᵐ x ∂(volume.restrict U), |f x| ≤ K) : ∀ x ∈ U, |f x| ≤ K := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max (-K) (min (f x) K)
  have hg : ContinuousOn g U :=
    (continuous_const.max (continuous_id.min continuous_const)).comp_continuousOn hf
  have hfg : f =ᵐ[volume.restrict U] g := by
    filter_upwards [hK] with x hx
    rw [abs_le] at hx
    simp only [g, min_eq_left hx.2, max_eq_right hx.1]
  intro x hx
  rw [Measure.eqOn_open_of_ae_eq hfg hU hf hg hx, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The sphere probability of radius `r` is a probability measure. -/
theorem section5_sphere_isProbability (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (section5SphereProbability d hd r hr) :=
  ⟨(section5_sphere_mass d hd r hr).2.2⟩

/-- Almost every point of the radius-`r` sphere probability lies in `B_R` when `r < R`. -/
theorem section5_sphere_ae_mem_ball (d : ℕ) (hd : 1 ≤ d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∀ᵐ x ∂(section5SphereProbability d hd r hr), x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R :=
  (section5_radial_sphere_ae_norm d hd r hr).mono fun x hx => by
    rw [mem_ball_zero_iff, hx]; exact hrR

/-- A function continuous on `B_R` is in `L²` of every sphere probability of radius `r < R`. -/
theorem section5_sphere_memLp_of_continuousOn (d : ℕ) (hd : 1 ≤ d) {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContinuousOn f (ball 0 R)) :
    MemLp f 2 (section5SphereProbability d hd r hr) := by
  have hsub : sphere (0 : EuclideanSpace ℝ (Fin d)) r ⊆ ball 0 R := fun x hx => by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx]; exact hrR
  have hcont : ContinuousOn f (sphere 0 r) := hf.mono hsub
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) r).exists_bound_of_continuousOn
    hcont
  have hms : AEStronglyMeasurable f (section5SphereProbability d hd r hr) := by
    change AEStronglyMeasurable _ (((Measure.euclideanHausdorffMeasure (d - 1))
      (sphere (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ •
      (Measure.euclideanHausdorffMeasure (d - 1)).restrict (sphere 0 r))
    exact (hcont.aestronglyMeasurable isClosed_sphere.measurableSet).smul_measure _
  have := section5_sphere_isProbability d hd r hr
  exact MemLp.of_bound hms C ((section5_radial_sphere_ae_norm d hd r hr).mono fun x hx =>
    hC x (mem_sphere_zero_iff_norm.mpr hx))

/-- The forcing term of the sphere recurrence: `2K + 2K ≤ 4·2^p·C₁ · M · R^p` for `K = C₁ M R₁^p`, `R₁ ≤ 2R`. -/
theorem section5_recurrence_forcing_le (C₁ p R R₁ : ℝ) (M : ℝ≥0∞) (hp : 0 ≤ p) (hR : 0 < R)
    (hR₁ : 0 < R₁) (hR₁2 : R₁ ≤ 2 * R) :
    2 * (ENNReal.ofReal C₁ * M * ENNReal.ofReal (R₁ ^ p)) +
        2 * (ENNReal.ofReal C₁ * M * ENNReal.ofReal (R₁ ^ p)) ≤
      ENNReal.ofReal (4 * (2 : ℝ) ^ p * C₁) * M * ENNReal.ofReal (R ^ p) := by
  have hR1p : R₁ ^ p ≤ (2 : ℝ) ^ p * R ^ p := by
    rw [← Real.mul_rpow (by norm_num) hR.le]
    exact Real.rpow_le_rpow hR₁.le hR₁2 hp
  have e1 : ENNReal.ofReal (4 * (2 : ℝ) ^ p * C₁) =
      4 * ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal C₁ := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * 2 ^ p),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
  have e2 : ENNReal.ofReal ((2 : ℝ) ^ p * R ^ p) =
      ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal (R ^ p) :=
    ENNReal.ofReal_mul (by positivity)
  have h3 : ENNReal.ofReal (R₁ ^ p) ≤ ENNReal.ofReal ((2 : ℝ) ^ p * R ^ p) :=
    ENNReal.ofReal_le_ofReal hR1p
  calc 2 * (ENNReal.ofReal C₁ * M * ENNReal.ofReal (R₁ ^ p)) +
        2 * (ENNReal.ofReal C₁ * M * ENNReal.ofReal (R₁ ^ p))
      ≤ 2 * (ENNReal.ofReal C₁ * M * ENNReal.ofReal ((2 : ℝ) ^ p * R ^ p)) +
        2 * (ENNReal.ofReal C₁ * M * ENNReal.ofReal ((2 : ℝ) ^ p * R ^ p)) := by
        gcongr
    _ = ENNReal.ofReal (4 * (2 : ℝ) ^ p * C₁) * M * ENNReal.ofReal (R ^ p) := by
        rw [e1, e2]; ring

/-- The `ENNReal` chain closing each sphere recurrence. -/
theorem section5_ennreal_chain (a b c d k Φ τ : ℝ≥0∞) (h1 : a ≤ b + k) (h2 : b ≤ τ * c)
    (h3 : c ≤ d + k) (hτ : τ ≤ 1) (hk : k + k ≤ Φ) : a ≤ τ * d + Φ :=
  calc a ≤ b + k := h1
    _ ≤ τ * c + k := add_le_add h2 le_rfl
    _ ≤ τ * (d + k) + k := add_le_add (mul_le_mul_right h3 τ) le_rfl
    _ = τ * d + (τ * k + k) := by rw [mul_add, add_assoc]
    _ ≤ τ * d + (k + k) := add_le_add le_rfl (add_le_add (mul_le_of_le_one_left zero_le hτ) le_rfl)
    _ ≤ τ * d + Φ := add_le_add le_rfl hk

end PaperFormalization.Internal

end
