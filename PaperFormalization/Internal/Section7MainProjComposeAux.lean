module

public import PaperFormalization.Internal.Section7MainProjStatements
public import PaperFormalization.Internal.Section7MainProjPolar
public import PaperFormalization.Internal.Section7MainProjSphere
public import PaperFormalization.Internal.Section7MainProjTest
public import PaperFormalization.Internal.Section5SphereMass
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection part 2 helpers

Sphere integral bounds, `ρ′/ρ = (n−2)/r + 2r/(ε+r²)`, the Step-3 link and the Step-4 extraction for the
first mode `W(r) = ∫ V(rξ) ξ₁ dP`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_proj_isProb (n : ℕ) (hn : 2 ≤ n) : IsProbabilityMeasure (t7pP n hn) :=
  ⟨(section5_sphere_mass (n - 1) (by omega) 1 zero_lt_one).2.2⟩

/-- `|∫ h dP| ≤ B` when `|h| ≤ B` on the unit sphere. -/
theorem section7_proj_sphere_abs_le (n : ℕ) (hn : 2 ≤ n) (h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (B : ℝ) (hb : ∀ θ : EuclideanSpace ℝ (Fin (n - 1)), ‖θ‖ = 1 → |h θ| ≤ B) :
    |∫ θ, h θ ∂(t7pP n hn)| ≤ B := by
  have := section7_proj_isProb n hn
  have hnorm := section7_proj_sphere_ae_norm (n - 1) (by omega)
  have := norm_integral_le_of_norm_le_const (μ := t7pP n hn) (f := h) (C := B) (by
    filter_upwards [hnorm] with θ hθ
    rw [Real.norm_eq_abs]
    exact hb θ hθ)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact this

theorem section7_proj_coord_abs_le {d : ℕ} (j : Fin d) (θ : EuclideanSpace ℝ (Fin d)) :
    |θ j| ≤ ‖θ‖ := by
  have := PiLp.norm_apply_le θ j
  rwa [Real.norm_eq_abs] at this

/-- `ρ′ = ρ ((n−2)/r + 2r/(ε+r²))` for `ρ = r^{n−2}(ε+r²)`, `r > 0`. -/
theorem section7_proj_deriv_rho (n : ℕ) (hn : 2 ≤ n) (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    deriv (fun r : ℝ => r ^ (n - 2) * (ε + r ^ 2)) r =
      r ^ (n - 2) * (ε + r ^ 2) * (((n : ℝ) - 2) / r + 2 * r / (ε + r ^ 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk2 : k + 2 - 2 = k := by omega
  rw [hk2]
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h : HasDerivAt (fun y : ℝ => y ^ k * (ε + y ^ 2))
      ((k : ℝ) * r ^ (k - 1) * (ε + r ^ 2) + r ^ k * (2 * r)) r :=
    (hasDerivAt_pow k r).mul (hsq.const_add ε)
  rw [h.deriv]
  have hkr : (k : ℝ) * r ^ (k - 1) = (k : ℝ) * r ^ k / r := by
    rcases k with _ | k
    · simp
    · rw [pow_succ]; field_simp; simp
  rw [hkr]
  push_cast
  have hr0 : r ≠ 0 := hr.ne'
  have hεr : ε + r ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Step-3 link: the half-space sign integrates to `W(r) ≥ (κ − b₁) c² r`. -/
theorem section7_proj_link (n : ℕ) (hn : 2 ≤ n) (κ c2 : ℝ) (b : EuclideanSpace ℝ (Fin (n - 1)))
    (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (C : ℝ)
    (hVb : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, |V t| ≤ C)
    (hsign : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
      0 ≤ (V t + inner ℝ b t - κ * t (t7j1 n hn)) * t (t7j1 n hn))
    (hc2 : ∫ ξ, ξ (t7j1 n hn) ^ 2 ∂(t7pP n hn) = c2)
    (hmom : ∀ v : EuclideanSpace ℝ (Fin (n - 1)),
      ∫ ξ, inner ℝ v ξ * ξ (t7j1 n hn) ∂(t7pP n hn) = v (t7j1 n hn) * c2)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hVm : AEStronglyMeasurable (fun ξ => V (r • ξ)) (t7pP n hn)) :
    (κ - b (t7j1 n hn)) * c2 * r ≤ t7p_mode n hn V r := by
  have := section7_proj_isProb n hn
  have hnorm := section7_proj_sphere_ae_norm (n - 1) (by omega)
  set j := t7j1 n hn
  have hin : ∀ θ : EuclideanSpace ℝ (Fin (n - 1)), ‖θ‖ = 1 →
      r • θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 := by
    intro θ hθ
    rw [mem_ball_zero_iff, section7_proj_norm_smul_sphere r hr.1 θ hθ]
    exact hr.2
  have hcm : Measurable (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => θ j) :=
    (section7_proj_coord_contDiff j).continuous.measurable
  have hI1 : Integrable (fun ξ => V (r • ξ) * ξ j) (t7pP n hn) := by
    refine Integrable.of_bound (hVm.mul hcm.aestronglyMeasurable) C ?_
    filter_upwards [hnorm] with θ hθ
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hVb _ (hin θ hθ)
    have h2 := section7_proj_coord_abs_le j θ
    rw [hθ] at h2
    calc |V (r • θ)| * |θ j| ≤ |V (r • θ)| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ C := by linarith
  have hI2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin (n - 1)) => inner ℝ b ξ * ξ j)
      (t7pP n hn) := by
    refine Integrable.of_bound ((continuous_const.inner continuous_id).mul
      (section7_proj_coord_contDiff j).continuous).aestronglyMeasurable ‖b‖ ?_
    filter_upwards [hnorm] with θ hθ
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_real_inner_le_norm b θ
    have h2 := section7_proj_coord_abs_le j θ
    rw [hθ] at h1 h2
    calc |inner ℝ b θ| * |θ j| ≤ ‖b‖ * 1 * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = ‖b‖ := by ring
  have hI3 : Integrable (fun ξ : EuclideanSpace ℝ (Fin (n - 1)) => ξ j ^ 2) (t7pP n hn) := by
    refine Integrable.of_bound ((section7_proj_coord_contDiff j).continuous.pow 2).aestronglyMeasurable
      1 ?_
    filter_upwards [hnorm] with θ hθ
    have h2 := section7_proj_coord_abs_le j θ
    rw [hθ] at h2
    rw [Real.norm_eq_abs, abs_pow]
    nlinarith [abs_nonneg (θ j)]
  have h12 : Integrable (fun ξ : EuclideanSpace ℝ (Fin (n - 1)) =>
      V (r • ξ) * ξ j + r * (inner ℝ b ξ * ξ j)) (t7pP n hn) := hI1.add (hI2.const_mul r)
  have hpos : 0 ≤ ∫ ξ, (V (r • ξ) * ξ j + r * (inner ℝ b ξ * ξ j) - κ * r * ξ j ^ 2)
      ∂(t7pP n hn) := by
    apply integral_nonneg_of_ae
    filter_upwards [hnorm] with θ hθ
    have h := hsign _ (hin θ hθ)
    rw [real_inner_smul_right, PiLp.smul_apply, smul_eq_mul] at h
    have h' : 0 ≤ r * ((V (r • θ) * θ j + r * (inner ℝ b θ * θ j) - κ * r * θ j ^ 2)) := by
      have e : r * ((V (r • θ) * θ j + r * (inner ℝ b θ * θ j) - κ * r * θ j ^ 2)) =
          (V (r • θ) + r * inner ℝ b θ - κ * (r * θ j)) * (r * θ j) := by ring
      rw [e]
      exact h
    exact (mul_nonneg_iff_of_pos_left hr.1).mp h'
  have hint : (∫ ξ, (V (r • ξ) * ξ j + r * (inner ℝ b ξ * ξ j) - κ * r * ξ j ^ 2)
      ∂(t7pP n hn)) = t7p_mode n hn V r + r * (b j * c2) - κ * r * c2 := by
    rw [integral_sub h12 (hI3.const_mul (κ * r)), integral_add hI1 (hI2.const_mul r),
      integral_const_mul, integral_const_mul, hmom b, hc2]
    rfl
  rw [hint] at hpos
  nlinarith [hr.1]

/-- Step-4 extraction: `|W(r)| ≤ |V(t)|` for some `|t| = r`. -/
theorem section7_proj_extract (n : ℕ) (hn : 2 ≤ n) (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hVc : ContinuousOn V (Metric.ball 0 1)) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ t : EuclideanSpace ℝ (Fin (n - 1)), ‖t‖ = r ∧ |t7p_mode n hn V r| ≤ |V t| := by
  have hK : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) r) :=
    isCompact_sphere 0 r
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) r).Nonempty := by
    have := section7_proj_isProb n hn
    have hnorm : ∀ᵐ θ ∂(t7pP n hn), ‖θ‖ = 1 := section7_proj_sphere_ae_norm (n - 1) (by omega)
    obtain ⟨θ0, hθ0⟩ := hnorm.exists
    exact ⟨r • θ0, by rw [mem_sphere_zero_iff_norm, section7_proj_norm_smul_sphere r hr.1 θ0 hθ0]⟩
  have hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) r ⊆ Metric.ball 0 1 := by
    intro t ht
    rw [mem_sphere_zero_iff_norm] at ht
    rw [mem_ball_zero_iff, ht]
    exact hr.2
  obtain ⟨t₀, ht₀, hmax⟩ := hK.exists_isMaxOn hne (hVc.mono hsub).abs
  refine ⟨t₀, mem_sphere_zero_iff_norm.mp ht₀, ?_⟩
  refine section7_proj_sphere_abs_le n hn (fun θ => V (r • θ) * θ (t7j1 n hn)) (|V t₀|) ?_
  intro θ hθ
  have hmem : r • θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) r := by
    rw [mem_sphere_zero_iff_norm, section7_proj_norm_smul_sphere r hr.1 θ hθ]
  have h1 : |V (r • θ)| ≤ |V t₀| := hmax hmem
  have h2 := section7_proj_coord_abs_le (t7j1 n hn) θ
  rw [hθ] at h2
  rw [abs_mul]
  calc |V (r • θ)| * |θ (t7j1 n hn)| ≤ |V t₀| * 1 := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
    _ = |V t₀| := mul_one _

end PaperFormalization.Internal

end
