module

public import PaperFormalization.Internal.Section5UHReflection
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsSphere
public import PaperFormalization.Internal.Section5ReducedDecayOfInputsLimit
public import PaperFormalization.Internal.Section5SphereOddMean
public import PaperFormalization.Internal.Section5RadialTraceCauchy
public import PaperFormalization.Internal.Section5SphereScaling
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! # Section 5 (Lemma 5.5): odd sphere means and the outer-radius bound for the output of Proposition 5.1 -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section5

/-! ### spheres -/

theorem section5_ts_outer_le {d : ℕ} (hd : 1 ≤ d) {R₀ K : ℝ} (hR₀ : 0 < R₀) (_hK : 0 ≤ K)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (hvc : ContinuousOn v (ball 0 R₀))
    (hvK : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀, |v t| ≤ K)
    (hmem : MemLp v 2 (section5SphereProbability d hd R₀ hR₀))
    (hlim : Tendsto (fun r : ℝ => eLpNorm
      (fun θ : EuclideanSpace ℝ (Fin d) => v (r • θ) - v (R₀ • θ)) 2
      (section5SphereProbability d hd 1 zero_lt_one)) (𝓝[<] R₀) (𝓝 0)) :
    eLpNorm (fun t => v t - average (section5SphereProbability d hd R₀ hR₀) v) 2
      (section5SphereProbability d hd R₀ hR₀) ≤ 2 * ENNReal.ofReal K := by
  haveI := section5_sphere_isProbability d hd 1 zero_lt_one
  have he : MeasurableEmbedding (fun t : EuclideanSpace ℝ (Fin d) => R₀ • t) :=
    measurableEmbedding_const_smul₀ hR₀.ne'
  have hR1 : MemLp (fun θ => v (R₀ • θ)) 2 (section5SphereProbability d hd 1 zero_lt_one) := by
    rw [← section5_sphere_scaling d hd R₀ hR₀, he.memLp_map_measure_iff] at hmem
    exact hmem
  rw [section5_sphere_centered_scale d hd R₀ hR₀]
  have hbound : ∀ r ∈ Set.Ioo 0 R₀,
      eLpNorm (fun θ => v (R₀ • θ) - average (section5SphereProbability d hd 1 zero_lt_one)
        (fun θ => v (R₀ • θ))) 2 (section5SphereProbability d hd 1 zero_lt_one) ≤
      2 * ENNReal.ofReal K + 2 * eLpNorm (fun θ : EuclideanSpace ℝ (Fin d) => v (r • θ) - v (R₀ • θ)) 2
        (section5SphereProbability d hd 1 zero_lt_one) := by
    intro r hr
    have hr1 : MemLp (fun θ => v (r • θ)) 2 (section5SphereProbability d hd 1 zero_lt_one) :=
      section5_radial_memLp_slice d hd hr.1 hr.2 v hvc
    have h1 := section5_centered_eLpNorm_le (section5SphereProbability d hd 1 zero_lt_one)
      (fun θ => v (R₀ • θ)) (fun θ => v (r • θ)) hR1 hr1
    have hb : ∀ᵐ t ∂(section5SphereProbability d hd 1 zero_lt_one), |v (r • t) - 0| ≤ K := by
      filter_upwards [section5_radial_sphere_ae_norm d hd 1 zero_lt_one] with t ht
      rw [sub_zero]
      refine hvK _ ?_
      rw [mem_ball_zero_iff, norm_smul, ht, Real.norm_eq_abs, abs_of_pos hr.1, mul_one]
      exact hr.2
    have h2 : eLpNorm (fun θ => v (r • θ) - average (section5SphereProbability d hd 1 zero_lt_one)
        (fun θ => v (r • θ))) 2 (section5SphereProbability d hd 1 zero_lt_one) ≤
        2 * ENNReal.ofReal K := by
      have h2 := section5_centered_eLpNorm_le_of_bound (section5SphereProbability d hd 1 zero_lt_one)
        (fun θ => v (r • θ)) (fun _ => (0 : ℝ)) hr1 (memLp_const 0) K hb
      simpa using h2
    have hsym : eLpNorm (fun t => v (R₀ • t) - v (r • t)) 2
        (section5SphereProbability d hd 1 zero_lt_one) =
        eLpNorm (fun θ : EuclideanSpace ℝ (Fin d) => v (r • θ) - v (R₀ • θ)) 2
          (section5SphereProbability d hd 1 zero_lt_one) := by
      rw [← eLpNorm_neg]
      congr 1
      funext t
      simp
    calc _ ≤ _ := h1
      _ ≤ _ := add_le_add h2 (le_of_eq (congrArg (fun x => 2 * x) hsym))
  have hT : Tendsto (fun r => 2 * ENNReal.ofReal K + 2 * eLpNorm
      (fun θ : EuclideanSpace ℝ (Fin d) => v (r • θ) - v (R₀ • θ)) 2
      (section5SphereProbability d hd 1 zero_lt_one)) (𝓝[<] R₀)
      (𝓝 (2 * ENNReal.ofReal K + 2 * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofNat_ne_top))
  rw [mul_zero, add_zero] at hT
  exact ge_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsLT hR₀) hbound)

theorem section5_ts_sphere_avg_zero {d : ℕ} (hd : 1 ≤ d) {R₀ ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R₀)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (hodd : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀, v (section5ReflE j t) = -v t) :
    average (section5SphereProbability d hd ρ hρ) v = 0 := by
  by_cases hint : Integrable v (section5SphereProbability d hd ρ hρ)
  · exact section5_sphere_odd_mean d hd ρ hρ (section5ReflE j) v hint
      ((section5_sphere_ae_mem_ball d hd hρ hρR).mono fun t ht => hodd t ht)
  · haveI := section5_sphere_isProbability d hd ρ hρ
    rw [average_eq_integral, integral_undef hint]

theorem section5_ts_sphere_decay {d : ℕ} (hd : 1 ≤ d) {R₀ K CT e : ℝ} (hR₀ : 0 < R₀) (hK : 0 ≤ K)
    (v b : EuclideanSpace ℝ (Fin d) → ℝ) (hvc : ContinuousOn v (ball 0 R₀))
    (hvb : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀, v t = b t)
    (hbK : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀, |b t| ≤ K) (j : Fin d)
    (hodd : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀, b (section5ReflE j t) = -b t)
    (hmem : MemLp v 2 (section5SphereProbability d hd R₀ hR₀))
    (hlim : Tendsto (fun r : ℝ => eLpNorm
      (fun θ : EuclideanSpace ℝ (Fin d) => v (r • θ) - v (R₀ • θ)) 2
      (section5SphereProbability d hd 1 zero_lt_one)) (𝓝[<] R₀) (𝓝 0)) (Mw : ℝ≥0∞)
    (hdec : ∀ (R : ℝ) (hR : 0 < R), R < R₀ / 2 →
      eLpNorm (fun t => v t - average (section5SphereProbability d hd R hR) v) 2
          (section5SphereProbability d hd R hR) ≤
        ENNReal.ofReal CT * (Mw + eLpNorm (fun t => v t -
          average (section5SphereProbability d hd R₀ hR₀) v) 2
          (section5SphereProbability d hd R₀ hR₀)) * ENNReal.ofReal (R ^ e)) :
    ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R₀ / 2 →
      eLpNorm (fun t => b t - 0) 2 (section5SphereProbability d hd ρ hρ) ≤
        ENNReal.ofReal CT * (Mw + 2 * ENNReal.ofReal K) * ENNReal.ofReal (ρ ^ e) := by
  intro ρ hρ hρR
  have hρR₀ : ρ < R₀ := by linarith
  have hvK : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀, |v t| ≤ K := by
    intro t ht; rw [hvb t ht]; exact hbK t ht
  have hvodd : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀, v (section5ReflE j t) = -v t := by
    intro t ht
    have ht' : section5ReflE j t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R₀ := by
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]; exact mem_ball_zero_iff.1 ht
    rw [hvb _ ht', hvb _ ht, hodd t ht]
  have havg := section5_ts_sphere_avg_zero hd hρ hρR₀ v j hvodd
  have hA := section5_ts_outer_le hd hR₀ hK v hvc hvK hmem hlim
  have hcongr : eLpNorm (fun t => b t - 0) 2 (section5SphereProbability d hd ρ hρ) =
      eLpNorm (fun t => v t - average (section5SphereProbability d hd ρ hρ) v) 2
        (section5SphereProbability d hd ρ hρ) := by
    rw [havg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [section5_sphere_ae_mem_ball d hd hρ hρR₀] with t ht
    rw [hvb t ht]
  rw [hcongr]
  refine (hdec ρ hρ hρR).trans ?_
  gcongr

end PaperFormalization.Internal
