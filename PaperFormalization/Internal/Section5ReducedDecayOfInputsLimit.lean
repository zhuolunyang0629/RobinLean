module

public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Order.LeftRightNhds
import PaperFormalization.Internal.Section5ReducedDecayOfInputsSphere
import PaperFormalization.Internal.Section5RadialTraceCauchy
import PaperFormalization.Internal.Section5SphereScaling
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Passage to the outer radius: dilation of sphere norms and a one-sided limit lemma.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section5
/-- Dilation formula for the centred sphere norm. -/
theorem section5_sphere_centered_scale (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    eLpNorm (fun t => v t - average (section5SphereProbability d hd r hr) v) 2
        (section5SphereProbability d hd r hr) =
      eLpNorm (fun θ => v (r • θ) -
          average (section5SphereProbability d hd 1 zero_lt_one) (fun θ => v (r • θ))) 2
        (section5SphereProbability d hd 1 zero_lt_one) := by
  have he : MeasurableEmbedding (fun t : EuclideanSpace ℝ (Fin d) => r • t) :=
    measurableEmbedding_const_smul₀ hr.ne'
  haveI := section5_sphere_isProbability d hd 1 zero_lt_one
  haveI := section5_sphere_isProbability d hd r hr
  have havg : average (section5SphereProbability d hd r hr) v =
      average (section5SphereProbability d hd 1 zero_lt_one) (fun θ => v (r • θ)) := by
    rw [average_eq_integral, average_eq_integral, ← section5_sphere_scaling d hd r hr,
      he.integral_map]
  rw [havg, ← section5_sphere_scaling d hd r hr, he.eLpNorm_map_measure]
  try rfl

/-- Dilation formula for the pointed sphere norm. -/
theorem section5_sphere_pointed_scale (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    eLpNorm (fun t => v t - c) 2 (section5SphereProbability d hd r hr) =
      eLpNorm (fun θ => v (r • θ) - c) 2 (section5SphereProbability d hd 1 zero_lt_one) := by
  have he : MeasurableEmbedding (fun t : EuclideanSpace ℝ (Fin d) => r • t) :=
    measurableEmbedding_const_smul₀ hr.ne'
  rw [← section5_sphere_scaling d hd r hr, he.eLpNorm_map_measure]
  try rfl

/-- Comparison of the sphere norms at an inner radius with those at the outer radius. -/
theorem section5_sphere_norms_le_outer (d : ℕ) (hd : 1 ≤ d) {r R₀ : ℝ} (hr : 0 < r)
    (hrR₀ : r < R₀) (hR₀ : 0 < R₀) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv : ContinuousOn v (ball 0 R₀)) (hv₀ : MemLp v 2 (section5SphereProbability d hd R₀ hR₀)) :
    eLpNorm (fun t => v t - average (section5SphereProbability d hd r hr) v) 2
        (section5SphereProbability d hd r hr) ≤
      eLpNorm (fun t => v t - average (section5SphereProbability d hd R₀ hR₀) v) 2
        (section5SphereProbability d hd R₀ hR₀) +
        2 * eLpNorm (fun θ => v (r • θ) - v (R₀ • θ)) 2
          (section5SphereProbability d hd 1 zero_lt_one) ∧
    eLpNorm (fun t => v t - v 0) 2 (section5SphereProbability d hd r hr) ≤
      eLpNorm (fun t => v t - v 0) 2 (section5SphereProbability d hd R₀ hR₀) +
        2 * eLpNorm (fun θ => v (r • θ) - v (R₀ • θ)) 2
          (section5SphereProbability d hd 1 zero_lt_one) ∧
    eLpNorm (fun θ => v (r • θ) - v (R₀ • θ)) 2
      (section5SphereProbability d hd 1 zero_lt_one) ≠ ⊤ := by
  haveI := section5_sphere_isProbability d hd 1 zero_lt_one
  have he : MeasurableEmbedding (fun t : EuclideanSpace ℝ (Fin d) => R₀ • t) :=
    measurableEmbedding_const_smul₀ hR₀.ne'
  have hr1 : MemLp (fun θ => v (r • θ)) 2 (section5SphereProbability d hd 1 zero_lt_one) :=
    section5_radial_memLp_slice d hd hr hrR₀ v hv
  have hR1 : MemLp (fun θ => v (R₀ • θ)) 2 (section5SphereProbability d hd 1 zero_lt_one) := by
    rw [← section5_sphere_scaling d hd R₀ hR₀, he.memLp_map_measure_iff] at hv₀
    exact hv₀
  refine ⟨?_, ?_, (hr1.sub hR1).eLpNorm_ne_top⟩
  · rw [section5_sphere_centered_scale d hd r hr, section5_sphere_centered_scale d hd R₀ hR₀]
    exact section5_centered_eLpNorm_le _ _ _ hr1 hR1
  · rw [section5_sphere_pointed_scale d hd r hr, section5_sphere_pointed_scale d hd R₀ hR₀]
    have hsplit : (fun θ : EuclideanSpace ℝ (Fin d) => v (r • θ) - v 0) =
        (fun θ => v (R₀ • θ) - v 0) + fun θ => v (r • θ) - v (R₀ • θ) := by
      funext θ; simp only [Pi.add_apply]; ring
    rw [hsplit]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl ?_)
    rw [two_mul]
    exact le_add_self

/-- A one-sided limit at the outer radius: a bound valid for all `R ∈ (ρ, R₀)`, with the outer
quantity entering through `c + 2 e(R)`, `e → 0`, passes to `R = R₀`. -/
theorem section5_le_of_left_limit (R₀ ρ x c : ℝ) (hρ : ρ < R₀) (g h e : ℝ → ℝ)
    (hg : ContinuousAt g R₀) (hh : ContinuousAt h R₀) (he : Tendsto e (𝓝[<] R₀) (𝓝 0))
    (hb : ∀ R, ρ < R → R < R₀ → x ≤ g R * (c + 2 * e R) + h R) :
    x ≤ g R₀ * c + h R₀ := by
  have hT : Tendsto (fun R => g R * (c + 2 * e R) + h R) (𝓝[<] R₀)
      (𝓝 (g R₀ * (c + 2 * 0) + h R₀)) :=
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_const_nhds.add (he.const_mul 2))).add (hh.tendsto.mono_left nhdsWithin_le_nhds)
  have hev : ∀ᶠ R in 𝓝[<] R₀, x ≤ g R * (c + 2 * e R) + h R :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hρ) fun R hR => hb R hR.1 hR.2
  have := ge_of_tendsto hT hev
  simpa using this

end PaperFormalization.Internal

end
