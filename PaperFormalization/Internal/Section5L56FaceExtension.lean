module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Internal.Section5L56Statements2
public import PaperFormalization.Internal.GT836ConormalChartBasic
public import PaperFormalization.Internal.Section5UHVerticalAffineLip
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Lemma 5.6: extension of a bounded Hölder derivative field to the closure -/

set_option autoImplicit false

public section

open Filter Topology
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- A `β`-Hölder map (`0 < β`) on `D` into a complete space has a limit along `𝓝[D] x` at every
point of `closure D`; `extendFrom D Φ` is that limit. -/
theorem section5_l56_tendsto_extendFrom_of_holder {X V : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [CompleteSpace V] {β : ℝ≥0} (hβ : 0 < β) {D : Set X} {Φ : X → V}
    {L : ℝ} (hH : ∀ x ∈ D, ∀ y ∈ D, dist (Φ x) (Φ y) ≤ L * dist x y ^ (β : ℝ))
    {x : X} (hx : x ∈ closure D) : Tendsto Φ (𝓝[D] x) (𝓝 (extendFrom D Φ x)) := by
  have : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  apply tendsto_extendFrom
  have hc : Cauchy (map Φ (𝓝[D] x)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hcont : ContinuousAt (fun r : ℝ => L * r ^ (β : ℝ)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 β (Or.inr β.coe_nonneg))
    have h0 : L * (0 : ℝ) ^ (β : ℝ) = 0 := by
      rw [Real.zero_rpow (by exact_mod_cast hβ.ne'), mul_zero]
    have hδ' := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨δ, hδ, hδε⟩ := hδ'
    refine ⟨Φ '' (D ∩ Metric.ball x (δ / 2)), ?_, ?_⟩
    · rw [Filter.mem_map]
      exact Filter.mem_of_superset (inter_mem_nhdsWithin D (Metric.ball_mem_nhds x (half_pos hδ)))
        (Set.subset_preimage_image _ _)
    · rintro _ ⟨y, ⟨hyD, hy⟩, rfl⟩ _ ⟨z, ⟨hzD, hz⟩, rfl⟩
      have hyz : dist y z < δ := by
        calc dist y z ≤ dist y x + dist z x := dist_triangle_right _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add hy hz
          _ = δ := add_halves δ
      have h1 := hδε (x := dist y z) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg])
      rw [h0, Real.dist_eq, sub_zero] at h1
      exact lt_of_le_of_lt (hH y hyD z hzD) (lt_of_le_of_lt (le_abs_self _) h1)
  have hy := CompleteSpace.complete hc
  obtain ⟨y, hy⟩ := hy
  exact ⟨y, hy⟩

/-- Generic form of the extension lemma on a metric space. -/
theorem section5_l56_holder_extension {X V : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [CompleteSpace V] {β : ℝ≥0} (hβ : 0 < β) {D : Set X} {Φ : X → V}
    {L : ℝ} (hnorm : ∀ x ∈ D, ‖Φ x‖ ≤ L)
    (hH : ∀ x ∈ D, ∀ y ∈ D, dist (Φ x) (Φ y) ≤ L * dist x y ^ (β : ℝ)) :
    (∀ x ∈ D, extendFrom D Φ x = Φ x) ∧
    (∀ x ∈ closure D, ‖extendFrom D Φ x‖ ≤ L) ∧
    (∀ x ∈ closure D, ∀ y ∈ closure D,
      dist (extendFrom D Φ x) (extendFrom D Φ y) ≤ L * dist x y ^ (β : ℝ)) := by
  have htend : ∀ x ∈ closure D, Tendsto Φ (𝓝[D] x) (𝓝 (extendFrom D Φ x)) :=
    fun x hx => section5_l56_tendsto_extendFrom_of_holder hβ hH hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · apply extendFrom_eq (subset_closure hx)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (eventually_nhdsWithin_of_forall fun y hy => hH y hy x hx) ?_
    have hc : Continuous fun y : X => L * dist y x ^ (β : ℝ) :=
      continuous_const.mul ((Real.continuous_rpow_const β.coe_nonneg).comp
        (continuous_id.dist continuous_const))
    have h1 := hc.tendsto x
    rw [dist_self, Real.zero_rpow (by exact_mod_cast hβ.ne'), mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · have : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact le_of_tendsto (htend x hx).norm (eventually_nhdsWithin_of_forall hnorm)
  · have : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
    have h1 : Tendsto (fun p : X × X => dist (Φ p.1) (Φ p.2)) (𝓝[D] x ×ˢ 𝓝[D] y)
        (𝓝 (dist (extendFrom D Φ x) (extendFrom D Φ y))) :=
      ((htend x hx).comp tendsto_fst).dist ((htend y hy).comp tendsto_snd)
    have hc : Continuous fun p : X × X => L * dist p.1 p.2 ^ (β : ℝ) :=
      continuous_const.mul ((Real.continuous_rpow_const β.coe_nonneg).comp
        (continuous_fst.dist continuous_snd))
    have h2 : Tendsto (fun p : X × X => L * dist p.1 p.2 ^ (β : ℝ)) (𝓝[D] x ×ˢ 𝓝[D] y)
        (𝓝 (L * dist x y ^ (β : ℝ))) := by
      refine (hc.tendsto (x, y)).mono_left ?_
      rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    have h3 : ∀ᶠ p in 𝓝[D] x ×ˢ 𝓝[D] y, dist (Φ p.1) (Φ p.2) ≤ L * dist p.1 p.2 ^ (β : ℝ) :=
      Filter.mem_of_superset (Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin)
        fun p hp => hH p.1 hp.1 p.2 hp.2
    exact le_of_tendsto_of_tendsto h1 h2 h3

/-- Extension of a bounded Hölder derivative field to the closure. -/
theorem section5_l56_derivative_extension : section5_l56_derivative_extension_statement := by
  intro n β D Φ L hβ hL hbd
  have hsup : section3SupNorm D Φ ≤ ENNReal.ofReal L := le_trans le_self_add hbd
  have hsemi : section3HolderSeminorm β D Φ ≤ ENNReal.ofReal L := le_trans le_add_self hbd
  have hnorm : ∀ x ∈ D, ‖Φ x‖ ≤ L := section5_supNorm_le hL hsup
  have hH : ∀ x ∈ D, ∀ y ∈ D, dist (Φ x) (Φ y) ≤ L * dist x y ^ (β : ℝ) :=
    gt836_chart_dist_le_of_eHolderNorm_le hL hsemi
  have hext := section5_l56_holder_extension hβ hnorm hH
  refine ⟨extendFrom D Φ, hext.1, hext.2.1, fun x hx y hy => ?_⟩
  have h := hext.2.2 x hx y hy
  rwa [dist_eq_norm, dist_eq_norm] at h

end PaperFormalization.Internal

end
