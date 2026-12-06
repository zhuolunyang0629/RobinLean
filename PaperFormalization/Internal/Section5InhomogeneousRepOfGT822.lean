module

public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Internal.Section5InhomogeneousRepOfGT822Statement
public import PaperFormalization.Internal.Section5InhomogeneousRepOfGT822Data
public import PaperFormalization.Internal.Section5InhomogeneousRepOfGT822Coeff
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimInterval
public import Mathlib.Analysis.Normed.Module.Connected

/-! # Inhomogeneous continuous representative, conditional on GT Theorem 8.22

The GT 8.22 proposition enters only as the premise `hGT822`. For `d ≥ 2` it is
instantiated with `q = 2d` (from `section5_weighted_data_gt822_exponents`),
`κ = Λ/λ`, `τ = ν R₀`, `R₀ = R`, `Ω = ball 0 R`, `A = (ε + ‖t‖²) I`, `b = c = 0`,
`z = -2/γ`, data `F`, `G`, `λ = ε`, `Λ = d (ε + R²)`, `ν = ε⁻¹ (2 γ⁻¹) + 1`; only the
continuous a.e. representative is kept (the Hölder and oscillation outputs are discarded).
The dimension `d = 1` uses the internal `section5_a01_interval_continuous_representative`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Section5
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

/-- The inhomogeneous continuous representative in every dimension `d ≥ 2`, from GT 8.22, given `F ∈ L^q`, `G ∈ L^{q/2}` (`q > d`, `q > 2`). -/
theorem section5_a03_two_le_of_gt822 (hGT822 : section5_a03_gt822_holder_statement)
    {d : ℕ} (hd : 2 ≤ d) {R ε γ : ℝ} (hR : 0 < R) (hε : 0 < ε) (hγ : 0 < γ)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Section5.section5_is_reduced_solution ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ ε 1 γ hε
      zero_lt_one hγ u F G)
    {q : ℝ} (hq : (d : ℝ) < q) (hq2 : 2 < q)
    (hFq : MemLp F (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 R)))
    (hGq : MemLp G (ENNReal.ofReal (q / 2)) (volume.restrict (Metric.ball 0 R))) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (Metric.ball 0 R) ∧
      v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst := by
  have hd1 : 1 ≤ d := by omega
  have hΛ : 0 < (d : ℝ) * (ε + R ^ 2) :=
    mul_pos (by exact_mod_cast hd1) (by positivity)
  have hν : 0 ≤ ε⁻¹ * (2 * γ⁻¹) + 1 := by positivity
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hFi : Integrable F (volume.restrict (Metric.ball 0 R)) :=
    hFq.integrable (ENNReal.one_le_ofReal.mpr (by linarith))
  have hGi : Integrable G (volume.restrict (Metric.ball 0 R)) :=
    hGq.integrable (ENNReal.one_le_ofReal.mpr (by linarith))
  obtain ⟨α, -, h1⟩ := hGT822 d hd ((d : ℝ) * (ε + R ^ 2) / ε) q
    ((ε⁻¹ * (2 * γ⁻¹) + 1) * R) (div_pos hΛ hε) hq (mul_nonneg hν hR.le)
  obtain ⟨C, -, h2⟩ := h1 (ε⁻¹ * (2 * γ⁻¹) + 1) R hν hR rfl
  obtain ⟨v, hv, hcont, -⟩ := h2 ε ((d : ℝ) * (ε + R ^ 2)) hε hΛ rfl
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ (section5_a01_gt811_ball_ne_univ hd1 R)
    (Metric.isConnected_ball hR) (section5_a03_gt822_coeff ε) (fun _ => 0) (fun _ => 0)
    (fun _ => -(2 * γ⁻¹))
    (fun i j => section5_a03_gt822_coeff_aestronglyMeasurable ε _ i j)
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x _ ξ => section5_a03_gt822_coeff_elliptic x ξ)
    (fun x hx => section5_a03_gt822_coeff_frobenius hd1 hε hx)
    (fun _ _ => section5_a03_gt822_lower_order_bound hε hγ)
    u F G hFq hGq hu.1 hu.2.1 (section5_a03_gt822_locallyIntegrableOn_flux hε u)
    (section5_a03_gt822_locallyIntegrableOn_lower γ u)
    (section5_a03_gt822_weak_identity hε hγ u hu hFi hGi)
  exact ⟨v, hcont, hv⟩

/-- `inhomogeneous_continuous_representative_statement` in every dimension `d ≥ 1`:
`d = 1` internally (H¹ on an interval), `d ≥ 2` from the GT 8.22 proposition. -/
theorem section5_inhomogeneous_continuous_representative_of_gt822
    (hGT822 : section5_a03_gt822_holder_statement) :
    ∀ (d : ℕ), 1 ≤ d →
  ∀ (R ε γ σ s : ℝ), 0 < R → ∀ (hε : 0 < ε) (hγ : 0 < γ),
  0 < σ → 0 ≤ s → s ≤ 1 / 2 →
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  ∀ (u : ↥(Sobolev.h1_subspace B)) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (G : EuclideanSpace ℝ (Fin d) → ℝ),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
  section5WeightedNorm ε hε σ s (Metric.ball 0 R) F < ⊤ →
  section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 R) G < ⊤ →
  ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn v (Metric.ball 0 R) ∧
    v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst := by
  intro d hd R ε γ σ s hR hε hγ hσ hs hs' B u F G hu hF hG
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · obtain rfl : d = 1 := by omega
    exact section5_a01_interval_continuous_representative R u
  · obtain ⟨q, hq, hq2, hFq, hGq⟩ := section5_weighted_data_gt822_exponents d hd2 R ε γ σ s hR
      hε hγ hσ hs hs' u F G hu hF hG
    exact section5_a03_two_le_of_gt822 hGT822 hd2 hR hε hγ u hu hq hq2 hFq hGq

end PaperFormalization.Internal

end
