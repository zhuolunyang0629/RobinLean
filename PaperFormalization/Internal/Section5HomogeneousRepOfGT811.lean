module

public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Coeff
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Weak
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimZero
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimOne
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic.IntervalCases

/-! # Smooth representative of a homogeneous reduced solution, conditional on GT Corollary 8.11

The GT 8.11 proposition enters only as the premise `hGT811`. For
`d ≥ 2` it is instantiated with `Ω = ball 0 R`, `a^{ij} = (ε + ‖t‖²) δ_{ij}`,
`b = c = 0`, `z = -2/γ`, `f = 0`, `λ = ε`, `Λ = d (ε + R²)` and
`ν = ε⁻¹ (2 γ⁻¹) + 1`; the dimensions `d = 0, 1` use the internal results
`section5_a01_dim_zero` and `section5_a01_dim_one`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology ContDiff ENNReal

namespace PaperFormalization.Internal

/-- The smooth-representative statement in every dimension `d ≥ 2`, from the GT 8.11 proposition. -/
theorem section5_a01_two_le_of_gt811 (hGT811 : section5_a01_gt811_smooth_statement) :
    ∀ (d : ℕ), 2 ≤ d → ∀ (R ε γ : ℝ), 0 < R → ∀ (hε : 0 < ε) (hγ : 0 < γ),
    let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∀ u : ↥(Sobolev.h1_subspace B),
    Section5.section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ v (Metric.ball 0 R) ∧
      v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst := by
  intro d hd R ε γ hR hε hγ B u hu
  have hΛ : 0 ≤ (d : ℝ) * (ε + R ^ 2) :=
    mul_nonneg (Nat.cast_nonneg d) (add_nonneg hε.le (sq_nonneg R))
  have hν : 0 ≤ ε⁻¹ * (2 * γ⁻¹) + 1 :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hε.le)
      (mul_nonneg zero_le_two (inv_nonneg.mpr hγ.le))) zero_le_one
  exact hGT811 d hd B (section5_a01_gt811_ball_ne_univ (by omega) R) (Metric.isConnected_ball hR)
    ε ((d : ℝ) * (ε + R ^ 2)) (ε⁻¹ * (2 * γ⁻¹) + 1) hε hΛ hν
    (section5_a01_gt811_coeff ε) (fun _ _ => 0) (fun _ _ => 0) (fun _ => -(2 * γ⁻¹))
    (fun _ => 0)
    (fun i j => (section5_a01_gt811_coeff_contDiff ε i j).continuous.aestronglyMeasurable)
    (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
    aestronglyMeasurable_const
    (fun i j => (section5_a01_gt811_coeff_contDiff ε i j).contDiffOn) (fun _ => contDiffOn_const)
    (fun _ => contDiffOn_const) contDiffOn_const contDiffOn_const
    (fun x _ ξ => section5_a01_gt811_coeff_elliptic ε x ξ)
    (fun _ hx => section5_a01_gt811_coeff_frobenius hε hx)
    (fun _ _ => section5_a01_gt811_lower_order_bound d hε hγ)
    u integrableOn_zero.locallyIntegrableOn
    (fun i => section5_a01_gt811_locallyIntegrableOn_flux hε u i)
    (section5_a01_gt811_locallyIntegrableOn_lower γ u)
    (fun ψ hψ hc hs => section5_a01_gt811_weak_identity hε hγ u hu ψ hψ hc hs)

/-- `homogeneous_smooth_representative_statement` in every dimension, from GT 8.11. -/
theorem section5_homogeneous_smooth_representative_of_gt811
    (hGT811 : section5_a01_gt811_smooth_statement) :
    ∀ (d : ℕ) (R ε γ : ℝ), 0 < R → ∀ (hε : 0 < ε) (hγ : 0 < γ),
    let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∀ u : ↥(Sobolev.h1_subspace B),
    Section5.section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ v (Metric.ball 0 R) ∧
      v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst := by
  intro d R ε γ hR hε hγ
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · exact section5_a01_dim_zero R ε γ hR hε hγ
    · exact section5_a01_dim_one R ε γ hR hε hγ
  · exact section5_a01_two_le_of_gt811 hGT811 d hd R ε γ hR hε hγ

end PaperFormalization.Internal

end
