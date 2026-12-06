module

public import PaperFormalization.Internal.Section7MainDilRobinStatements
public import PaperFormalization.Internal.Section7MainDilRobinConfigGeo
public import PaperFormalization.Internal.Section2BallLipschitz
public import PaperFormalization.Internal.LipschitzBoundaryMeasure

/-! # DIL-A2, composition: `t7_robin_dilation_statement` from the generic dilation of Robin solutions

The `μ`-configuration of Theorem 1.2 dilates to the unit configuration with gap `μ ε`
(`section7_dilrobin_image_outer`, `section7_dilrobin_image_inclusion`); the unit binders are the ball facts
(`section2_ball_has_lipschitz_boundary`) and the dilated binders; the unit datum is `x₁ ∈ L²(∂B₅)` (finite
boundary measure), and `x₁(μ x) = μ x₁`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

/-- The unit datum `x₁` is in `L²(𝓗^{n-1}|∂B₅)`. -/
theorem section7_dilrobin_datum_memLp (n : ℕ) (hn : 2 ≤ n) :
    MemLp (fun y : EuclideanSpace ℝ (Fin n) => y (t7i1 n hn)) 2 (t7SΩ n) := by
  have hfin : IsFiniteMeasure (t7SΩ n) := by
    refine isFiniteMeasure_restrict.mpr ?_
    exact (euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary
      (Ω := t7Ω n) Metric.isBounded_ball (section2_ball_has_lipschitz_boundary 0 5)).ne
  refine MemLp.of_bound (PiLp.continuous_apply 2 _ (t7i1 n hn)).aestronglyMeasurable 5 ?_
  refine ae_restrict_of_forall_mem isClosed_frontier.measurableSet ?_
  intro y hy
  have hy' : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 5 :=
    Metric.closure_ball_subset_closedBall (frontier_subset_closure hy)
  rw [mem_closedBall_zero_iff] at hy'
  exact (PiLp.norm_apply_le y (t7i1 n hn)).trans hy'

/-- The unit datum is the dilated `μ`-datum: `x₁(μ x) = μ x₁(x)` on `∂B_{5/μ}`. -/
theorem section7_dilrobin_datum_rel (n : ℕ) (hn : 2 ≤ n) (μ : ℝ) (hμ : 0 < μ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : (t7Ω n : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => μ • x) '' (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hφ : (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))]
        (fun x => x (t7i1 n hn)))
    (φ' : Lp ℝ 2 (t7SΩ n))
    (hφ' : (φ' : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[t7SΩ n] (fun x => x (t7i1 n hn))) :
    ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))), φ' (μ • x) = μ * φ x := by
  have h := section7_dilrobin_hausdorff_ae_pullback n (n - 1) μ hμ _ hφ'
  rw [section7_dilrobin_preimage_frontier μ hμ _ _ hΩ] at h
  filter_upwards [h, hφ] with x hx hx'
  rw [hx, hx', PiLp.smul_apply, smul_eq_mul]

/-- DIL-A2 composition: the generic dilation of Robin solutions gives `t7_robin_dilation_statement`. -/
theorem section7_t7_robin_dilation_of_generic (hgen : section7_dilrobin_generic_statement) :
    t7_robin_dilation_statement := by
  intro n hn μ hμ k hk γ hγ ε hε _ i₁ iₙ eₙ Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap_value U SΩ φ hφ u hu
  have hΩ' : (t7Ω n : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => μ • x) '' (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    section7_dilrobin_image_outer n μ hμ
  have hD' : ∀ i, (t7D n hn (μ * ε) i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => μ • x) '' (D i : Set (EuclideanSpace ℝ (Fin n))) :=
    fun i => section7_dilrobin_image_inclusion n hn μ hμ ε i
  have hgap' := section7_dilrobin_gap μ hμ ε (fun i => (D i : Set (EuclideanSpace ℝ (Fin n))))
    (fun i => (t7D n hn (μ * ε) i : Set (EuclideanSpace ℝ (Fin n)))) hD' hgap_value
  have hinside' := section7_dilrobin_inside μ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (t7Ω n : Set (EuclideanSpace ℝ (Fin n))) (fun i => (D i : Set (EuclideanSpace ℝ (Fin n))))
    (fun i => (t7D n hn (μ * ε) i : Set (EuclideanSpace ℝ (Fin n)))) hΩ' hD' hD_inside
  have hclear' := section7_dilrobin_clearance μ hμ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (t7Ω n : Set (EuclideanSpace ℝ (Fin n))) (fun i => (D i : Set (EuclideanSpace ℝ (Fin n))))
    (fun i => (t7D n hn (μ * ε) i : Set (EuclideanSpace ℝ (Fin n)))) hΩ' hD' hclearance
  have hε' : 0 < μ * ε := mul_pos hμ hε
  have hγ' : 0 < μ * γ := mul_pos hμ hγ
  have hmem := section7_dilrobin_datum_memLp n hn
  have hrel := section7_dilrobin_datum_rel n hn μ hμ Ω hΩ' φ hφ (hmem.toLp _) hmem.coeFn_toLp
  have hres := hgen n hn μ hμ Ω (t7Ω n) D (t7D n hn (μ * ε)) hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ Metric.isBounded_ball
    (section2_ball_has_lipschitz_boundary 0 5) (fun i => section2_ball_has_lipschitz_boundary _ 1)
    hinside' hclear' ⟨μ * ε, hε', hgap'⟩ hΩ' hD' γ hγ hγ' k hk φ (hmem.toLp _) hrel u hu
  refine ⟨hres.choose, ?_, hres.choose_spec.2⟩
  exact ⟨hγ', hk, hε', Metric.isBounded_ball, section2_ball_has_lipschitz_boundary 0 5,
    fun i => section2_ball_has_lipschitz_boundary _ 1, hinside', hclear', hgap', hmem.toLp _,
    hmem.coeFn_toLp, hres.choose_spec.1⟩

end PaperFormalization.Internal

end
