module

public import PaperFormalization.Internal.Section7MainGeoRCap
public import PaperFormalization.Frozen.Section4C2HolderNorm

/-! # Geometry of the unit configuration: ball-local norms of the graphs

`section4C2HolderNorm` and the `C^{1,1}` sum of `section3_graph_geometry` depend only on the values on `B(0, R₀)`,
and are finite for functions `C³` on a larger ball. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

section

/-- The ruled `C^{2,σ}` sum norm of a function on `B(0, R₀)` (the body of `section4C2HolderNorm`). -/
noncomputable def section7_geoC_c2Norm {d : ℕ} (σ : ℝ≥0) (R₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  Section3.section3SupNorm (Metric.ball 0 R₀) f +
  Section3.section3SupNorm (Metric.ball 0 R₀) (fderiv ℝ f) +
  Section3.section3SupNorm (Metric.ball 0 R₀) (fderiv ℝ (fderiv ℝ f)) +
  Section3.section3HolderSeminorm σ (Metric.ball 0 R₀) (fderiv ℝ (fderiv ℝ f))

/-- The ruled `C^{1,1}` sum norm of a function on `B(0, R₀)` (a summand of `section3_graph_geometry`). -/
noncomputable def section7_geoC_c11Norm {d : ℕ} (R₀ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  Section3.section3SupNorm (Metric.ball 0 R₀) f +
  Section3.section3SupNorm (Metric.ball 0 R₀) (fderiv ℝ f) +
  Section3.section3HolderSeminorm 1 (Metric.ball 0 R₀) (fderiv ℝ f)

theorem section7_geoC_supNorm_congr {d : ℕ} {F : Type*} [SeminormedAddCommGroup F] {R₀ : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → F} (hfg : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, g y = f y) :
    Section3.section3SupNorm (Metric.ball 0 R₀) g = Section3.section3SupNorm (Metric.ball 0 R₀) f := by
  unfold Section3.section3SupNorm
  exact iSup_congr fun x => by rw [hfg x x.2]

theorem section7_geoC_holder_congr {d : ℕ} {F : Type*} [PseudoEMetricSpace F] {R₀ : ℝ} (β : ℝ≥0)
    {f g : EuclideanSpace ℝ (Fin d) → F} (hfg : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, g y = f y) :
    Section3.section3HolderSeminorm β (Metric.ball 0 R₀) g =
      Section3.section3HolderSeminorm β (Metric.ball 0 R₀) f := by
  unfold Section3.section3HolderSeminorm
  congr 1
  funext x
  exact hfg x x.2

/-- `section4C2HolderNorm` depends only on the values on the ball. -/
theorem section7_geoC_c2HolderNorm_eq {d : ℕ} {R₀ : ℝ} (σ : ℝ≥0) (q : Section4.section4C2Graph d R₀)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, q.val y = f y) :
    Section4.section4C2HolderNorm σ q = section7_geoC_c2Norm σ R₀ f := by
  obtain ⟨hD1, hD2⟩ := section7_geoR_fderiv_congr hq
  unfold Section4.section4C2HolderNorm section7_geoC_c2Norm
  rw [section7_geoC_supNorm_congr hq, section7_geoC_supNorm_congr hD1,
    section7_geoC_supNorm_congr hD2, section7_geoC_holder_congr σ hD2]

/-- The `C^{1,1}` sum norm depends only on the values on the ball. -/
theorem section7_geoC_c11Norm_eq {d : ℕ} {R₀ : ℝ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, g y = f y) :
    section7_geoC_c11Norm R₀ g = section7_geoC_c11Norm R₀ f := by
  obtain ⟨hD1, -⟩ := section7_geoR_fderiv_congr hq
  unfold section7_geoC_c11Norm
  rw [section7_geoC_supNorm_congr hq, section7_geoC_supNorm_congr hD1,
    section7_geoC_holder_congr 1 hD1]

/-- Finite `C^{2,σ}` norm on `B(0, R₀)` of a function `C³` on `B(0, ρ)`, `R₀ < ρ`. -/
theorem section7_geoC_c2Norm_lt_top {d : ℕ} {ρ R₀ : ℝ} (hR₀ρ : R₀ < ρ) {σ : ℝ≥0} (hσ : σ ≤ 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 3 f (Metric.ball 0 ρ)) :
    section7_geoC_c2Norm σ R₀ f < ⊤ := by
  have hle : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ ⊆ Metric.ball 0 ρ :=
    Metric.ball_subset_ball hR₀ρ.le
  let q : Section4.section4C2Graph d R₀ := ⟨f, (hf.of_le (by norm_num)).mono hle⟩
  rw [← section7_geoC_c2HolderNorm_eq σ q (fun _ _ => rfl)]
  exact section7_geoR_c2HolderNorm_lt_top hR₀ρ hσ hf q (fun _ _ => rfl)

/-- Finite `C^{1,1}` norm on `B(0, R₀)` of a function `C³` on `B(0, ρ)`, `R₀ < ρ`. -/
theorem section7_geoC_c11Norm_lt_top {d : ℕ} {ρ R₀ : ℝ} (hR₀ρ : R₀ < ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 3 f (Metric.ball 0 ρ)) :
    section7_geoC_c11Norm R₀ f < ⊤ := by
  have h2 := section7_geoC_c2Norm_lt_top (σ := 1) hR₀ρ le_rfl hf
  unfold section7_geoC_c2Norm at h2
  have hAB := (ENNReal.add_lt_top.1 (ENNReal.add_lt_top.1 (ENNReal.add_lt_top.1 h2).1).1)
  have hf1 : ContDiffOn ℝ 2 (fun y => fderiv ℝ f y) (Metric.ball 0 ρ) :=
    hf.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  unfold section7_geoC_c11Norm
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 hAB, ?_⟩
  exact (section7_geoR_memHolder_of_contDiffOn hR₀ρ le_rfl (hf1.of_le (by norm_num))).eHolderNorm_lt_top

end

end PaperFormalization.Internal

end
