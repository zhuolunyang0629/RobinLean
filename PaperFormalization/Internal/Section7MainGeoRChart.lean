module

public import PaperFormalization.Internal.Section7MainGeoRCap
public import PaperFormalization.Internal.Section2BallLipschitz
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import PaperFormalization.Frozen.C11Boundary
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Theorem 1.2, ball regularity: `C^{2,σ}` charts of a ball and its `C^{1,1}` boundary

At a point `x` of the sphere `‖x − c‖ = ρ`, a frame `Q` (an orthonormal frame followed by a reflection) with
`Q (x − c) = (0, −ρ)` exhibits `B(c, ρ)` in the cylinder `‖y‖ < ρ/2`, `|z| < ρ/2` around `x` as the strict
epigraph of the lower cap `ρ − √(ρ² − ‖y‖²)`, which has finite `C^{2,σ}` norm on `B(0, ρ/2)`. Charts with finite
`C^{2,σ}` norm have Lipschitz derivatives, so they also give a `C^{1,1}` boundary. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- A frame sending the boundary point `x` of `B(c, ρ)` to `(0, −ρ)` relative to the centre. -/
theorem section7_geoR_frame {n : ℕ} (hn : 1 ≤ n) {c x : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hx : dist x c = ρ) :
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      Q (x - c) = WithLp.toLp 2 (0, -ρ) := by
  obtain ⟨Q₀⟩ := section2_ball_coordinates_exist hn
  set v : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := WithLp.toLp 2 (0, -ρ) with hv_def
  have hvn : ‖v‖ = ρ := by
    have h2 : ‖v‖ ^ 2 = ρ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [v]
    exact (sq_eq_sq₀ (norm_nonneg _) hρ).mp h2
  have hv : ‖Q₀ (x - c)‖ = ‖v‖ := by rw [Q₀.norm_map, ← dist_eq_norm, hx, hvn]
  exact ⟨Q₀.trans (Submodule.reflection (ℝ ∙ (Q₀ (x - c) - v))ᗮ), Submodule.reflection_sub hv⟩

/-- In such a frame, below height `ρ` the ball is the strict epigraph of the lower cap. -/
theorem section7_geoR_ball_iff {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (hQ : Q (x - c) = WithLp.toLp 2 (0, -ρ)) (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) (ht : t ≤ ρ) :
    x + Q.symm (WithLp.toLp 2 (y, t)) ∈ Metric.ball c ρ ↔ ρ - Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2) < t := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm : ‖x + Q.symm (WithLp.toLp 2 (y, t)) - c‖ ^ 2 = ‖y‖ ^ 2 + (t - ρ) ^ 2 := by
    have h1 : x + Q.symm (WithLp.toLp 2 (y, t)) - c =
        Q.symm (WithLp.toLp 2 (y, t) + WithLp.toLp 2 (0, -ρ)) := by
      rw [map_add, ← hQ, LinearIsometryEquiv.symm_apply_apply]
      abel
    rw [h1, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd, add_zero,
      Real.norm_eq_abs, sq_abs]
    ring
  have hst : 0 ≤ ρ - t := by linarith
  rw [← sq_lt_sq₀ (norm_nonneg _) hρ.le, hnorm]
  constructor
  · intro h
    have h2 : (ρ - t) ^ 2 < ρ ^ 2 - ‖y‖ ^ 2 := by nlinarith
    have := (Real.lt_sqrt hst).mpr h2
    linarith
  · intro h
    have h2 : ρ - t < Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2) := by linarith
    have := (Real.lt_sqrt hst).mp h2
    nlinarith

/-- A `C^{2,σ}` graph chart of `B(c, ρ)` at each of its boundary points (radius `ρ/2`, the lower cap). -/
theorem section7_geoR_chart {n : ℕ} (hn : 1 ≤ n) {σ : ℝ≥0} (hσ : σ ≤ 1)
    (c : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ frontier (Metric.ball c ρ)) :
    ∃ r : ℝ, 0 < r ∧
      ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ Metric.ball c ρ ↔ q.val y < z) := by
  have hdist : dist x c = ρ := Metric.frontier_ball_subset_sphere hx
  obtain ⟨Q, hQ⟩ := section7_geoR_frame hn hρ.le hdist
  have hcap := section7_geoR_cap_contDiffOn (d := n - 1) hρ
  let q : Section4.section4C2Graph (n - 1) (ρ / 2) :=
    ⟨fun y => ρ - Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2),
      (hcap.of_le (by norm_num)).mono (Metric.ball_subset_ball (by linarith))⟩
  refine ⟨ρ / 2, by positivity, Q, q, ?_,
    section7_geoR_c2HolderNorm_lt_top (by linarith) hσ hcap q (fun y _ => rfl), ?_⟩
  · simp [q, Real.sqrt_sq hρ.le]
  · intro y z _ hz
    exact section7_geoR_ball_iff Q hQ hρ y z (by linarith [(abs_lt.mp hz).2])

/-- `C^{2,σ}` graph charts at every boundary point give a `C^{1,1}` boundary. -/
theorem section7_geoR_c11_of_charts {d : ℕ} (σ : ℝ≥0)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hch : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∃ r : ℝ, 0 < r ∧
      ∃ Qx : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (d - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (d - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (d - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) ↔ q.val y < z)) :
    Geometry.has_c11_boundary Ω := by
  intro x hx
  obtain ⟨r, hr, Qx, q, h0, hnorm, hiff⟩ := hch x hx
  have hsup : Section3.section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) r)
      (fderiv ℝ (fderiv ℝ q.val)) < ⊤ := by
    unfold Section4.section4C2HolderNorm at hnorm
    exact (ENNReal.add_lt_top.1 (ENNReal.add_lt_top.1 hnorm).1).2
  obtain ⟨K, hK⟩ := section5_sup_bound_of_lt_top _ _ hsup
  have hd : DifferentiableOn ℝ (fderiv ℝ q.val) (Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) r) :=
    (q.2.fderiv_of_isOpen (m := 1) Metric.isOpen_ball (by norm_num)).differentiableOn one_ne_zero
  have hL : LipschitzOnWith K (fderiv ℝ q.val) (Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) r) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => hd.differentiableAt (Metric.isOpen_ball.mem_nhds hy)) hK (convex_ball _ _)
  exact ⟨r, hr, Qx, q.val, h0, q.2.of_le (by norm_num), K, hL, hiff⟩

end PaperFormalization.Internal

end
