module

public import PaperFormalization.Internal.Section5UHFacePath
public import PaperFormalization.Internal.Section5UHContactChart
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Lemma 5.5, face step: chart paths below a graph

`section5_uh_face_cpt c R q y τ = c + Rᵀ (y, q y - τ)` is the point at depth `τ` below the graph of `q` in
the chart `(c, R)`. Two such points are joined by the path that interpolates `y` and `τ` linearly; its speed
is at most `(1 + L) ‖y₂ - y₁‖ + |τ₂ - τ₁|` when `‖Dq‖ ≤ L`, so the path estimate applies. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

variable {n : ℕ}

/-- The chart point at depth `τ` below the graph of `q`. -/
noncomputable def section5_uh_face_cpt (c : EuclideanSpace ℝ (Fin n))
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) (τ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  c + R.symm (WithLp.toLp 2 (y, q y - τ))

/-- Derivative of the interpolating chart path. -/
theorem section5_uh_face_cpt_hasDerivAt (c : EuclideanSpace ℝ (Fin n))
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1))) (τ₁ τ₂ t : ℝ)
    (hq : DifferentiableAt ℝ q (y₁ + t • (y₂ - y₁))) :
    HasDerivAt (fun s : ℝ => section5_uh_face_cpt c R q (y₁ + s • (y₂ - y₁)) (τ₁ + s * (τ₂ - τ₁)))
      (R.symm (WithLp.toLp 2 (y₂ - y₁, fderiv ℝ q (y₁ + t • (y₂ - y₁)) (y₂ - y₁) - (τ₂ - τ₁)))) t := by
  let Ψ : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.toContinuousLinearMap
  have hy : HasDerivAt (fun s : ℝ => y₁ + s • (y₂ - y₁)) (y₂ - y₁) t := by
    simpa using ((hasDerivAt_id t).smul_const (y₂ - y₁)).const_add y₁
  have hτ : HasDerivAt (fun s : ℝ => τ₁ + s * (τ₂ - τ₁)) (τ₂ - τ₁) t := by
    simpa using ((hasDerivAt_id t).mul_const (τ₂ - τ₁)).const_add τ₁
  have hqy := hq.hasFDerivAt.comp_hasDerivAt t hy
  have hpair := hy.prodMk (hqy.sub hτ)
  exact (Ψ.hasFDerivAt.comp_hasDerivAt t hpair).const_add c

/-- The chart estimate: two points below the graph, joined inside `W`. -/
theorem section5_uh_face_chart_estimate (c : EuclideanSpace ℝ (Fin n))
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {r L τ₀ : ℝ} (hL : 0 ≤ L)
    (hq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, DifferentiableAt ℝ q y)
    (hqL : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, ‖fderiv ℝ q y‖ ≤ L)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {W G : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ≥0} {K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hv : ∀ x ∈ W, DifferentiableAt ℝ v x) (hgrad : ∀ x ∈ W, x ∉ G → ‖fderiv ℝ v x‖ ≤ K₁)
    (hhol : ∀ x ∈ W, x ∈ G → ∀ y ∈ W, y ∈ G → |v x - v y| ≤ K₂ * ‖x - y‖ ^ (β : ℝ))
    (hGc : IsClosed G)
    (hW : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, ∀ τ ∈ Set.Ioo 0 τ₀,
      section5_uh_face_cpt c R q y τ ∈ W)
    {y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1))} (hy₁ : y₁ ∈ Metric.ball 0 r) (hy₂ : y₂ ∈ Metric.ball 0 r)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Set.Ioo 0 τ₀) (hτ₂ : τ₂ ∈ Set.Ioo 0 τ₀) :
    |v (section5_uh_face_cpt c R q y₂ τ₂) - v (section5_uh_face_cpt c R q y₁ τ₁)| ≤
      2 * K₁ * ((1 + L) * ‖y₂ - y₁‖ + |τ₂ - τ₁|) +
        K₂ * ((1 + L) * ‖y₂ - y₁‖ + |τ₂ - τ₁|) ^ (β : ℝ) := by
  have hyt : ∀ t ∈ Set.Icc (0 : ℝ) 1, y₁ + t • (y₂ - y₁) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r :=
    fun t ht => (convex_ball 0 r).add_smul_sub_mem hy₁ hy₂ ht
  have hτt : ∀ t ∈ Set.Icc (0 : ℝ) 1, τ₁ + t * (τ₂ - τ₁) ∈ Set.Ioo 0 τ₀ := fun t ht => by
    have := (convex_Ioo (0 : ℝ) τ₀).add_smul_sub_mem hτ₁ hτ₂ ht
    simpa [smul_eq_mul] using this
  have hℓ : 0 ≤ (1 + L) * ‖y₂ - y₁‖ + |τ₂ - τ₁| := by positivity
  have h := section5_uh_face_path_estimate (β := β) hK₁ hK₂ hℓ hv hgrad hhol hGc
    (p := fun s : ℝ => section5_uh_face_cpt c R q (y₁ + s • (y₂ - y₁)) (τ₁ + s * (τ₂ - τ₁)))
    (fun t ht => section5_uh_face_cpt_hasDerivAt c R y₁ y₂ τ₁ τ₂ t (hq _ (hyt t ht)))
    (fun t ht => by
      refine (section5F_norm_le R _ _).trans ?_
      have h0 := (fderiv ℝ q (y₁ + t • (y₂ - y₁))).le_opNorm (y₂ - y₁)
      have h1 : |fderiv ℝ q (y₁ + t • (y₂ - y₁)) (y₂ - y₁)| ≤ L * ‖y₂ - y₁‖ := by
        rw [← Real.norm_eq_abs]
        exact h0.trans (mul_le_mul_of_nonneg_right (hqL _ (hyt t ht)) (norm_nonneg _))
      have h2 := abs_sub (fderiv ℝ q (y₁ + t • (y₂ - y₁)) (y₂ - y₁)) (τ₂ - τ₁)
      nlinarith [norm_nonneg (y₂ - y₁)])
    (fun t ht => hW _ (hyt t ht) _ (hτt t ht))
  simpa using h

end PaperFormalization.Internal
