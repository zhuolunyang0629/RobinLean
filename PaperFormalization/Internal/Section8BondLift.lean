module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Section 8 bonding: the lift of a graph to the ambient space

`section8BondLift Q h t = Q⁻¹(t, h t)` with the explicit linear map `section8BondLmap Q` and
elementary norm bounds for its derivative. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- `(x, y) ↦ Q⁻¹ (x, y)` as a continuous linear map. -/
noncomputable def section8BondLmap {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.toContinuousLinearMap

theorem section8BondLmap_apply {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    section8BondLmap Q p = Q.symm (WithLp.toLp 2 p) := rfl

theorem section8BondLmap_norm_le {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    ‖section8BondLmap Q p‖ ≤ ‖p.1‖ + |p.2| := by
  have h1 : ‖(WithLp.toLp 2 p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))‖ =
      √(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [WithLp.prod_norm_eq_of_L2]; rfl
  rw [section8BondLmap_apply, LinearIsometryEquiv.norm_map, h1, Real.sqrt_le_left (by positivity),
    Real.norm_eq_abs]
  nlinarith [norm_nonneg p.1, abs_nonneg p.2, sq_abs p.2]

/-- `t ↦ Q⁻¹ (t, h t)`. -/
noncomputable def section8BondLift {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (t : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin n) :=
  Q.symm (WithLp.toLp 2 (t, h t))

/-- Its derivative operator, given the derivative `δ` of `h`. -/
noncomputable def section8BondLiftD {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (δ : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (section8BondLmap Q).comp ((ContinuousLinearMap.id ℝ _).prod δ)

theorem section8BondLift_eq {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    section8BondLift Q h = fun t => section8BondLmap Q (t, h t) := rfl

theorem section8BondLift_hasFDerivAt {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {δ : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ}
    {t : EuclideanSpace ℝ (Fin (n - 1))} (hh : HasFDerivAt h δ t) :
    HasFDerivAt (section8BondLift Q h) (section8BondLiftD Q δ) t := by
  rw [section8BondLift_eq]
  exact (section8BondLmap Q).hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk hh)

theorem section8BondLift_contDiffOn {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {s : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hh : ContDiffOn ℝ 1 h s) : ContDiffOn ℝ 1 (section8BondLift Q h) s := by
  rw [section8BondLift_eq]
  exact ((section8BondLmap Q).contDiff : ContDiff ℝ 1 (section8BondLmap Q)).comp_contDiffOn
    (contDiffOn_id.prodMk hh)

theorem section8BondLiftD_norm_le {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (δ : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) :
    ‖section8BondLiftD Q δ‖ ≤ 1 + ‖δ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have := section8BondLmap_norm_le Q (v, δ v)
  simp only [section8BondLiftD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  have h2 : |δ v| ≤ ‖δ‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using δ.le_opNorm v
  nlinarith

theorem section8BondLiftD_sub_norm_le {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (δ δ' : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) :
    ‖section8BondLiftD Q δ - section8BondLiftD Q δ'‖ ≤ ‖δ - δ'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have key : (section8BondLiftD Q δ - section8BondLiftD Q δ') v =
      section8BondLmap Q (0, (δ - δ') v) := by
    simp only [section8BondLiftD, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
    rw [← map_sub]
    congr 1
    ext <;> simp
  rw [key]
  have := section8BondLmap_norm_le Q ((0 : EuclideanSpace ℝ (Fin (n - 1))), (δ - δ') v)
  have h2 : |(δ - δ') v| ≤ ‖δ - δ'‖ * ‖v‖ := by
    simpa [Real.norm_eq_abs] using (δ - δ').le_opNorm v
  simp only [norm_zero, zero_add] at this
  linarith

theorem section8BondLift_dist_le {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (t t' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖section8BondLift Q h t - section8BondLift Q h t'‖ ≤ ‖t - t'‖ + |h t - h t'| := by
  have := section8BondLmap_norm_le Q (t - t', h t - h t')
  rw [section8BondLift_eq]
  simpa [← map_sub] using this

end PaperFormalization.Internal

end
