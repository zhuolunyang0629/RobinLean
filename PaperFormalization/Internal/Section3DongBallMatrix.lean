module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Coordinates for the ball form of Dong 2.7

Section 3 Dong ball transport, helper: the vertical split `𝔼 (d + 1) ≃ WithLp 2 (𝔼 d × ℝ)` (last coordinate
vertical) and entry matrices `(α, j) ↦ (L e_j)_α` of operators, with the bounds used to feed
Dong's entrywise hypotheses. -/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal NNReal

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)

/-! ## The vertical split `𝔼 (d + 1) ≃ WithLp 2 (𝔼 d × ℝ)` (last coordinate vertical) -/

/-- The norm-preserving split `v ↦ ((v i.castSucc)_i, v (Fin.last d))`. -/
noncomputable def section3DongBallSplitLI (d : ℕ) : 𝔼 (d + 1) →ₗᵢ[ℝ] WithLp 2 (𝔼 d × ℝ) where
  toFun v := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin d => v i.castSucc), v (Fin.last d))
  map_add' v w := by
    apply (WithLp.ofLp_injective 2)
    simp only [PiLp.add_apply, WithLp.ofLp_add, Prod.mk_add_mk]
    congr 1
  map_smul' c v := by
    apply (WithLp.ofLp_injective 2)
    simp only [PiLp.smul_apply, WithLp.ofLp_smul, RingHom.id_apply,
      Prod.smul_mk, smul_eq_mul]
    congr 1
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp

theorem section3DongBallSplit_finrank (d : ℕ) :
    Module.finrank ℝ (𝔼 (d + 1)) = Module.finrank ℝ (WithLp 2 (𝔼 d × ℝ)) := by
  rw [(WithLp.linearEquiv 2 ℝ (𝔼 d × ℝ)).finrank_eq]
  simp

/-- The vertical split as a linear isometry equivalence. -/
noncomputable def section3DongBallSplit (d : ℕ) : 𝔼 (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (𝔼 d × ℝ) :=
  (section3DongBallSplitLI d).toLinearIsometryEquiv (section3DongBallSplit_finrank d)

theorem section3DongBallSplit_fst (d : ℕ) (v : 𝔼 (d + 1)) :
    (section3DongBallSplit d v).fst = WithLp.toLp 2 (fun i : Fin d => v i.castSucc) := rfl

theorem section3DongBallSplit_snd (d : ℕ) (v : 𝔼 (d + 1)) :
    (section3DongBallSplit d v).snd = v (Fin.last d) := rfl

/-! ## Entry matrices of operators -/

/-- The entry matrix `(α, j) ↦ (L e_j)_α` of an operator on `𝔼 m`. -/
noncomputable def section3DongBallMatrix {m : ℕ} (L : 𝔼 m →L[ℝ] 𝔼 m) :
    EuclideanSpace ℝ (Fin m × Fin m) :=
  WithLp.toLp 2 (fun p : Fin m × Fin m => L (EuclideanSpace.single p.2 1) p.1)

theorem section3DongBallMatrix_apply {m : ℕ} (L : 𝔼 m →L[ℝ] 𝔼 m) (p : Fin m × Fin m) :
    section3DongBallMatrix L p = L (EuclideanSpace.single p.2 1) p.1 := rfl

theorem section3DongBallMatrix_mulVec {m : ℕ} (L : 𝔼 m →L[ℝ] 𝔼 m) (v : 𝔼 m) :
    (WithLp.toLp 2 (fun α : Fin m => ∑ j : Fin m, section3DongBallMatrix L (α, j) * v j) : 𝔼 m) =
      L v := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v]
  ext α
  simp [section3DongBallMatrix_apply, map_sum, mul_comm]

theorem section3DongBallMatrix_quadratic {m : ℕ} (L : 𝔼 m →L[ℝ] 𝔼 m) (ξ : 𝔼 m) :
    ∑ α : Fin m, ∑ j : Fin m, section3DongBallMatrix L (α, j) * ξ α * ξ j =
      inner ℝ (L ξ) ξ := by
  rw [← section3DongBallMatrix_mulVec L ξ, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

theorem abs_section3DongBallMatrix_le {m : ℕ} (L : 𝔼 m →L[ℝ] 𝔼 m) (p : Fin m × Fin m) :
    |section3DongBallMatrix L p| ≤ ‖L‖ := by
  rw [section3DongBallMatrix_apply, ← Real.norm_eq_abs]
  calc ‖L (EuclideanSpace.single p.2 1) p.1‖ ≤ ‖L (EuclideanSpace.single p.2 (1 : ℝ))‖ :=
        PiLp.norm_apply_le _ _
    _ ≤ ‖L‖ * ‖EuclideanSpace.single p.2 (1 : ℝ)‖ := L.le_opNorm _
    _ = ‖L‖ := by simp

theorem norm_section3DongBallMatrix_le {m : ℕ} (L : 𝔼 m →L[ℝ] 𝔼 m) :
    ‖section3DongBallMatrix L‖ ≤ m * ‖L‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ p : Fin m × Fin m, ‖section3DongBallMatrix L p‖ ^ 2
      ≤ ∑ _p : Fin m × Fin m, ‖L‖ ^ 2 := by
        gcongr with p
        rw [Real.norm_eq_abs]
        exact abs_section3DongBallMatrix_le L p
    _ = (m * ‖L‖) ^ 2 := by
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        ring

/-! ## Conjugated entry matrices -/

/-- `L ↦ entries of T⁻¹ ∘ L ∘ T`, as a linear map. -/
noncomputable def section3DongBallConjMatrix {m : ℕ} (T : 𝔼 m ≃ₗᵢ[ℝ] 𝔼 m) :
    (𝔼 m →L[ℝ] 𝔼 m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin m) where
  toFun L := section3DongBallMatrix
    ((T.symm.toContinuousLinearEquiv : 𝔼 m →L[ℝ] 𝔼 m) ∘L L ∘L
      (T.toContinuousLinearEquiv : 𝔼 m →L[ℝ] 𝔼 m))
  map_add' L L' := by
    ext p
    simp [section3DongBallMatrix_apply]
  map_smul' c L := by
    ext p
    simp [section3DongBallMatrix_apply]

theorem section3DongBallConjMatrix_continuous {m : ℕ} (T : 𝔼 m ≃ₗᵢ[ℝ] 𝔼 m) :
    Continuous (section3DongBallConjMatrix T) :=
  (section3DongBallConjMatrix T).continuous_of_finiteDimensional

theorem section3DongBallConj_norm_le {m : ℕ} (T : 𝔼 m ≃ₗᵢ[ℝ] 𝔼 m) (L : 𝔼 m →L[ℝ] 𝔼 m) :
    ‖(T.symm.toContinuousLinearEquiv : 𝔼 m →L[ℝ] 𝔼 m) ∘L L ∘L
      (T.toContinuousLinearEquiv : 𝔼 m →L[ℝ] 𝔼 m)‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa using L.le_opNorm (T v)

theorem section3DongBallConjMatrix_mulVec {m : ℕ} (T : 𝔼 m ≃ₗᵢ[ℝ] 𝔼 m) (L : 𝔼 m →L[ℝ] 𝔼 m)
    (v : 𝔼 m) :
    (WithLp.toLp 2 (fun α : Fin m => ∑ j : Fin m, section3DongBallConjMatrix T L (α, j) * v j) :
      𝔼 m) = T.symm (L (T v)) :=
  section3DongBallMatrix_mulVec _ v

theorem section3DongBallConjMatrix_quadratic {m : ℕ} (T : 𝔼 m ≃ₗᵢ[ℝ] 𝔼 m)
    (L : 𝔼 m →L[ℝ] 𝔼 m) (ξ : 𝔼 m) :
    ∑ α : Fin m, ∑ j : Fin m, section3DongBallConjMatrix T L (α, j) * ξ α * ξ j =
      inner ℝ (L (T ξ)) (T ξ) := by
  change ∑ α : Fin m, ∑ j : Fin m, section3DongBallMatrix _ (α, j) * ξ α * ξ j = _
  rw [section3DongBallMatrix_quadratic]
  simp [LinearIsometryEquiv.inner_map_eq_flip]

theorem abs_section3DongBallConjMatrix_le {m : ℕ} (T : 𝔼 m ≃ₗᵢ[ℝ] 𝔼 m) (L : 𝔼 m →L[ℝ] 𝔼 m)
    (p : Fin m × Fin m) : |section3DongBallConjMatrix T L p| ≤ ‖L‖ :=
  (abs_section3DongBallMatrix_le _ p).trans (section3DongBallConj_norm_le T L)

theorem norm_section3DongBallConjMatrix_sub_le {m : ℕ} (T : 𝔼 m ≃ₗᵢ[ℝ] 𝔼 m)
    (L L' : 𝔼 m →L[ℝ] 𝔼 m) :
    ‖section3DongBallConjMatrix T L - section3DongBallConjMatrix T L'‖ ≤ m * ‖L - L'‖ := by
  rw [← map_sub]
  exact (norm_section3DongBallMatrix_le _).trans
    (mul_le_mul_of_nonneg_left (section3DongBallConj_norm_le T _) (Nat.cast_nonneg m))

theorem section3DongBallConjMatrix_dong_bounds {m : ℕ} (T : 𝔼 m ≃ₗᵢ[ℝ] 𝔼 m)
    (L : 𝔼 m →L[ℝ] 𝔼 m) {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) (hLK : ‖L‖ ≤ K)
    (hLell : ∀ v, ν * ‖v‖ ^ 2 ≤ inner ℝ (L v) v) :
    (∀ α j : Fin m, |section3DongBallConjMatrix T L (α, j)| ≤ (min ν K⁻¹)⁻¹ ∧
        |section3DongBallConjMatrix T L (α, j)| ≤ K) ∧
      ∀ ξ : 𝔼 m, min ν K⁻¹ * ‖ξ‖ ^ 2 ≤
        ∑ α : Fin m, ∑ j : Fin m, section3DongBallConjMatrix T L (α, j) * ξ α * ξ j := by
  have hKle : K ≤ (min ν K⁻¹)⁻¹ := by
    have h := inv_anti₀ (lt_min hν (inv_pos.mpr hK)) (min_le_right ν K⁻¹)
    rwa [inv_inv] at h
  refine ⟨fun α j => ?_, fun ξ => ?_⟩
  · have h1 := (abs_section3DongBallConjMatrix_le T L (α, j)).trans hLK
    exact ⟨h1.trans hKle, h1⟩
  · rw [section3DongBallConjMatrix_quadratic]
    have h2 := hLell (T ξ)
    rw [LinearIsometryEquiv.norm_map] at h2
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) h2

theorem section3DongBall_abs_smul_symm_apply_le {m : ℕ} (T : 𝔼 m ≃ₗᵢ[ℝ] 𝔼 m) {ρ K : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (v : 𝔼 m) (hv : ‖v‖ ≤ K) (α : Fin m) :
    |(ρ • T.symm v) α| ≤ K := by
  rw [← Real.norm_eq_abs]
  calc ‖(ρ • T.symm v) α‖ ≤ ‖ρ • T.symm v‖ := PiLp.norm_apply_le _ _
    _ = ρ * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, LinearIsometryEquiv.norm_map]
    _ ≤ 1 * K := mul_le_mul hρ1 hv (norm_nonneg _) zero_le_one
    _ = K := one_mul K

theorem section3_dong_ball_sum_mul_eq_inner {m : ℕ} (v v' : 𝔼 m) :
    ∑ α : Fin m, v α * v' α = inner ℝ v v' := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

end PaperFormalization.Internal

end
