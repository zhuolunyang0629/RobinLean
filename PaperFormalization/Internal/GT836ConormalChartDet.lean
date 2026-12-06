module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.Determinant

/-! # Conormal chart: Hadamard bound and Lipschitz bound for the determinant -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_abs_basisDet_le {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v| ≤ ∏ i, ‖v i‖ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
    ⟨finrank_euclideanSpace_fin⟩
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  rw [← o.volumeForm_robust' (EuclideanSpace.basisFun (Fin n) ℝ) v]
  exact o.abs_volumeForm_apply_le v

theorem gt836_chart_det_eq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det f.toLinearMap = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun i => f (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det_comp f.toLinearMap
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det_self, mul_one] at h
  rw [← h]
  congr 1

theorem gt836_chart_abs_det_le {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    |LinearMap.det f.toLinearMap| ≤ ‖f‖ ^ n := by
  rw [gt836_chart_det_eq]
  refine (gt836_chart_abs_basisDet_le _).trans ?_
  calc ∏ i, ‖f (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ≤ ∏ _i : Fin n, ‖f‖ := by
        apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        intro i _
        calc ‖f (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ≤
            ‖f‖ * ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ := f.le_opNorm _
          _ = ‖f‖ := by rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i, mul_one]
    _ = ‖f‖ ^ n := by simp

theorem gt836_chart_abs_det_sub_le {n : ℕ}
    (f g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) {L : ℝ}
    (hf : ‖f‖ ≤ L) (hg : ‖g‖ ≤ L) :
    |LinearMap.det f.toLinearMap - LinearMap.det g.toLinearMap| ≤
      n * L ^ (n - 1) * ‖f - g‖ := by
  rw [gt836_chart_det_eq, gt836_chart_det_eq]
  set B := EuclideanSpace.basisFun (Fin n) ℝ
  have hH : ∀ m : Fin n → EuclideanSpace ℝ (Fin n),
      ‖B.toBasis.det m‖ ≤ 1 * ∏ i, ‖m i‖ := by
    intro m
    rw [one_mul, Real.norm_eq_abs]
    exact gt836_chart_abs_basisDet_le m
  have h := B.toBasis.det.norm_image_sub_le_of_bound zero_le_one hH
    (fun i => f (B i)) (fun i => g (B i))
  have hL : 0 ≤ L := (norm_nonneg f).trans hf
  have hm : ∀ h : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      ‖(fun i => h (B i))‖ ≤ ‖h‖ := by
    intro h
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    calc ‖h (B i)‖ ≤ ‖h‖ * ‖B i‖ := h.le_opNorm _
      _ = ‖h‖ := by rw [B.orthonormal.1 i, mul_one]
  have hd : ‖(fun i => f (B i)) - (fun i => g (B i))‖ ≤ ‖f - g‖ := by
    have : (fun i => f (B i)) - (fun i => g (B i)) = fun i => (f - g) (B i) := by
      funext i
      simp
    rw [this]
    exact hm (f - g)
  have hmax : max ‖(fun i => f (B i))‖ ‖(fun i => g (B i))‖ ≤ L :=
    max_le ((hm f).trans hf) ((hm g).trans hg)
  have hpow : max ‖(fun i => f (B i))‖ ‖(fun i => g (B i))‖ ^ (n - 1) ≤ L ^ (n - 1) :=
    pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax _
  rw [← Real.norm_eq_abs]
  refine h.trans ?_
  rw [one_mul, Fintype.card_fin]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)) hd (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hL _))

theorem gt836_chart_det_lower {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c)
    (hs : ‖(e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ c) :
    1 / c ^ n ≤
      |LinearMap.det (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap| := by
  set f := (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  set g := (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hmul : LinearMap.det f.toLinearMap * LinearMap.det g.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have : f.toLinearMap ∘ₗ g.toLinearMap = LinearMap.id := by
      ext v
      simp [f, g]
    rw [this, LinearMap.det_id]
  have h2 := gt836_chart_abs_det_le g
  have h3 : ‖g‖ ^ n ≤ c ^ n := pow_le_pow_left₀ (norm_nonneg _) hs n
  have habs : |LinearMap.det f.toLinearMap| * |LinearMap.det g.toLinearMap| = 1 := by
    rw [← abs_mul, hmul, abs_one]
  rw [div_le_iff₀ (pow_pos hc n)]
  calc (1 : ℝ) = |LinearMap.det f.toLinearMap| * |LinearMap.det g.toLinearMap| := habs.symm
    _ ≤ |LinearMap.det f.toLinearMap| * c ^ n := by
      gcongr
      exact h2.trans h3

end PaperFormalization.Internal

end
