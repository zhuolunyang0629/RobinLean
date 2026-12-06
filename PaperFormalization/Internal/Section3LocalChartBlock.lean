module

public import PaperFormalization.Internal.Section4FlatteningDeterminants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Section 3 local chart: lower block operators

The operators `v ↦ Q⁻¹(v', ℓ v' + μ vₙ)` and `v ↦ Q⁻¹(α v', β vₙ)`, their norms,
differences and determinants. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

open PaperFormalization.Section3

section Block

variable {n : ℕ}

theorem section3LocalChart_norm_toLp_le {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (p : α) (q : β) :
    ‖(WithLp.toLp 2 (p, q) : WithLp 2 (α × β))‖ ≤ ‖p‖ + ‖q‖ := by
  have h1 := norm_nonneg p
  have h2 := norm_nonneg q
  rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_left (by positivity)]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [mul_nonneg h1 h2]

theorem section3LocalChart_chart_norm_le
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (v : Section4FlatteningE n) : ‖(Q v).fst‖ ≤ ‖v‖ ∧ |(Q v).snd| ≤ ‖v‖ := by
  constructor
  · exact (WithLp.norm_fst_le _ (Q v)).trans (Q.norm_map v).le
  · have := (WithLp.norm_snd_le _ (Q v)).trans (Q.norm_map v).le
    simpa only [Real.norm_eq_abs] using this

theorem section3LocalChart_eq_of_chart
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {x y : Section4FlatteningE n} (h1 : (Q x).fst = (Q y).fst)
    (h2 : (Q x).snd = (Q y).snd) : x = y := by
  apply Q.injective
  apply WithLp.ofLp_injective
  exact Prod.ext h1 h2

/-- The operator `v ↦ Q⁻¹(v', ℓ v' + μ vₙ)`, where `(v', vₙ) = Q v`. -/
noncomputable def section3LocalChartBlock
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) (μ : ℝ) :
    Section4FlatteningE n →L[ℝ] Section4FlatteningE n :=
  Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Section4FlatteningE (n - 1)) ℝ).symm.toContinuousLinearMap.comp
      (((WithLp.fstL 2 ℝ (Section4FlatteningE (n - 1)) ℝ).comp
          Q.toContinuousLinearEquiv.toContinuousLinearMap).prod
        (ℓ.comp ((WithLp.fstL 2 ℝ (Section4FlatteningE (n - 1)) ℝ).comp
            Q.toContinuousLinearEquiv.toContinuousLinearMap) +
          μ • (WithLp.sndL 2 ℝ (Section4FlatteningE (n - 1)) ℝ).comp
            Q.toContinuousLinearEquiv.toContinuousLinearMap)))

/-- The operator `v ↦ Q⁻¹(α v', β vₙ)`. -/
noncomputable def section3LocalChartDiag
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (α β : ℝ) : Section4FlatteningE n →L[ℝ] Section4FlatteningE n :=
  Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Section4FlatteningE (n - 1)) ℝ).symm.toContinuousLinearMap.comp
      ((α • (WithLp.fstL 2 ℝ (Section4FlatteningE (n - 1)) ℝ).comp
          Q.toContinuousLinearEquiv.toContinuousLinearMap).prod
        (β • (WithLp.sndL 2 ℝ (Section4FlatteningE (n - 1)) ℝ).comp
            Q.toContinuousLinearEquiv.toContinuousLinearMap)))

theorem section3LocalChartBlock_apply
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) (μ : ℝ) (v : Section4FlatteningE n) :
    Q (section3LocalChartBlock Q ℓ μ v) =
      WithLp.toLp 2 ((Q v).fst, ℓ (Q v).fst + μ * (Q v).snd) := by
  simp [section3LocalChartBlock]

theorem section3LocalChartDiag_apply
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (α β : ℝ) (v : Section4FlatteningE n) :
    Q (section3LocalChartDiag Q α β v) = WithLp.toLp 2 (α • (Q v).fst, β * (Q v).snd) := by
  simp [section3LocalChartDiag]

theorem section3LocalChartBlock_norm_le
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) (μ : ℝ) :
    ‖section3LocalChartBlock Q ℓ μ‖ ≤ 1 + ‖ℓ‖ + |μ| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨hp, hq⟩ := section3LocalChart_chart_norm_le Q v
  have hℓ : ‖ℓ (Q v).fst‖ ≤ ‖ℓ‖ * ‖v‖ :=
    (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  have hμ : ‖μ * (Q v).snd‖ ≤ |μ| * ‖v‖ := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have hsum := norm_add_le (ℓ (Q v).fst) (μ * (Q v).snd)
  have hpair := section3LocalChart_norm_toLp_le (Q v).fst (ℓ (Q v).fst + μ * (Q v).snd)
  calc ‖section3LocalChartBlock Q ℓ μ v‖ = ‖Q (section3LocalChartBlock Q ℓ μ v)‖ :=
        (Q.norm_map _).symm
    _ ≤ ‖(Q v).fst‖ + ‖ℓ (Q v).fst + μ * (Q v).snd‖ := by
        rw [section3LocalChartBlock_apply]; exact hpair
    _ ≤ ‖v‖ + (‖ℓ‖ * ‖v‖ + |μ| * ‖v‖) := by linarith
    _ = (1 + ‖ℓ‖ + |μ|) * ‖v‖ := by ring

theorem section3LocalChartBlock_sub_norm_le
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ ℓ' : Section4FlatteningE (n - 1) →L[ℝ] ℝ) (μ μ' : ℝ) :
    ‖section3LocalChartBlock Q ℓ μ - section3LocalChartBlock Q ℓ' μ'‖ ≤
      ‖ℓ - ℓ'‖ + |μ - μ'| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨hp, hq⟩ := section3LocalChart_chart_norm_le Q v
  have hQ : Q ((section3LocalChartBlock Q ℓ μ - section3LocalChartBlock Q ℓ' μ') v) =
      WithLp.toLp 2 (0, (ℓ - ℓ') (Q v).fst + (μ - μ') * (Q v).snd) := by
    rw [sub_apply, map_sub, section3LocalChartBlock_apply,
      section3LocalChartBlock_apply, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
    congr 2
    simp only [sub_apply]
    ring
  have hℓ : ‖(ℓ - ℓ') (Q v).fst‖ ≤ ‖ℓ - ℓ'‖ * ‖v‖ :=
    ((ℓ - ℓ').le_opNorm _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  have hμ : ‖(μ - μ') * (Q v).snd‖ ≤ |μ - μ'| * ‖v‖ := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have hsum := norm_add_le ((ℓ - ℓ') (Q v).fst) ((μ - μ') * (Q v).snd)
  have hpair := section3LocalChart_norm_toLp_le (0 : Section4FlatteningE (n - 1))
    ((ℓ - ℓ') (Q v).fst + (μ - μ') * (Q v).snd)
  rw [norm_zero, zero_add] at hpair
  calc ‖(section3LocalChartBlock Q ℓ μ - section3LocalChartBlock Q ℓ' μ') v‖
        = ‖Q ((section3LocalChartBlock Q ℓ μ - section3LocalChartBlock Q ℓ' μ') v)‖ :=
        (Q.norm_map _).symm
    _ ≤ ‖(ℓ - ℓ') (Q v).fst + (μ - μ') * (Q v).snd‖ := by rw [hQ]; exact hpair
    _ ≤ ‖ℓ - ℓ'‖ * ‖v‖ + |μ - μ'| * ‖v‖ := by linarith
    _ = (‖ℓ - ℓ'‖ + |μ - μ'|) * ‖v‖ := by ring

theorem section3LocalChartBlock_det
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) (μ : ℝ) :
    LinearMap.det (section3LocalChartBlock Q ℓ μ).toLinearMap = μ := by
  let e : Section4FlatteningE n ≃ₗ[ℝ] Section4FlatteningE (n - 1) × ℝ :=
    Q.toLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toLinearEquiv
  let fst : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] Section4FlatteningE (n - 1) :=
    LinearMap.fst ℝ _ _
  let snd : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ _ _
  let g : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] Section4FlatteningE (n - 1) × ℝ :=
    fst.prod (ℓ.toLinearMap.comp fst + μ • snd)
  have hconj : (e.toLinearMap.comp (section3LocalChartBlock Q ℓ μ).toLinearMap).comp
      e.symm.toLinearMap = g := by
    apply LinearMap.ext
    intro z
    change e (section3LocalChartBlock Q ℓ μ (e.symm z)) = g z
    apply Prod.ext
    · simp [e, g, fst, snd, section3LocalChartBlock]
    · simp [e, g, fst, snd, section3LocalChartBlock]
  calc
    LinearMap.det (section3LocalChartBlock Q ℓ μ).toLinearMap =
        LinearMap.det ((e.toLinearMap.comp
          (section3LocalChartBlock Q ℓ μ).toLinearMap).comp e.symm.toLinearMap) :=
      (LinearMap.det_conj _ e).symm
    _ = LinearMap.det g := by rw [hconj]
    _ = μ := by simpa [g] using section4_det_lower_block ℓ.toLinearMap μ

end Block

end PaperFormalization.Internal
