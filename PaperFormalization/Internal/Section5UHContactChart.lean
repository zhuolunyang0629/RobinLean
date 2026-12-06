module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section3GraphGeometry
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Section 5 (Lemma 5.5): chart epigraph function and line estimates -/

set_option autoImplicit false

public section

open Filter
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
section Chart

variable {n : ℕ}

/-- first component of the chart as a continuous linear map. -/
@[expose] noncomputable def section5CFst
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).toContinuousLinearMap.comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap)

/-- second component of the chart as a continuous linear map. -/
@[expose] noncomputable def section5CSnd
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).toContinuousLinearMap.comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap)

theorem section5CFst_apply
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (z : EuclideanSpace ℝ (Fin n)) : section5CFst Q z = (Q z).fst := rfl

theorem section5CSnd_apply
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (z : EuclideanSpace ℝ (Fin n)) : section5CSnd Q z = (Q z).snd := rfl

/-- the defining function of the chart epigraph. -/
@[expose] noncomputable def section5CPhi
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Q z).snd - f (Q z).fst

theorem section5CPhi_hasFDerivAt
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {r₀ : ℝ}
    (hfC : ContDiffOn ℝ 1 f (Metric.ball 0 r₀)) {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖(Q z).fst‖ < r₀) :
    HasFDerivAt (section5CPhi Q f)
      (section5CSnd Q - (fderiv ℝ f (Q z).fst).comp (section5CFst Q)) z := by
  have hf : HasFDerivAt f (fderiv ℝ f (Q z).fst) (section5CFst Q z) := by
    rw [section5CFst_apply]
    exact ((hfC.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hz))).differentiableAt
      (by norm_num)).hasFDerivAt
  exact (section5CSnd Q).hasFDerivAt.sub (hf.comp z (section5CFst Q).hasFDerivAt)

theorem section5CPhi_continuousOn
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {r₀ : ℝ}
    (hfC : ContDiffOn ℝ 1 f (Metric.ball 0 r₀)) :
    ContinuousOn (section5CPhi Q f) {z | ‖(Q z).fst‖ < r₀} := fun z hz =>
  (section5CPhi_hasFDerivAt Q hfC hz).continuousAt.continuousWithinAt

theorem section5C_decomp
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (z : EuclideanSpace ℝ (Fin n)) :
    Q.symm (WithLp.toLp 2 ((Q z).fst, (Q z).snd)) = z := by
  have : WithLp.toLp 2 ((Q z).fst, (Q z).snd) = Q z := rfl
  rw [this]; simp

/-- epigraph description in the chart cylinder. -/
theorem section5C_mem_iff
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {B : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {r₀ : ℝ}
    (hchart : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r₀ → |t| < r₀ →
      ((0 : EuclideanSpace ℝ (Fin n)) + Q.symm (WithLp.toLp 2 (y, t)) ∈ B ↔ f y < t))
    {z : EuclideanSpace ℝ (Fin n)} (h1 : ‖(Q z).fst‖ < r₀) (h2 : |(Q z).snd| < r₀) :
    z ∈ B ↔ 0 < section5CPhi Q f z := by
  have := hchart _ _ h1 h2
  rw [zero_add, section5C_decomp] at this
  rw [this, section5CPhi]
  constructor <;> intro h <;> linarith

/-- a frontier point in the chart cylinder lies on the graph. -/
theorem section5C_frontier_zero
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsOpen B)
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {r₀ : ℝ}
    (hfC : ContDiffOn ℝ 1 f (Metric.ball 0 r₀))
    (hchart : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r₀ → |t| < r₀ →
      ((0 : EuclideanSpace ℝ (Fin n)) + Q.symm (WithLp.toLp 2 (y, t)) ∈ B ↔ f y < t))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier B) (h1 : ‖(Q z).fst‖ < r₀)
    (h2 : |(Q z).snd| < r₀) : section5CPhi Q f z = 0 := by
  rw [frontier, hB.interior_eq] at hz
  have hnot : ¬ (0 < section5CPhi Q f z) := fun h =>
    hz.2 ((section5C_mem_iff Q hchart h1 h2).2 h)
  by_contra hne
  have hlt : section5CPhi Q f z < 0 := lt_of_le_of_ne (not_lt.1 hnot) hne
  have hV : IsOpen {w : EuclideanSpace ℝ (Fin n) | ‖(Q w).fst‖ < r₀} :=
    isOpen_lt (section5CFst Q).continuous.norm continuous_const
  have hN : IsOpen ({w : EuclideanSpace ℝ (Fin n) | ‖(Q w).fst‖ < r₀} ∩
      section5CPhi Q f ⁻¹' Set.Iio 0 ∩ {w | |(Q w).snd| < r₀}) := by
    refine IsOpen.inter ((section5CPhi_continuousOn Q hfC).isOpen_inter_preimage hV isOpen_Iio)
      (isOpen_lt (continuous_abs.comp (section5CSnd Q).continuous) continuous_const)
  obtain ⟨w, ⟨⟨hw1, hw2⟩, hw3⟩, hwB⟩ := mem_closure_iff.1 hz.1 _ hN ⟨⟨h1, hlt⟩, h2⟩
  exact absurd ((section5C_mem_iff Q hchart hw1 hw3).1 hwB) (not_lt.2 (le_of_lt hw2))

end Chart

section Face

variable {n : ℕ}

theorem section5F_norm_le
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    ‖Q.symm (WithLp.toLp 2 (y, t))‖ ≤ ‖y‖ + |t| := by
  rw [LinearIsometryEquiv.norm_map]
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (y, t))
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs] at h
  by_contra hlt
  push_neg at hlt
  nlinarith [norm_nonneg y, abs_nonneg t, norm_nonneg (WithLp.toLp 2 (y, t)), sq_abs t]

theorem section5F_split
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    Q.symm (WithLp.toLp 2 (y, t)) =
      Q.symm (WithLp.toLp 2 (y, 0)) + t • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := by
  have e : WithLp.toLp 2 (y, t) = WithLp.toLp 2 (y, (0 : ℝ)) +
      t • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)) := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_add]; simp
  rw [e, map_add, map_smul]

theorem section5F_norm_horiz
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin (n - 1))) : ‖Q.symm (WithLp.toLp 2 (y, 0))‖ = ‖y‖ := by
  rw [LinearIsometryEquiv.norm_map]; exact WithLp.norm_toLp_fst 2 _ _ y

theorem section5F_norm_vert
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    ‖Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map]
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, norm_one] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))]

theorem section5F_line_mono {ϕ ϕ' : ℝ → ℝ} {r c σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hd : ∀ s ∈ Set.Ioo (-r) r, HasDerivAt ϕ (ϕ' s) s)
    (hb : ∀ s ∈ Set.Ioo (-r) r, c ≤ σ * ϕ' s) :
    ∀ s₁ ∈ Set.Ioo (-r) r, ∀ s₂ ∈ Set.Ioo (-r) r, s₁ ≤ s₂ →
      c * (s₂ - s₁) ≤ σ * (ϕ s₂ - ϕ s₁) := by
  have hψ : ∀ s ∈ Set.Ioo (-r) r, HasDerivAt (fun s => σ * ϕ s) (σ * ϕ' s) s :=
    fun s hs => (hd s hs).const_mul σ
  have := (convex_Ioo (-r) r).mul_sub_le_image_sub_of_le_deriv (f := fun s => σ * ϕ s)
    (fun s hs => (hψ s hs).continuousAt.continuousWithinAt)
    (by rw [interior_Ioo]; exact fun s hs => (hψ s hs).differentiableAt.differentiableWithinAt)
    (C := c) (by rw [interior_Ioo]; intro s hs; rw [(hψ s hs).deriv]; exact hb s hs)
  intro s₁ h₁ s₂ h₂ h12
  have := this s₁ h₁ s₂ h₂ h12
  simpa [mul_sub] using this

end Face

end PaperFormalization.Internal
