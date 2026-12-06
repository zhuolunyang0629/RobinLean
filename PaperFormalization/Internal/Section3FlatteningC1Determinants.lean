module

public import PaperFormalization.Internal.Section4FlatteningDeterminants
public import PaperFormalization.Internal.Section3FlatteningC1DerivativeInverse
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
@[expose] public section

open scoped Topology

namespace PaperFormalization.Internal

theorem section3C1FlatteningMap_det {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (h₀C1 : ContDiffOn ℝ 1 h₀ (Metric.ball 0 R))
    (h₁C1 : ContDiffOn ℝ 1 h₁ (Metric.ball 0 R))
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {y : Section4FlatteningE n} (hy : y ∈ section4FlatteningY Q ε R) :
    LinearMap.det (fderiv ℝ (section4FlatteningMap ε h₀ h₁ a Q) y).toLinearMap =
      section4FlatteningDelta ε h₀ h₁ (Q y).fst / (2 * ε) := by
  have hderiv := section3C1FlatteningMap_fderiv hε hc₁ h₀ h₁ h₀C1 h₁C1
    hgeom a Q hy
  rw [hderiv]
  let t := (Q y).fst
  let d := section4FlatteningDelta ε h₀ h₁ t
  let r := ((Q y).snd + ε) / (2 * ε)
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let e : Section4FlatteningE n ≃ₗ[ℝ] Section4FlatteningE (n - 1) × ℝ :=
    Q.toLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toLinearEquiv
  let D₀ := (fderiv ℝ h₀ t).toLinearMap
  let D₁ := (fderiv ℝ h₁ t).toLinearMap
  let u : Section4FlatteningE (n - 1) →ₗ[ℝ] ℝ := D₁ + r • (D₀ - D₁)
  let cRatio := d / (2 * ε)
  let fst : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] Section4FlatteningE (n - 1) :=
    LinearMap.fst ℝ _ _
  let snd : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ _ _
  let g : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] Section4FlatteningE (n - 1) × ℝ :=
    fst.prod (u.comp fst + cRatio • snd)
  have hconj : (e.toLinearMap.comp
      (section4FlatteningMapDerivative ε h₀ h₁ Q y).toLinearMap).comp
        e.symm.toLinearMap = g := by
    apply LinearMap.ext
    intro z
    change e (section4FlatteningMapDerivative ε h₀ h₁ Q y (e.symm z)) = g z
    apply Prod.ext
    · simp [e, g, fst, snd, section4FlatteningMapDerivative, pL, qL, lp]
    · simp [e, g, fst, snd, section4FlatteningMapDerivative, pL, qL, lp,
        t, d, r, D₀, D₁, u, cRatio]
      simp [div_eq_mul_inv]
      ring
  calc
    LinearMap.det (section4FlatteningMapDerivative ε h₀ h₁ Q y).toLinearMap =
        LinearMap.det ((e.toLinearMap.comp
          (section4FlatteningMapDerivative ε h₀ h₁ Q y).toLinearMap).comp
            e.symm.toLinearMap) :=
          (LinearMap.det_conj _ e).symm
    _ = LinearMap.det g := by rw [hconj]
    _ = d / (2 * ε) := by
      simpa [g, cRatio] using section4_det_lower_block u cRatio
    _ = section4FlatteningDelta ε h₀ h₁ (Q y).fst / (2 * ε) := by rfl

theorem section3C1FlatteningInv_det {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (h₀C1 : ContDiffOn ℝ 1 h₀ (Metric.ball 0 R))
    (h₁C1 : ContDiffOn ℝ 1 h₁ (Metric.ball 0 R))
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {x : Section4FlatteningE n} (hx : x ∈ section4FlatteningW a Q ε R h₀ h₁) :
    LinearMap.det (fderiv ℝ (section4FlatteningInv ε h₀ h₁ a Q) x).toLinearMap =
      2 * ε / section4FlatteningDelta ε h₀ h₁ ((Q (x - a)).fst) := by
  have hderiv := section3C1FlatteningInv_fderiv hε hc₁ h₀ h₁ h₀C1 h₁C1
    hgeom a Q hx
  rw [hderiv]
  let t := (Q (x - a)).fst
  let s := (Q (x - a)).snd
  let d := section4FlatteningDelta ε h₀ h₁ t
  let A := s + ε / 2 - h₁ t
  have hx' := hx
  simp only [section4FlatteningW, PaperFormalization.Section3.section3GapSet,
    section4FlatteningPair_zero, section4FlatteningPair_one, Set.mem_ofPred_eq,
    Set.mem_univ, true_and] at hx'
  rcases hx' with ⟨ht, _, _, _⟩
  have htball : t ∈ Metric.ball 0 R := by
    simpa [t, Metric.mem_ball, dist_zero_right] using ht
  have hdne : d ≠ 0 := ne_of_gt
    ((section4FlatteningDelta_lower_bound hε hc₁ h₀ h₁ hgeom htball).2)
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let e : Section4FlatteningE n ≃ₗ[ℝ] Section4FlatteningE (n - 1) × ℝ :=
    Q.toLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toLinearEquiv
  let D₀ := (fderiv ℝ h₀ t).toLinearMap
  let D₁ := (fderiv ℝ h₁ t).toLinearMap
  let Dδ := D₀ - D₁
  let Di := (ContinuousLinearMap.toSpanSingleton ℝ (-(d ^ 2)⁻¹)).toLinearMap.comp Dδ
  let u : Section4FlatteningE (n - 1) →ₗ[ℝ] ℝ :=
    (2 * ε) • (A • Di - d⁻¹ • D₁)
  let cRatio := 2 * ε * d⁻¹
  let fst : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] Section4FlatteningE (n - 1) :=
    LinearMap.fst ℝ _ _
  let snd : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ _ _
  let g : Section4FlatteningE (n - 1) × ℝ →ₗ[ℝ] Section4FlatteningE (n - 1) × ℝ :=
    fst.prod (u.comp fst + cRatio • snd)
  have hconj : (e.toLinearMap.comp
      (section4FlatteningInvDerivative ε h₀ h₁ a Q x).toLinearMap).comp
        e.symm.toLinearMap = g := by
    apply LinearMap.ext
    intro z
    change e (section4FlatteningInvDerivative ε h₀ h₁ a Q x (e.symm z)) = g z
    apply Prod.ext
    · simp [e, g, fst, snd, section4FlatteningInvDerivative]
    · simp [e, g, fst, snd, section4FlatteningInvDerivative,
        t, s, d, A, D₀, D₁, Dδ, Di, u, cRatio]
      ring
  calc
    LinearMap.det (section4FlatteningInvDerivative ε h₀ h₁ a Q x).toLinearMap =
        LinearMap.det ((e.toLinearMap.comp
          (section4FlatteningInvDerivative ε h₀ h₁ a Q x).toLinearMap).comp
            e.symm.toLinearMap) :=
          (LinearMap.det_conj _ e).symm
    _ = LinearMap.det g := by rw [hconj]
    _ = 2 * ε * d⁻¹ := by
      simpa [g, cRatio] using section4_det_lower_block u cRatio
    _ = 2 * ε / section4FlatteningDelta ε h₀ h₁ (Q (x - a)).fst := by
      change 2 * ε * d⁻¹ = 2 * ε / d
      field_simp [hdne]


end PaperFormalization.Internal
