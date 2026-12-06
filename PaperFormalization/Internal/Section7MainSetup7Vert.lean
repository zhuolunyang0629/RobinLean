module

public import PaperFormalization.Internal.Section5UHReducedTransport
public import PaperFormalization.Internal.Section5UHReducedComponents
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Theorem 1.2, setup step: the vertical fibre bound

On almost every fibre of the flattened cylinder over `ball 0 (3R/8)`, the vertical component of the weak
gradient of `w ∘ X` is `δ/(2ε) ∂ₙV(X)` (`DV = (DX)ᵀ ∇V(X)`, `section5_rd_DV_ae`), hence bounded by
`|δ|/(2ε) · B` when `|∂ₙV| ≤ B` on the gap set of radius `3R/8` (GT 8.11 vertical bound). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- `X(y)` lies in the gap set of radius `r ≤ R` (centre `0`) when `‖(Q y).fst‖ < r`. -/
theorem section7_setup7_X_mem_gap {n : ℕ} {ε R c₁ c₂ r : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hrR : r ≤ R)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (hy : ‖(Q y).fst‖ < r ∧ |(Q y).snd| < ε) :
    section4FlatteningAnchorX ε h a Q y ∈
      Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 r ∧
    (Q (section4FlatteningAnchorX ε h a Q y - a)).fst = (Q y).fst := by
  have hmem : section4FlatteningAnchorX ε h a Q y ∈ section4FlatteningAnchorW a Q ε R h :=
    section4FlatteningAnchor_map_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q
      (show y ∈ section4FlatteningAnchorY Q ε R from ⟨lt_of_lt_of_le hy.1 hrR, hy.2⟩)
  have hfst : (Q (section4FlatteningAnchorX ε h a Q y - a)).fst = (Q y).fst := by
    rw [← section4FlatteningMap_eq_anchorX]
    simp [section4FlatteningMap]
  refine ⟨?_, hfst⟩
  obtain ⟨-, h1, h2, h3, -⟩ := hmem
  refine ⟨trivial, h1, h2, h3, ?_⟩
  rw [hfst, sub_zero]
  exact hy.1

/-- The vertical component of `(DX)ᵀ ∇f(x)` is `δ (2ε)⁻¹ ∂ₙf(x)`. -/
theorem section7_setup7_snd_adjoint {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (hy : ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (Q (ContinuousLinearMap.adjoint (fderiv ℝ (section4FlatteningAnchorX ε h a Q) y)
      (gradient f x))).snd =
      (ε + (h 0).val (Q y).fst - (h 1).val (Q y).fst) * (2 * ε)⁻¹ *
        fderiv ℝ f x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) := by
  rw [section5_rd_snd_adjoint]
  have hv : fderiv ℝ (section4FlatteningAnchorX ε h a Q) y
      (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) =
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))),
        (ε + (h 0).val (Q y).fst - (h 1).val (Q y).fst) * (2 * ε)⁻¹)) := by
    rw [section5_rd_DX_apply hε hc₁ h hgeom a Q y hy]
    simp
  have hs : Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))),
        (ε + (h 0).val (Q y).fst - (h 1).val (Q y).fst) * (2 * ε)⁻¹)) =
      ((ε + (h 0).val (Q y).fst - (h 1).val (Q y).fst) * (2 * ε)⁻¹) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := by
    rw [← LinearIsometryEquiv.map_smul, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero, smul_eq_mul,
      mul_one]
  rw [hv, hs, inner_smul_right, gradient, InnerProductSpace.toDual_symm_apply]

/-- The vertical fibre bound: `|d(t, z)| ≤ |δ(t)|/(2ε) · B` for a.e. `t` with `‖t‖ < 3R/8`, a.e. `z`. -/
theorem section7_setup7_vertical_fibre {n : ℕ} {ε R c₁ c₂ B : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set _) = section4FlatteningAnchorW a Q ε R h)
    (hY : (Y : Set _) = section4FlatteningAnchorY Q ε R)
    (u : ↥(Sobolev.h1_subspace W)) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hV : ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))))
    (hVu : V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (hvert : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (3 * R / 8),
      |fderiv ℝ V x (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))| ≤ B)
    (DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hDV : Sobolev.has_weak_gradient_on Y
      (fun y => u.val.fst (section4FlatteningAnchorX ε h a Q y)) DV) :
    ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)),
      ‖t‖ < 3 * R / 8 → ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)),
        |(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd| ≤
          (|ε + (h 0).val t - (h 1).val t| / (2 * ε)) * B := by
  have hDVae := (section5_rd_DV_ae hn hε hR hc₁ hc₂ h hgeom a Q W Y hW hY u V hV hVu DV hDV).2
  have hY' : (Y : Set (EuclideanSpace ℝ (Fin n))) = {y | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε} := hY
  rw [hY'] at hDVae
  have hfib := section5_rd_ae_fibres Q R ε _ hDVae
  filter_upwards [hfib] with t ht htR
  filter_upwards [ht, ae_restrict_mem measurableSet_Ioo] with z hz hzI
  have hQ1 : (Q (Q.symm (WithLp.toLp 2 (t, z)))).fst = t := by simp
  have hQ2 : (Q (Q.symm (WithLp.toLp 2 (t, z)))).snd = z := by simp
  have hyr : ‖(Q (Q.symm (WithLp.toLp 2 (t, z)))).fst‖ < 3 * R / 8 ∧
      |(Q (Q.symm (WithLp.toLp 2 (t, z)))).snd| < ε := by
    rw [hQ1, hQ2]
    exact ⟨htR, abs_lt.2 ⟨by linarith [hzI.1], hzI.2⟩⟩
  have hyY : ‖(Q (Q.symm (WithLp.toLp 2 (t, z)))).fst‖ < R ∧
      |(Q (Q.symm (WithLp.toLp 2 (t, z)))).snd| < ε := ⟨by linarith [hyr.1], hyr.2⟩
  have hmem := (section7_setup7_X_mem_gap hn hε hR hc₁ hc₂ (by linarith) h hgeom a Q _ hyr).1
  have hz' : DV (Q.symm (WithLp.toLp 2 (t, z))) = ContinuousLinearMap.adjoint
      (fderiv ℝ (section4FlatteningAnchorX ε h a Q) (Q.symm (WithLp.toLp 2 (t, z))))
      (gradient V (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))))) := hz
  rw [hz', section7_setup7_snd_adjoint hε hc₁ h hgeom a Q _ hyY, hQ1, abs_mul, abs_mul,
    abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < 2 * ε)), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hvert _ hmem) (by positivity)

end PaperFormalization.Internal

end
