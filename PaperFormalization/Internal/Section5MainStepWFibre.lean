module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Internal.Section4FlatteningAnchor
public import PaperFormalization.Internal.Section5UHReducedTransport
public import PaperFormalization.Internal.Section5UHReducedComponents

/-! # Theorems 1.1 / 1.5, weighted reduction step: fibre facts for a gradient bound `|∇V| ≤ K q^{-s}`

The fibre lemma `section5_rd_fibre_facts` with the exponent `-1/2` replaced by a general `-s`:
on almost every fibre of the flattened cylinder over `ball 0 (R/2)` the flattened function agrees
with `V ∘ X`, is bounded by `K`, and the two components of the weak gradient `DV` (identified with
`(DX)ᵀ ∇V(X)` by uniqueness of weak gradients, `section5_rd_DV_ae`) obey the chart bounds. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Sobolev

namespace PaperFormalization.Internal

theorem section5_stepw_fibre_facts {n : ℕ} {ε R c₁ c₂ K s : ℝ}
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
    (hVu : V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (hVbd : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ K)
    (hgrad : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s))
    (DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hDV : Sobolev.has_weak_gradient_on Y (fun y => u.val.fst (section4FlatteningAnchorX ε h a Q y)) DV) :
    ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)),
      ‖t‖ < R / 2 → ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)),
        u.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z)))) =
          V (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z)))) ∧
        |u.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))))| ≤ K ∧
        |(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd| ≤
          (|ε + (h 0).val t - (h 1).val t| / (2 * ε)) *
            (K * (ε + ‖t‖ ^ 2) ^ (-s)) ∧
        ‖(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst‖ ≤
          (1 + ‖fderiv ℝ (h 0).val t‖ + 2 * ‖fderiv ℝ (h 1).val t‖) *
            (K * (ε + ‖t‖ ^ 2) ^ (-s)) := by
  obtain ⟨huV, hDVae⟩ := section5_rd_DV_ae hn hε hR hc₁ hc₂ h hgeom a Q W Y hW hY u V hV hVu DV hDV
  have hae : ∀ᵐ y ∂(volume.restrict {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}),
      (u.val.fst (section4FlatteningAnchorX ε h a Q y) = V (section4FlatteningAnchorX ε h a Q y)) ∧
      DV y = ContinuousLinearMap.adjoint (fderiv ℝ (section4FlatteningAnchorX ε h a Q) y)
        (gradient V (section4FlatteningAnchorX ε h a Q y)) := by
    have hY' : (Y : Set (EuclideanSpace ℝ (Fin n))) =
        {y | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε} := hY
    rw [← hY']
    filter_upwards [huV, hDVae] with y h1 h2 using ⟨h1, h2⟩
  have hfib := section5_rd_ae_fibres Q R ε _ hae
  filter_upwards [hfib] with t ht htR
  filter_upwards [ht, ae_restrict_mem measurableSet_Ioo] with z hz hzI
  obtain ⟨hz1, hz2⟩ := hz
  have hQ1 : (Q (Q.symm (WithLp.toLp 2 (t, z)))).fst = t := by simp
  have hQ2 : (Q (Q.symm (WithLp.toLp 2 (t, z)))).snd = z := by simp
  have hyR : ‖(Q (Q.symm (WithLp.toLp 2 (t, z)))).fst‖ < R / 2 ∧
      |(Q (Q.symm (WithLp.toLp 2 (t, z)))).snd| < ε := by
    rw [hQ1, hQ2]; exact ⟨htR, abs_lt.2 ⟨by linarith [hzI.1], hzI.2⟩⟩
  have hyY : ‖(Q (Q.symm (WithLp.toLp 2 (t, z)))).fst‖ < R ∧
      |(Q (Q.symm (WithLp.toLp 2 (t, z)))).snd| < ε :=
    ⟨by linarith [hyR.1], hyR.2⟩
  obtain ⟨hmem, hfst⟩ := section5_rd_X_mem_gap hn hε hR hc₁ hc₂ h hgeom a Q _ hyR
  have hXW : section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))) ∈ (W : Set _) := by
    rw [hW]
    exact section4FlatteningAnchor_map_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q hyY
  have hgr := hgrad _ hmem
  rw [hfst, hQ1] at hgr
  have hnorm : ‖gradient V (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))))‖ ≤
      K * (ε + ‖t‖ ^ 2) ^ (-s) := by
    simpa [gradient] using hgr
  obtain ⟨hs, hf⟩ := section5_rd_comp_bounds hε hc₁ h hgeom a Q _ hyY
    (gradient V (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z)))))
  rw [hQ1] at hs hf
  rw [hz2]
  refine ⟨hz1, ?_, ?_, ?_⟩
  · rw [hz1]; exact hVbd _ hXW
  · exact hs.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  · exact hf.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))

end PaperFormalization.Internal

end
