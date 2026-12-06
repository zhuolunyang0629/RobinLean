module

public import PaperFormalization.Internal.Section3TraceFibreC1Anchor
public import PaperFormalization.Internal.Section4TraceFibreTransport
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.WeakGradientComp
public import PaperFormalization.Internal.WeakGradientCompBound
import Mathlib.Tactic.NormNum

/-!
# C¹ trace fibres: Transport

C¹ port of the anchor-map pullback of H¹ functions (`Section4TraceFibreTransport`); the anchor
map is `section4FlatteningMap ε (h 0) (h 1) a Q` and C² regularity is replaced by the C¹ facts.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal
open PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem exists_section3C1_anchor_map_volume_le_smul {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      h) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (W Y : TopologicalSpace.Opens (Section4FlatteningE n))
    (hW : (W : Set _) = section4FlatteningW a Q ε R (h 0) (h 1))
    (hY : (Y : Set _) = section4FlatteningY Q ε R) :
    ∃ C : ℝ≥0, Measure.map (section4FlatteningMap ε (h 0) (h 1) a Q) (volume.restrict Y) ≤
      (C : ℝ≥0∞) • volume.restrict W := by
  have hmaps : MapsTo (section4FlatteningMap ε (h 0) (h 1) a Q) Y W := by
    rw [hW, hY]
    exact section3C1_anchor_map_mapsTo hn hε hc₁ h hgeom a Q
  have himaps : MapsTo (section4FlatteningInv ε (h 0) (h 1) a Q) W Y := by
    rw [hW, hY]
    exact section3C1_anchor_inv_mapsTo hn hε hc₁ h hgeom a Q
  have hleft : LeftInvOn (section4FlatteningInv ε (h 0) (h 1) a Q)
      (section4FlatteningMap ε (h 0) (h 1) a Q) Y := by
    rw [hY]
    exact section3C1_anchor_leftInvOn hε hc₁ h hgeom a Q
  have hright : RightInvOn (section4FlatteningInv ε (h 0) (h 1) a Q)
      (section4FlatteningMap ε (h 0) (h 1) a Q) W := by
    rw [hW]
    exact section3C1_anchor_rightInvOn hε hc₁ h hgeom a Q
  have hX : ContinuousOn (section4FlatteningMap ε (h 0) (h 1) a Q) Y := by
    rw [hY]
    exact (section3C1_anchor_map_contDiffOn h hgeom a Q).continuousOn
  have hiX : DifferentiableOn ℝ (section4FlatteningInv ε (h 0) (h 1) a Q) W := by
    rw [hW]
    exact (section3C1_anchor_inv_contDiffOn hε hc₁ h hgeom a Q).differentiableOn
      (by norm_num)
  exact (section3C1_anchor_fderiv_norm_bounds hε hR hc₁ hc₂ h hgeom a Q).elim
    fun L hL => exists_map_volume_restrict_le_smul W Y _ _ hmaps himaps hleft hright hX hiX L
      (fun x hx => hL.2 x (hW ▸ hx))

theorem section3C1_anchor_pullback_h1 {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      h) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (W Y : TopologicalSpace.Opens (Section4FlatteningE n))
    (hW : (W : Set _) = section4FlatteningW a Q ε R (h 0) (h 1))
    (hY : (Y : Set _) = section4FlatteningY Q ε R)
    (u : PaperFormalization.Sobolev.h1_subspace W) :
    MemLp (u.val.fst ∘ section4FlatteningMap ε (h 0) (h 1) a Q) 2 (volume.restrict Y) ∧
    MemLp (fun y => (ContinuousLinearMap.adjoint
      (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) y))
        (u.val.snd (section4FlatteningMap ε (h 0) (h 1) a Q y))) 2 (volume.restrict Y) ∧
    PaperFormalization.Sobolev.has_weak_gradient_on Y
      (u.val.fst ∘ section4FlatteningMap ε (h 0) (h 1) a Q)
      (fun y => (ContinuousLinearMap.adjoint
        (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) y))
          (u.val.snd (section4FlatteningMap ε (h 0) (h 1) a Q y))) := by
  have hmaps : MapsTo (section4FlatteningMap ε (h 0) (h 1) a Q) Y W := by
    rw [hW, hY]
    exact section3C1_anchor_map_mapsTo hn hε hc₁ h hgeom a Q
  have himaps : MapsTo (section4FlatteningInv ε (h 0) (h 1) a Q) W Y := by
    rw [hW, hY]
    exact section3C1_anchor_inv_mapsTo hn hε hc₁ h hgeom a Q
  have hleft : LeftInvOn (section4FlatteningInv ε (h 0) (h 1) a Q)
      (section4FlatteningMap ε (h 0) (h 1) a Q) Y := by
    rw [hY]
    exact section3C1_anchor_leftInvOn hε hc₁ h hgeom a Q
  have hright : RightInvOn (section4FlatteningInv ε (h 0) (h 1) a Q)
      (section4FlatteningMap ε (h 0) (h 1) a Q) W := by
    rw [hW]
    exact section3C1_anchor_rightInvOn hε hc₁ h hgeom a Q
  have hX : ContDiffOn ℝ 1 (section4FlatteningMap ε (h 0) (h 1) a Q) Y := by
    rw [hY]
    exact section3C1_anchor_map_contDiffOn h hgeom a Q
  have hiX : ContDiffOn ℝ 1 (section4FlatteningInv ε (h 0) (h 1) a Q) W := by
    rw [hW]
    exact section3C1_anchor_inv_contDiffOn hε hc₁ h hgeom a Q
  exact (section3C1_anchor_fderiv_norm_bounds hε hR hc₁ hc₂ h hgeom a Q).elim
    fun L hL => has_weak_gradient_on_comp_diffeo W Y _ _ hmaps himaps hleft hright hX hiX L
      (fun y hy => hL.1 y (hY ▸ hy)) (fun x hx => hL.2 x (hW ▸ hx))
      u.val.fst u.val.snd (Lp.memLp _) (Lp.memLp _) u.property

theorem section3C1_anchor_pullback_tendsto {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      h) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (W Y : TopologicalSpace.Opens (Section4FlatteningE n))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section4FlatteningW a Q ε R (h 0) (h 1))
    (hY : (Y : Set (EuclideanSpace ℝ (Fin n))) = section4FlatteningY Q ε R)
    (u : PaperFormalization.Sobolev.h1_subspace W)
    (U : ℕ → PaperFormalization.Sobolev.h1_subspace W)
    (hU : Tendsto U atTop (𝓝 u)) :
    let X := section4FlatteningMap ε (h 0) (h 1) a Q
    Tendsto (fun k => (eLpNorm (fun y => (U k).val.fst (X y) - u.val.fst (X y)) 2
      (volume.restrict Y)).toReal) atTop (𝓝 0) ∧
    Tendsto (fun k => (eLpNorm (fun y =>
      (ContinuousLinearMap.adjoint (fderiv ℝ X y)) ((U k).val.snd (X y)) -
        (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (u.val.snd (X y))) 2
      (volume.restrict Y)).toReal) atTop (𝓝 0) := by
  intro X
  have hX : ContDiffOn ℝ 1 X Y := by
    rw [hY]
    exact section3C1_anchor_map_contDiffOn h hgeom a Q
  have hXm := hX.continuousOn.aemeasurable Y.isOpen.measurableSet (μ := volume)
  have hs : Tendsto (fun k => (U k).val.fst) atTop (𝓝 u.val.fst) :=
    (((WithLp.continuous_fst 2 _ _).comp continuous_subtype_val).tendsto u).comp hU
  have hg : Tendsto (fun k => (U k).val.snd) atTop (𝓝 u.val.snd) :=
    (((WithLp.continuous_snd 2 _ _).comp continuous_subtype_val).tendsto u).comp hU
  have hslim : Tendsto (fun k => (eLpNorm (fun x => (U k).val.fst x - u.val.fst x) 2
      (volume.restrict W)).toReal) atTop (𝓝 0) := by
    exact section4TraceFibre_tendsto_eLpNorm_sub_toReal_of_tendsto_Lp_two hs
  have hglim : Tendsto (fun k => (eLpNorm (fun x => (U k).val.snd x - u.val.snd x) 2
      (volume.restrict W)).toReal) atTop (𝓝 0) := by
    exact section4TraceFibre_tendsto_eLpNorm_sub_toReal_of_tendsto_Lp_two hg
  exact (exists_section3C1_anchor_map_volume_le_smul hn hε hR hc₁ hc₂ h hgeom a Q W Y hW hY).elim
    fun C hmap => by
      have hsf (k : ℕ) : MemLp (fun x => (U k).val.fst x - u.val.fst x) 2
          (volume.restrict W) := (Lp.memLp (U k).val.fst).sub (Lp.memLp u.val.fst)
      have hgf (k : ℕ) : MemLp (fun x => (U k).val.snd x - u.val.snd x) 2
          (volume.restrict W) := (Lp.memLp (U k).val.snd).sub (Lp.memLp u.val.snd)
      refine ⟨?_, ?_⟩
      · exact tendsto_lpNorm_two_comp_zero_of_map_le
          (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))))
          (X := X) (C := C) hXm hmap
          (f := fun k x => (U k).val.fst x - u.val.fst x) hsf hslim
      · exact (section3C1_anchor_fderiv_norm_bounds hε hR hc₁ hc₂ h hgeom a Q).elim
          fun L hL => by
            have hXL : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ X y‖ ≤ L :=
              fun y hy => hL.1 y (hY ▸ hy)
            have hqconv := section4TraceFibre_tendsto_adjoint_comp_lpNorm_two_zero W Y X hX hmap hXL
              (fun k x => (U k).val.snd x - u.val.snd x) hgf hglim
            simpa only [map_sub] using hqconv

end PaperFormalization.Internal
