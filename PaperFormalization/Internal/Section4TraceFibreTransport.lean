module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.Section4FlatteningAnchor
public import PaperFormalization.Internal.WeakGradientComp
public import PaperFormalization.Internal.WeakGradientCompBound
public import PaperFormalization.Internal.Section4TraceFibreStability
import Mathlib.Tactic.NormNum

/-! # Section 4 trace fibres: Transport

The anchor flattening transports H1 pairs and their strong convergence, using the proved
forward and inverse derivative bounds.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem exists_section4_anchor_map_volume_le_smul {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (W Y : TopologicalSpace.Opens (Section4FlatteningE n))
    (hW : (W : Set _) = section4FlatteningAnchorW a Q ε R h)
    (hY : (Y : Set _) = section4FlatteningAnchorY Q ε R) :
    ∃ C : ℝ≥0, Measure.map (section4FlatteningAnchorX ε h a Q) (volume.restrict Y) ≤
      (C : ℝ≥0∞) • volume.restrict W := by
  have hmaps : MapsTo (section4FlatteningAnchorX ε h a Q) Y W := by
    rw [hW, hY]
    exact section4FlatteningAnchor_map_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q
  have himaps : MapsTo (section4FlatteningInv ε (h 0).val (h 1).val a Q) W Y := by
    rw [hW, hY]
    exact section4FlatteningAnchor_inv_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q
  have hleft : LeftInvOn (section4FlatteningInv ε (h 0).val (h 1).val a Q)
      (section4FlatteningAnchorX ε h a Q) Y := by
    rw [hY]
    exact section4FlatteningAnchor_leftInvOn hn hε hR hc₁ hc₂ h hgeom a Q
  have hright : RightInvOn (section4FlatteningInv ε (h 0).val (h 1).val a Q)
      (section4FlatteningAnchorX ε h a Q) W := by
    rw [hW]
    exact section4FlatteningAnchor_rightInvOn hn hε hR hc₁ hc₂ h hgeom a Q
  have hX : ContinuousOn (section4FlatteningAnchorX ε h a Q) Y := by
    rw [hY]
    exact (section4FlatteningAnchor_map_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).continuousOn
  have hiX : DifferentiableOn ℝ (section4FlatteningInv ε (h 0).val (h 1).val a Q) W := by
    rw [hW]
    exact (section4FlatteningAnchor_inv_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).differentiableOn
      (by norm_num)
  exact (section4FlatteningAnchor_fderiv_norm_bounds hn hε hR hc₁ hc₂ h hgeom a Q).elim
    fun L hL => exists_map_volume_restrict_le_smul W Y _ _ hmaps himaps hleft hright hX hiX L
      (fun x hx => hL.2 x (hW ▸ hx))

theorem section4_anchor_pullback_h1 {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (W Y : TopologicalSpace.Opens (Section4FlatteningE n))
    (hW : (W : Set _) = section4FlatteningAnchorW a Q ε R h)
    (hY : (Y : Set _) = section4FlatteningAnchorY Q ε R)
    (u : PaperFormalization.Sobolev.h1_subspace W) :
    MemLp (u.val.fst ∘ section4FlatteningAnchorX ε h a Q) 2 (volume.restrict Y) ∧
    MemLp (fun y => (ContinuousLinearMap.adjoint
      (fderiv ℝ (section4FlatteningAnchorX ε h a Q) y))
        (u.val.snd (section4FlatteningAnchorX ε h a Q y))) 2 (volume.restrict Y) ∧
    PaperFormalization.Sobolev.has_weak_gradient_on Y
      (u.val.fst ∘ section4FlatteningAnchorX ε h a Q)
      (fun y => (ContinuousLinearMap.adjoint
        (fderiv ℝ (section4FlatteningAnchorX ε h a Q) y))
          (u.val.snd (section4FlatteningAnchorX ε h a Q y))) := by
  have hmaps : MapsTo (section4FlatteningAnchorX ε h a Q) Y W := by
    rw [hW, hY]
    exact section4FlatteningAnchor_map_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q
  have himaps : MapsTo (section4FlatteningInv ε (h 0).val (h 1).val a Q) W Y := by
    rw [hW, hY]
    exact section4FlatteningAnchor_inv_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q
  have hleft : LeftInvOn (section4FlatteningInv ε (h 0).val (h 1).val a Q)
      (section4FlatteningAnchorX ε h a Q) Y := by
    rw [hY]
    exact section4FlatteningAnchor_leftInvOn hn hε hR hc₁ hc₂ h hgeom a Q
  have hright : RightInvOn (section4FlatteningInv ε (h 0).val (h 1).val a Q)
      (section4FlatteningAnchorX ε h a Q) W := by
    rw [hW]
    exact section4FlatteningAnchor_rightInvOn hn hε hR hc₁ hc₂ h hgeom a Q
  have hX : ContDiffOn ℝ 1 (section4FlatteningAnchorX ε h a Q) Y := by
    rw [hY]
    exact (section4FlatteningAnchor_map_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).of_le
      (by norm_num)
  have hiX : ContDiffOn ℝ 1 (section4FlatteningInv ε (h 0).val (h 1).val a Q) W := by
    rw [hW]
    exact (section4FlatteningAnchor_inv_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).of_le
      (by norm_num)
  exact (section4FlatteningAnchor_fderiv_norm_bounds hn hε hR hc₁ hc₂ h hgeom a Q).elim
    fun L hL => has_weak_gradient_on_comp_diffeo W Y _ _ hmaps himaps hleft hright hX hiX L
      (fun y hy => hL.1 y (hY ▸ hy)) (fun x hx => hL.2 x (hW ▸ hx))
      u.val.fst u.val.snd (Lp.memLp _) (Lp.memLp _) u.property

theorem section4TraceFibre_tendsto_adjoint_comp_lpNorm_two_zero
    {n : ℕ} (W Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hX : ContDiffOn ℝ 1 X Y) {C : ℝ≥0}
    (hmap : Measure.map X (volume.restrict Y) ≤ (C : ℝ≥0∞) • volume.restrict W)
    {L : ℝ} (hXL : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ X y‖ ≤ L)
    (q : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hq : ∀ k, MemLp (q k) 2 (volume.restrict W))
    (hlim : Tendsto (fun k => (eLpNorm (q k) 2 (volume.restrict W)).toReal) atTop (𝓝 0)) :
    Tendsto (fun k => (eLpNorm (fun y =>
      (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (q k (X y))) 2
        (volume.restrict Y)).toReal) atTop (𝓝 0) := by
  have hXm := hX.continuousOn.aemeasurable Y.isOpen.measurableSet (μ := volume)
  have hqm (k : ℕ) : MemLp (fun y => q k (X y)) 2 (volume.restrict Y) :=
    memLp_two_comp_of_map_le (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n))))
      (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) (X := X) (C := C) hXm hmap (f := q k) (hq k)
  have hqconv : Tendsto (fun k => (eLpNorm (fun y => q k (X y)) 2
      (volume.restrict Y)).toReal) atTop (𝓝 0) :=
    tendsto_lpNorm_two_comp_zero_of_map_le (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n))))
      (ν := volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) (X := X) (C := C) hXm hmap (f := q) hq hlim
  exact tendsto_lpNorm_two_adjoint_fderiv_apply_zero hX hXL hqm hqconv

theorem section4_anchor_pullback_tendsto {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (W Y : TopologicalSpace.Opens (Section4FlatteningE n))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section4FlatteningAnchorW a Q ε R h)
    (hY : (Y : Set (EuclideanSpace ℝ (Fin n))) = section4FlatteningAnchorY Q ε R)
    (u : PaperFormalization.Sobolev.h1_subspace W)
    (U : ℕ → PaperFormalization.Sobolev.h1_subspace W)
    (hU : Tendsto U atTop (𝓝 u)) :
    let X := section4FlatteningAnchorX ε h a Q
    Tendsto (fun k => (eLpNorm (fun y => (U k).val.fst (X y) - u.val.fst (X y)) 2
      (volume.restrict Y)).toReal) atTop (𝓝 0) ∧
    Tendsto (fun k => (eLpNorm (fun y =>
      (ContinuousLinearMap.adjoint (fderiv ℝ X y)) ((U k).val.snd (X y)) -
        (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (u.val.snd (X y))) 2
      (volume.restrict Y)).toReal) atTop (𝓝 0) := by
  intro X
  have hX : ContDiffOn ℝ 1 X Y := by
    rw [hY]
    exact (section4FlatteningAnchor_map_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).of_le
      (by norm_num)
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
  exact (exists_section4_anchor_map_volume_le_smul hn hε hR hc₁ hc₂ h hgeom a Q W Y hW hY).elim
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
      · exact (section4FlatteningAnchor_fderiv_norm_bounds hn hε hR hc₁ hc₂ h hgeom a Q).elim
          fun L hL => by
            have hXL : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ X y‖ ≤ L :=
              fun y hy => hL.1 y (hY ▸ hy)
            have hqconv := section4TraceFibre_tendsto_adjoint_comp_lpNorm_two_zero W Y X hX hmap hXL
              (fun k x => (U k).val.snd x - u.val.snd x) hgf hglim
            simpa only [map_sub] using hqconv

end PaperFormalization.Internal

end
