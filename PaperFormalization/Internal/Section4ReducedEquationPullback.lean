module

public import PaperFormalization.Internal.Section4FlatteningAnchor
public import PaperFormalization.Internal.WeakGradientComp
public import PaperFormalization.Frozen.H1Subspace
import Mathlib.Tactic.NormNum

/-! # Section 4: pullback

Tangential tests of the local Robin relation and exact normalized fibre averages.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem section4Reduced_pullback_memLp {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (W : TopologicalSpace.Opens (Section4FlatteningE n))
    (hW : (W : Set (Section4FlatteningE n)) = section4FlatteningAnchorW a Q ε R h)
    (u : ↥(PaperFormalization.Sobolev.h1_subspace W)) :
    MemLp (fun y => ContinuousLinearMap.adjoint
      (fderiv ℝ (section4FlatteningAnchorX ε h a Q) y)
        (u.val.snd (section4FlatteningAnchorX ε h a Q y))) 2
      (volume.restrict (section4FlatteningAnchorY Q ε R)) := by
  let Y : TopologicalSpace.Opens (Section4FlatteningE n) :=
    ⟨section4FlatteningAnchorY Q ε R, section4FlatteningY_isOpen Q⟩
  let X := section4FlatteningAnchorX ε h a Q
  let Xinv := section4FlatteningInv ε (h 0).val (h 1).val a Q
  have hXY : Set.MapsTo X Y W := by
    rw [hW]
    exact section4FlatteningAnchor_map_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q
  have hInv : Set.MapsTo Xinv W Y := by
    rw [hW]
    exact section4FlatteningAnchor_inv_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q
  have hleft : ∀ y ∈ (Y : Set _), Xinv (X y) = y :=
    section4FlatteningAnchor_leftInvOn hn hε hR hc₁ hc₂ h hgeom a Q
  have hright : ∀ x ∈ (W : Set _), X (Xinv x) = x := by
    rw [hW]
    exact section4FlatteningAnchor_rightInvOn hn hε hR hc₁ hc₂ h hgeom a Q
  have hX : ContDiffOn ℝ 1 X Y :=
    (section4FlatteningAnchor_map_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).of_le (by norm_num)
  have hXinv : ContDiffOn ℝ 1 Xinv W := by
    rw [hW]
    exact (section4FlatteningAnchor_inv_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).of_le
      (by norm_num)
  obtain ⟨L, hL, hLi⟩ := section4FlatteningAnchor_fderiv_norm_bounds hn hε hR hc₁ hc₂
    h hgeom a Q
  have hLiW : ∀ x ∈ (W : Set _), ‖fderiv ℝ Xinv x‖ ≤ L := by
    rw [hW]
    exact hLi
  exact (has_weak_gradient_on_comp_diffeo W Y X Xinv hXY hInv hleft hright hX hXinv
    L hL hLiW u.val.fst u.val.snd (Lp.memLp _) (Lp.memLp _) u.property).2.1

end PaperFormalization.Internal

end
