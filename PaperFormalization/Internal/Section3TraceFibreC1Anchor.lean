module

public import PaperFormalization.Internal.Section3FlatteningC1
public import PaperFormalization.Internal.Section3FlatteningC1Bounds
public import PaperFormalization.Internal.Section4FlatteningBijection
public import PaperFormalization.Internal.Section4FlatteningCore

import Mathlib.Tactic.FinCases

/-!
# C¹ anchor facts for the trace-fibre port

The Section 4 anchor map is replaced by `section4FlatteningMap ε (h 0) (h 1) a Q`; the C²
regularity facts are replaced by the C¹ facts of `Section3FlatteningC1`.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section3C1_pair_eq {d : ℕ} (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) :
    section4FlatteningPair (h 0) (h 1) = h := by
  funext i
  fin_cases i <;> simp [section4FlatteningPair]

theorem section3C1_flatteningW_eq {n : ℕ} (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (ε R : ℝ)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :
    section4FlatteningW a Q ε R (h 0) (h 1) =
      PaperFormalization.Section3.section3GapSet Set.univ a Q ε R h 0 R := by
  change PaperFormalization.Section3.section3GapSet Set.univ a Q ε R
      (section4FlatteningPair (h 0) (h 1)) 0 R = _
  rw [section3C1_pair_eq]

theorem section3C1_geometry_pair {n : ℕ} {R c₁ c₂ : ℝ}
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h) :
    PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair (h 0) (h 1)) := by
  rw [section3C1_pair_eq]
  exact hgeom

theorem section3C1_graph_contDiffOn {n : ℕ} {R c₁ c₂ : ℝ}
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h) :
    ContDiffOn ℝ 1 (h 0) (Metric.ball 0 R) ∧ ContDiffOn ℝ 1 (h 1) (Metric.ball 0 R) :=
  section3_flattening_c1_graph_contDiffOn (h 0) (h 1) (section3C1_geometry_pair h hgeom)

theorem section3C1_anchor_map_mapsTo {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.MapsTo (section4FlatteningMap ε (h 0) (h 1) a Q)
      (section4FlatteningY Q ε R) (section4FlatteningW a Q ε R (h 0) (h 1)) :=
  section4FlatteningMap_mapsTo hn hε hc₁ (h 0) (h 1) (section3C1_geometry_pair h hgeom) a Q

theorem section3C1_anchor_inv_mapsTo {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.MapsTo (section4FlatteningInv ε (h 0) (h 1) a Q)
      (section4FlatteningW a Q ε R (h 0) (h 1)) (section4FlatteningY Q ε R) :=
  section4FlatteningInv_mapsTo hn hε hc₁ (h 0) (h 1) (section3C1_geometry_pair h hgeom) a Q

theorem section3C1_anchor_leftInvOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.LeftInvOn (section4FlatteningInv ε (h 0) (h 1) a Q)
      (section4FlatteningMap ε (h 0) (h 1) a Q) (section4FlatteningY Q ε R) :=
  section4Flattening_leftInvOn hε hc₁ (h 0) (h 1) (section3C1_geometry_pair h hgeom) a Q

theorem section3C1_anchor_rightInvOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.RightInvOn (section4FlatteningInv ε (h 0) (h 1) a Q)
      (section4FlatteningMap ε (h 0) (h 1) a Q) (section4FlatteningW a Q ε R (h 0) (h 1)) :=
  section4Flattening_rightInvOn hε hc₁ (h 0) (h 1) (section3C1_geometry_pair h hgeom) a Q

theorem section3C1_anchor_map_contDiffOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    ContDiffOn ℝ 1 (section4FlatteningMap ε (h 0) (h 1) a Q) (section4FlatteningY Q ε R) :=
  section3C1FlatteningMap_contDiffOn (h 0) (h 1) (section3C1_graph_contDiffOn h hgeom).1
    (section3C1_graph_contDiffOn h hgeom).2 a Q

theorem section3C1_anchor_inv_contDiffOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    ContDiffOn ℝ 1 (section4FlatteningInv ε (h 0) (h 1) a Q)
      (section4FlatteningW a Q ε R (h 0) (h 1)) :=
  section3C1FlatteningInv_contDiffOn hε hc₁ (h 0) (h 1) (section3C1_graph_contDiffOn h hgeom).1
    (section3C1_graph_contDiffOn h hgeom).2 (section3C1_geometry_pair h hgeom) a Q

theorem section3C1_anchor_fderiv_norm_bounds {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    ∃ L, (∀ y ∈ section4FlatteningY Q ε R,
      ‖fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) y‖ ≤ L) ∧
      (∀ x ∈ section4FlatteningW a Q ε R (h 0) (h 1),
        ‖fderiv ℝ (section4FlatteningInv ε (h 0) (h 1) a Q) x‖ ≤ L) :=
  section3C1Flattening_fderiv_norm_bounds hε hR hc₁ hc₂ (h 0) (h 1)
    (section3C1_graph_contDiffOn h hgeom).1 (section3C1_graph_contDiffOn h hgeom).2
    (section3C1_geometry_pair h hgeom) a Q

end PaperFormalization.Internal
