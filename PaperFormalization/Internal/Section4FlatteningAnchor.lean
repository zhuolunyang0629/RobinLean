module

public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Internal.Section4FlatteningBounds
public import PaperFormalization.Internal.Section4FlatteningBijection

import Mathlib.Tactic.FinCases

set_option autoImplicit false
@[expose] public section

namespace PaperFormalization.Internal

def section4FlatteningAnchorDelta {d : ℕ} {R : ℝ} (ε : ℝ)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph d R) :
    Section4FlatteningE d → ℝ := fun t => ε + (h 0).val t - (h 1).val t

def section4FlatteningAnchorY {n : ℕ}
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (ε R : ℝ) :
    Set (Section4FlatteningE n) :=
  {y | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}

def section4FlatteningAnchorW {n : ℕ} (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (ε R : ℝ)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R) :
    Set (Section4FlatteningE n) :=
  PaperFormalization.Section3.section3GapSet Set.univ a Q ε R
    (fun i => (h i).val) 0 R

noncomputable def section4FlatteningAnchorX {n : ℕ} {R : ℝ} (ε : ℝ)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Section4FlatteningE n → Section4FlatteningE n := by
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
    fun t => ε + (h 0).val t - (h 1).val t
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y =>
    a + Q.symm (WithLp.toLp 2
      ((Q y).fst, -ε / 2 + (h 1).val (Q y).fst +
        δ (Q y).fst * ((Q y).snd + ε) / (2 * ε)))
  exact X

theorem section4FlatteningMap_eq_anchorX {n : ℕ} {R : ℝ} (ε : ℝ)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    section4FlatteningMap ε (h 0).val (h 1).val a Q =
      section4FlatteningAnchorX ε h a Q := by
  funext y
  simp only [section4FlatteningMap, section4FlatteningAnchorX,
    section4FlatteningDelta]
  rw [mul_div_assoc]

theorem section4FlatteningPair_eq_graphValues {n : ℕ} {R : ℝ}
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R) :
    section4FlatteningPair (h 0).val (h 1).val = fun i => (h i).val := by
  funext i
  fin_cases i <;> simp [section4FlatteningPair]

theorem section4FlatteningY_eq_anchor {n : ℕ}
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (ε R : ℝ) :
    section4FlatteningY Q ε R = section4FlatteningAnchorY Q ε R := rfl

theorem section4FlatteningW_eq_anchor {n : ℕ} (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (ε R : ℝ)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R) :
    section4FlatteningW a Q ε R (h 0).val (h 1).val =
      section4FlatteningAnchorW a Q ε R h := by
  change PaperFormalization.Section3.section3GapSet Set.univ a Q ε R
      (section4FlatteningPair (h 0).val (h 1).val) 0 R =
    PaperFormalization.Section3.section3GapSet Set.univ a Q ε R
      (fun i => (h i).val) 0 R
  rw [section4FlatteningPair_eq_graphValues]

private theorem section4FlatteningAnchor_geometry {n : ℕ} {R c₁ c₂ : ℝ}
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) :
    PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair (h 0).val (h 1).val) := by
  rw [section4FlatteningPair_eq_graphValues]
  exact hgeom

theorem section4FlatteningAnchor_map_mapsTo {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (_hR : 0 < R) (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.MapsTo (section4FlatteningAnchorX ε h a Q)
      (section4FlatteningAnchorY Q ε R) (section4FlatteningAnchorW a Q ε R h) := by
  rw [← section4FlatteningMap_eq_anchorX, ← section4FlatteningY_eq_anchor,
    ← section4FlatteningW_eq_anchor]
  exact section4FlatteningMap_mapsTo hn hε hc₁ (h 0).val (h 1).val
    (section4FlatteningAnchor_geometry h hgeom) a Q

theorem section4FlatteningAnchor_inv_mapsTo {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (_hR : 0 < R) (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.MapsTo (section4FlatteningInv ε (h 0).val (h 1).val a Q)
      (section4FlatteningAnchorW a Q ε R h) (section4FlatteningAnchorY Q ε R) := by
  rw [← section4FlatteningW_eq_anchor, ← section4FlatteningY_eq_anchor]
  exact section4FlatteningInv_mapsTo hn hε hc₁ (h 0).val (h 1).val
    (section4FlatteningAnchor_geometry h hgeom) a Q

theorem section4FlatteningAnchor_leftInvOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (_hn : 2 ≤ n) (hε : 0 < ε) (_hR : 0 < R) (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.LeftInvOn (section4FlatteningInv ε (h 0).val (h 1).val a Q)
      (section4FlatteningAnchorX ε h a Q) (section4FlatteningAnchorY Q ε R) := by
  rw [← section4FlatteningMap_eq_anchorX, ← section4FlatteningY_eq_anchor]
  exact section4Flattening_leftInvOn hε hc₁ (h 0).val (h 1).val
    (section4FlatteningAnchor_geometry h hgeom) a Q

theorem section4FlatteningAnchor_rightInvOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (_hn : 2 ≤ n) (hε : 0 < ε) (_hR : 0 < R) (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.RightInvOn (section4FlatteningInv ε (h 0).val (h 1).val a Q)
      (section4FlatteningAnchorX ε h a Q) (section4FlatteningAnchorW a Q ε R h) := by
  rw [← section4FlatteningMap_eq_anchorX, ← section4FlatteningW_eq_anchor]
  exact section4Flattening_rightInvOn hε hc₁ (h 0).val (h 1).val
    (section4FlatteningAnchor_geometry h hgeom) a Q

theorem section4FlatteningAnchor_bijOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (_hR : 0 < R) (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Set.BijOn (section4FlatteningAnchorX ε h a Q)
      (section4FlatteningAnchorY Q ε R) (section4FlatteningAnchorW a Q ε R h) := by
  rw [← section4FlatteningMap_eq_anchorX, ← section4FlatteningY_eq_anchor,
    ← section4FlatteningW_eq_anchor]
  exact section4Flattening_bijOn hn hε hc₁ (h 0).val (h 1).val
    (section4FlatteningAnchor_geometry h hgeom) a Q

theorem section4FlatteningAnchor_map_contDiffOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (_hn : 2 ≤ n) (_hε : 0 < ε) (_hR : 0 < R) (_hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (_hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    ContDiffOn ℝ 2 (section4FlatteningAnchorX ε h a Q)
      (section4FlatteningAnchorY Q ε R) := by
  rw [← section4FlatteningMap_eq_anchorX, ← section4FlatteningY_eq_anchor]
  exact section4FlatteningMap_contDiffOn (h 0).val (h 1).val
    (h 0).property (h 1).property a Q

theorem section4FlatteningAnchor_inv_contDiffOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (_hn : 2 ≤ n) (hε : 0 < ε) (_hR : 0 < R) (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    ContDiffOn ℝ 2 (section4FlatteningInv ε (h 0).val (h 1).val a Q)
      (section4FlatteningAnchorW a Q ε R h) := by
  rw [← section4FlatteningW_eq_anchor]
  exact section4FlatteningInv_contDiffOn hε hc₁ (h 0).val (h 1).val
    (h 0).property (h 1).property (section4FlatteningAnchor_geometry h hgeom) a Q

theorem section4FlatteningAnchor_map_det {n : ℕ} {ε R c₁ c₂ : ℝ}
    (_hn : 2 ≤ n) (hε : 0 < ε) (_hR : 0 < R) (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {y : Section4FlatteningE n} (hy : y ∈ section4FlatteningAnchorY Q ε R) :
    LinearMap.det (fderiv ℝ (section4FlatteningAnchorX ε h a Q) y).toLinearMap =
      section4FlatteningAnchorDelta ε h (Q y).fst / (2 * ε) := by
  rw [← section4FlatteningY_eq_anchor] at hy
  rw [← section4FlatteningMap_eq_anchorX]
  simpa [section4FlatteningAnchorDelta, section4FlatteningDelta] using
    (section4FlatteningMap_det hε hc₁ (h 0).val (h 1).val
      (h 0).property (h 1).property (section4FlatteningAnchor_geometry h hgeom) a Q hy)

theorem section4FlatteningAnchor_fderiv_norm_bounds {n : ℕ} {ε R c₁ c₂ : ℝ}
    (_hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    ∃ L, (∀ y ∈ section4FlatteningAnchorY Q ε R,
      ‖fderiv ℝ (section4FlatteningAnchorX ε h a Q) y‖ ≤ L) ∧
      (∀ x ∈ section4FlatteningAnchorW a Q ε R h,
        ‖fderiv ℝ (section4FlatteningInv ε (h 0).val (h 1).val a Q) x‖ ≤ L) := by
  rw [← section4FlatteningMap_eq_anchorX, ← section4FlatteningY_eq_anchor,
    ← section4FlatteningW_eq_anchor]
  exact section4Flattening_fderiv_norm_bounds hε hR hc₁ hc₂
    (h 0).val (h 1).val (h 0).property (h 1).property
    (section4FlatteningAnchor_geometry h hgeom) a Q

end PaperFormalization.Internal

end
