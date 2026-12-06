module

public import PaperFormalization.Internal.GT836ConormalCoverPatchStatement
public import PaperFormalization.Internal.GT836ConormalCoverGlue
public import PaperFormalization.Internal.GT836ConormalCoverInterior
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The local conormal estimate (`gt836_local_conormal_statement`) from the per-point boundary patch lemma

Cover of `S = W ∩ B(a, r/(8(M+1)))`: a point `x = a + Q⁻¹(y, t)` of `S` at height `t − b y < 2δ`
above the graph lies in the boundary patch at its vertical foot point `a + Q⁻¹(y, b y)` (with
`‖y‖ < r/(8(M+1))`); otherwise `B(x, 2ρᵢ) ⊆ W ∩ B(a, r)` (`b` is `M`-Lipschitz) and the interior estimate applies
on `B(x, ρᵢ)`. Pairs closer than `ρᵢ` share a patch; the gluing step glues the representatives and takes the
maximum at pair scale `ρᵢ` (never a sum over patches). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

/-- Distances in the frame `x = a + Q⁻¹(y, t)` dominate both coordinate differences. -/
theorem gt836_v10_frame_dist {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y y' : EuclideanSpace ℝ (Fin (n - 1))) (t t' : ℝ) :
    ‖y' - y‖ ≤ dist (a + Q.symm (WithLp.toLp 2 (y', t'))) (a + Q.symm (WithLp.toLp 2 (y, t))) ∧
    |t' - t| ≤ dist (a + Q.symm (WithLp.toLp 2 (y', t'))) (a + Q.symm (WithLp.toLp 2 (y, t))) := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map,
    ← WithLp.toLp_sub 2 ((y', t') : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) (y, t), Prod.mk_sub_mk]
  exact ⟨WithLp.norm_fst_le (x := WithLp.toLp 2 (y' - y, t' - t)),
    by simpa [Real.norm_eq_abs] using WithLp.norm_snd_le (x := WithLp.toLp 2 (y' - y, t' - t))⟩

/-- Vertical distance in the frame. -/
theorem gt836_v10_frame_vert {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin (n - 1))) (t s : ℝ) :
    dist (a + Q.symm (WithLp.toLp 2 (y, t))) (a + Q.symm (WithLp.toLp 2 (y, s))) = |t - s| := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map,
    ← WithLp.toLp_sub 2 ((y, t) : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) (y, s), Prod.mk_sub_mk,
    sub_self, WithLp.norm_toLp_snd, Real.norm_eq_abs]

/-- Every point has frame coordinates, each bounded by the distance to the centre. -/
theorem gt836_v10_frame_coord {n : ℕ} (a x : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    ∃ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), x = a + Q.symm (WithLp.toLp 2 (y, t)) ∧
      ‖y‖ ≤ dist x a ∧ |t| ≤ dist x a := by
  have h1 : WithLp.toLp 2 ((Q (x - a)).fst, (Q (x - a)).snd) = Q (x - a) := rfl
  have hx : x = a + Q.symm (WithLp.toLp 2 ((Q (x - a)).fst, (Q (x - a)).snd)) := by
    rw [h1, LinearIsometryEquiv.symm_apply_apply]; abel
  have ha : a = a + Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (0 : ℝ))) := by
    simp
  refine ⟨(Q (x - a)).fst, (Q (x - a)).snd, hx, ?_, ?_⟩
  · have := (gt836_v10_frame_dist a Q 0 (Q (x - a)).fst 0 (Q (x - a)).snd).1
    rw [← hx, ← ha, sub_zero] at this
    exact this
  · have := (gt836_v10_frame_dist a Q 0 (Q (x - a)).fst 0 (Q (x - a)).snd).2
    rw [← hx, ← ha, sub_zero] at this
    exact this

/-- The local conormal estimate from the explicit per-point boundary patch lemma: cover `S` by boundary patches at the
vertical foot points (when the height above the graph is `< 2δ`) and by interior balls (otherwise),
glue the representatives, taking the maximum at pair scale `ρᵢ = δ / (1 + M)`. -/
theorem gt836_local_conormal_of_boundary_patch
    (hpatch : gt836_v10_boundary_patch_statement) : gt836_local_conormal_statement := by
  intro hGT
  dsimp only
  intro n hn β hβ0 hβ1 r M hr hM
  have hP0 := hpatch hGT
  dsimp only at hP0
  obtain ⟨ρ, Cb, hρ, hCb, hP⟩ := hP0 n hn β hβ0 hβ1 r M hr hM
  have hρS : 0 < r / (8 * (M + 1)) := by positivity
  have hρSr : r / (8 * (M + 1)) ≤ r / 8 :=
    div_le_div_of_nonneg_left hr.le (by norm_num) (by nlinarith)
  set ρS : ℝ := r / (8 * (M + 1)) with hρSdef
  set δ : ℝ := min ρ ρS / 4 with hδdef
  have hδ0 : 0 < δ := div_pos (lt_min hρ hρS) (by norm_num)
  have hδρ : 4 * δ ≤ ρ := by rw [hδdef]; linarith [min_le_left ρ ρS]
  have hδS : 4 * δ ≤ ρS := by rw [hδdef]; linarith [min_le_right ρ ρS]
  set ρi : ℝ := δ / (1 + M) with hρidef
  have hρi0 : 0 < ρi := div_pos hδ0 (by linarith)
  have h1M : (1 + M) ≠ 0 := ne_of_gt (by linarith)
  have hρiδ : (1 + M) * ρi = δ := by rw [hρidef]; field_simp
  have hρiδ' : ρi ≤ δ := by nlinarith
  obtain ⟨Ci, hCi, hI⟩ := gt836_v10_interior hGT n hn β hβ0 hβ1 ρi hρi0
  have hCm : 0 < max Cb Ci := lt_max_of_lt_left hCb
  refine ⟨max Cb Ci * (3 + 2 / ρi ^ (β : ℝ)), mul_pos hCm (by positivity), ?_⟩
  intro W hWb hWl a ha Q b hb0 hbC hbM hgraph u q hqc hN hid
  have hDb : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, ‖fderiv ℝ b y‖ ≤ M :=
    (section3SupNorm_le_iff _ _ M hM.le).1 (le_trans (le_trans le_add_self le_self_add) hbM)
  have hbd : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, DifferentiableAt ℝ b y :=
    fun y hy => (hbC.differentiableOn one_ne_zero y hy).differentiableAt
      (Metric.isOpen_ball.mem_nhds hy)
  have hbL : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
      ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, b y' - b y ≤ M * ‖y' - y‖ := by
    intro y hy y' hy'
    have := (convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r).norm_image_sub_le_of_norm_fderiv_le
      hbd hDb hy hy'
    exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])
  obtain ⟨w, hw, hwC, hwae, hwb⟩ := gt836_v10_glue β hβ0
    ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a ρS) (W.isOpen.inter Metric.isOpen_ball)
    (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ρi hρi0
    (ENNReal.ofReal (max Cb Ci) *
      (eLpNorm u.val.fst ∞ (volume.restrict ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r)) +
        (section3SupNorm (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r) q +
          section3HolderSeminorm β (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩
            Metric.ball a r) q))) (by
    intro x hx
    obtain ⟨hxW, hxa⟩ := hx
    have hxa' : dist x a < ρS := Metric.mem_ball.1 hxa
    obtain ⟨y, t, rfl, hy, ht⟩ := gt836_v10_frame_coord a x Q
    have hyr : ‖y‖ < r := by linarith
    have htr : |t| < r := by linarith
    have hbt : b y < t := (hgraph y t hyr htr).1 hxW
    by_cases hcase : t - b y < 2 * δ
    · -- boundary patch at the vertical foot point `a + Q⁻¹(y, b y)`
      obtain ⟨v, hv, hvC, hvae, hvb⟩ :=
        hP W hWb hWl a ha Q b hb0 hbC hbM hgraph u q hqc hN hid y (by linarith)
      refine ⟨_, v, W.isOpen.inter Metric.isOpen_ball, ?_, hvC, hvae, hv,
        hvb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)⟩
      intro x' hx' hxx'
      refine ⟨hx'.1, Metric.mem_ball.2 ?_⟩
      have hfoot := gt836_v10_frame_vert a Q y t (b y)
      rw [abs_of_pos (show 0 < t - b y by linarith)] at hfoot
      have hx'x : dist x' (a + Q.symm (WithLp.toLp 2 (y, t))) < ρi := by rw [dist_comm]; exact hxx'
      linarith [dist_triangle x' (a + Q.symm (WithLp.toLp 2 (y, t)))
        (a + Q.symm (WithLp.toLp 2 (y, b y)))]
    · -- interior ball `B(x, 2ρᵢ) ⊆ W ∩ B(a, r)`
      replace hcase : 2 * δ ≤ t - b y := not_lt.1 hcase
      have hsub : Metric.ball (a + Q.symm (WithLp.toLp 2 (y, t))) (2 * ρi) ⊆
          (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r := by
        intro x' hx'
        have hx'x : dist x' (a + Q.symm (WithLp.toLp 2 (y, t))) < 2 * ρi := hx'
        have hx'a : dist x' a < r := by
          linarith [dist_triangle x' (a + Q.symm (WithLp.toLp 2 (y, t))) a]
        refine ⟨?_, Metric.mem_ball.2 hx'a⟩
        obtain ⟨y', t', rfl, hy', ht'⟩ := gt836_v10_frame_coord a x' Q
        obtain ⟨hdy, hdt⟩ := gt836_v10_frame_dist a Q y y' t t'
        have hy'r : ‖y'‖ < r := by linarith
        have ht'r : |t'| < r := by linarith
        apply (hgraph y' t' hy'r ht'r).2
        have hbb := hbL y (mem_ball_zero_iff.2 hyr) y' (mem_ball_zero_iff.2 hy'r)
        have h1 := (abs_le.1 hdt).1
        have h2 : M * ‖y' - y‖ ≤ M * dist (a + Q.symm (WithLp.toLp 2 (y', t')))
            (a + Q.symm (WithLp.toLp 2 (y, t))) := mul_le_mul_of_nonneg_left hdy hM.le
        have h3 : (1 + M) * dist (a + Q.symm (WithLp.toLp 2 (y', t')))
            (a + Q.symm (WithLp.toLp 2 (y, t))) < (1 + M) * (2 * ρi) :=
          mul_lt_mul_of_pos_left hx'x (by linarith)
        linarith
      obtain ⟨v, hv, hvC, hvae, hvb⟩ := hI W u q a _ r hsub hid
      refine ⟨_, v, Metric.isOpen_ball, ?_, hvC, hvae, hv,
        hvb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_self_add)⟩
      intro x' _ hxx'
      exact Metric.mem_ball.2 (by rw [dist_comm]; exact hxx'))
  refine ⟨w, hw, hwC, hwae, hwb.trans (le_of_eq ?_)⟩
  rw [ENNReal.ofReal_mul hCm.le]
  try ring

end PaperFormalization.Internal

end
