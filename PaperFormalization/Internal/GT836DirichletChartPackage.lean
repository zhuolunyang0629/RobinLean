module

public import PaperFormalization.Internal.GT836DirichletChartRegularity

/-! # Chart package: mapping and regularity facts of the anisotropic chart on `B(0, 3)`

The chart maps `B(0,3)` into the domain `U₀ = {x | (Q (x − a)).fst ∈ B(0, r)}` of its inverse; the
chart is `C¹` on `B(0,3)` with derivative bound and Lipschitz inverse with the common constant
`L = 2 s (M + 1) + 3 / s`; the half ball goes into `W` and the flat portion into `∂W ∩ B(a, r)`. -/

set_option autoImplicit false

public section

open scoped NNReal Topology

namespace PaperFormalization.Internal.GT836V11

/-- Frame base coordinate of the chart. -/
theorem chart_frame_fst {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) (s M : ℝ) (z : E n) :
    (Q (chart a Q K b s M z - a)).fst = s • (K.symm z).fst := by
  simp only [chart, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst]

/-- The chart maps `B(0, 3)` into the domain `U₀` of the inverse chart. -/
theorem chart_mem_U0 {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ} (hs : 0 < s)
    (hs3 : s * 3 ≤ r) {z : E n} (hz : z ∈ Metric.ball (0 : E n) 3) :
    chart a Q K b s M z ∈ {x : E n | (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r} := by
  rw [Set.mem_ofPred_eq, chart_frame_fst, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
  rw [mem_ball_zero_iff] at hz
  calc s * ‖(K.symm z).fst‖ ≤ s * ‖z‖ :=
        mul_le_mul_of_nonneg_left ((WithLp.norm_fst_le (x := K.symm z)).trans
          (K.symm.norm_map z).le) hs.le
    _ < s * 3 := mul_lt_mul_of_pos_left hz hs
    _ ≤ r := hs3

/-- The domain `U₀` of the inverse chart is open. -/
theorem isOpen_U0 {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (r : ℝ) :
    IsOpen {x : E n | (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r} := by
  have hc : Continuous fun x : E n => (Q (x - a)).fst :=
    ((WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp
      Q.toContinuousLinearEquiv.toContinuousLinearMap).continuous.comp
      (continuous_id.sub continuous_const)
  exact Metric.isOpen_ball.preimage hc

/-- The chart maps `B(0, 3)` into the domain of the inverse chart. -/
theorem chart_image_subset_U0 {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ} (hs : 0 < s)
    (hs3 : s * 3 ≤ r) :
    chart a Q K b s M '' Metric.ball 0 3 ⊆
      {x : E n | (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r} := by
  rintro _ ⟨z, hz, rfl⟩
  exact chart_mem_U0 a Q K b hs hs3 hz

/-- Regularity package of the chart and its inverse with the common constant
`L = 2 s (M + 1) + 3 / s`. -/
theorem chart_package {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hs3 : s * 3 ≤ r)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r)) :
    ContDiffOn ℝ 1 (chart a Q K b s M) (Metric.ball 0 3) ∧
    (∀ z ∈ Metric.ball (0 : E n) 3,
      ‖fderiv ℝ (chart a Q K b s M) z‖ ≤ 2 * s * (M + 1) + 3 / s) ∧
    LipschitzOnWith (Real.toNNReal (2 * s * (M + 1) + 3 / s)) (chartInv a Q K b s M)
      (chart a Q K b s M '' Metric.ball 0 3) ∧
    (∀ x ∈ {x : E n | (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r},
      ‖fderiv ℝ (chartInv a Q K b s M) x‖ ≤ 2 * s * (M + 1) + 3 / s) := by
  have hL1 : 2 * s * (M + 1) ≤ 2 * s * (M + 1) + 3 / s :=
    le_add_of_nonneg_right (div_nonneg (by norm_num) hs.le)
  have hL2 : 3 / s ≤ 2 * s * (M + 1) + 3 / s :=
    le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hs.le) (by linarith))
  have hLip := ((chartInv_lipschitz a Q K b hs hM hbL).mono
      (chart_image_subset_U0 a Q K b (M := M) hs hs3)).weaken (Real.toNNReal_le_toNNReal hL2)
  exact ⟨chart_contDiffOn a Q K b hs hs3 hbC,
    fun z hz => (chart_fderiv_norm_le a Q K b hs hM hs3 hbL hz).trans hL1, hLip,
    fun x hx => (chartInv_fderiv_norm_le a Q K b hs hM hbL hx).trans hL2⟩

/-- Mapping properties of the chart on the half ball and on the flat portion. -/
theorem chart_maps {n : ℕ} (j : Fin n)
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n)
    (hK : ∀ (y : E (n - 1)) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (W H : TopologicalSpace.Opens (E n))
    (hH : (H : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (b : E (n - 1) → ℝ) {s M r : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hsr : 4 * (M + 1) * s = r)
    (hbabs : ∀ y ∈ Metric.ball (0 : E (n - 1)) r, |b y| ≤ M * ‖y‖)
    (hgraph : ∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
      (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (E n)) ↔ b y < t)) :
    Set.MapsTo (chart a Q K b s M) (H : Set (E n)) (W : Set (E n)) ∧
    Set.MapsTo (chart a Q K b s M) {x ∈ Metric.ball (0 : E n) 2 | x j = 0}
      (frontier (W : Set (E n)) ∩ Metric.ball a r) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [hH] at hz
    exact chart_mem_W a Q K b hK hs hM hsr hbabs hgraph (mem_ball_zero_iff.1 hz.1) hz.2
  · have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hz.1
    exact ⟨chart_mem_frontier a Q K b (W := W) hK hs hM hsr hbabs hgraph hz2 hz.2,
      Metric.mem_ball.2 (chart_bounds a Q K b hs hM hsr hbabs hz2).2.2⟩

end PaperFormalization.Internal.GT836V11

end
