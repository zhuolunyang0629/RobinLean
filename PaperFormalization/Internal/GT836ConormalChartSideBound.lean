module

public import PaperFormalization.Internal.GT836ConormalChartNormal

/-! # V02 conormal chart: the chart maps the upper half-ball above the graph -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_side_lower {n : ℕ} (j : Fin n) {β : ℝ≥0} (hβ1 : β ≤ 1)
    {s R M L₀ H : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (hL₀ : 1 ≤ L₀) (hH : 0 ≤ H)
    (hsR : s ≤ R) (hL₀R : L₀ * s < R)
    {b : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, DifferentiableAt ℝ b x)
    (hbD : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖fderiv ℝ b x‖ ≤ M)
    (hbH : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      ‖fderiv ℝ b x - fderiv ℝ b x'‖ ≤ M * dist x x' ^ (β : ℝ))
    (hbj : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      fderiv ℝ b x (PiLp.single 2 j (1 : ℝ)) = 0)
    (hΨd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, DifferentiableAt ℝ Ψ z)
    (hΨD : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖fderiv ℝ Ψ z‖ ≤ L₀)
    (hΨH : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ∀ z' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ‖fderiv ℝ Ψ z - fderiv ℝ Ψ z'‖ ≤ H * dist z z' ^ (β : ℝ))
    (hΨL : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ∀ z' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖Ψ z - Ψ z'‖ ≤ L₀ * ‖z - z'‖)
    (hΨs : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖Ψ z‖ ≤ L₀ * s)
    (hΨb : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, z j = 0 →
      Ψ z = z + b z • PiLp.single 2 j (1 : ℝ) ∧
      fderiv ℝ Ψ z (PiLp.single 2 j (1 : ℝ)) = PiLp.single 2 j (1 : ℝ) - gradient b z)
    (hsmall : (H + M * H + M * L₀ ^ 2) * (2 * s) ^ (β : ℝ) ≤ 1 / 2)
    (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s) :
    gt836_normalProjection n j (Ψ y) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∧
    (0 < y j ↔ b (gt836_normalProjection n j (Ψ y)) < Ψ y j) ∧
    (y j = 0 ↔ Ψ y j = b (gt836_normalProjection n j (Ψ y))) := by
  set P := gt836_normalProjection n j with hPdef
  set e : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j (1 : ℝ) with he
  set π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j with hπdef
  have hπ : ∀ x : EuclideanSpace ℝ (Fin n), π x = x j := fun x => by simp [hπdef]
  have hPe : P e = 0 := gt836_chart_projection_single j
  have hPz : ∀ z : EuclideanSpace ℝ (Fin n), z j = 0 → P z = z :=
    fun z hz => gt836_normalProjection_eq_self n j z hz
  have hPR : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      P (Ψ z) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := fun z hz => by
    rw [mem_ball_zero_iff]
    exact (gt836_normalProjection_norm_le n j _).trans_lt ((hΨs z hz).trans_lt hL₀R)
  have hsub : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := fun z hz =>
    Metric.ball_subset_ball hsR hz
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun z => π (Ψ z) - b (P (Ψ z)) with hgdef
  set Dg : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun z =>
    π.comp (fderiv ℝ Ψ z) - (fderiv ℝ b (P (Ψ z))).comp (P.comp (fderiv ℝ Ψ z)) with hDgdef
  have hg : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, HasFDerivAt g (Dg z) z := by
    intro z hz
    have h1 := π.hasFDerivAt.comp z (hΨd z hz).hasFDerivAt
    have h2 := (hbd _ (hPR z hz)).hasFDerivAt.comp z (P.hasFDerivAt.comp z (hΨd z hz).hasFDerivAt)
    exact h1.sub h2
  have hzero : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, z j = 0 → g z = 0 := by
    intro z hz hzj
    obtain ⟨h1, -⟩ := hΨb z hz hzj
    simp only [hgdef, h1, map_add, map_smul, hPe, smul_zero, add_zero, hPz z hzj, hπ]
    simp [he, hzj]
  have hT0 : 0 ≤ (2 * s) ^ (β : ℝ) := Real.rpow_nonneg (by linarith) _
  have hlow : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, 1 / 2 ≤ Dg z e := by
    intro z hz
    set z₀ := P z with hz₀def
    have hz₀ : z₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s := by
      rw [mem_ball_zero_iff] at hz ⊢
      exact (gt836_normalProjection_norm_le n j z).trans_lt hz
    have hz₀j : z₀ j = 0 := by simp [hz₀def, hPdef, gt836_normalProjection_apply]
    obtain ⟨hΨz₀, hDz₀⟩ := hΨb z₀ hz₀ hz₀j
    set a := fderiv ℝ Ψ z e with hadef
    set a₀ := fderiv ℝ Ψ z₀ e with ha₀def
    set G := gradient b z₀ with hGdef
    set T := (2 * s) ^ (β : ℝ) with hTdef
    have hGj : G j = 0 := by
      rw [hGdef, gt836_chart_gradient_apply]
      exact hbj z₀ (hsub z₀ hz₀)
    have hPG : P G = G := hPz G hGj
    have hPa₀ : P a₀ = -G := by rw [show a₀ = e - G from hDz₀, map_sub, hPe, hPG, zero_sub]
    have ha₀j : a₀ j = 1 := by
      rw [show a₀ = e - G from hDz₀]
      simp [he, hGj]
    have hDbG : fderiv ℝ b z₀ G = ‖G‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hGdef, gt836_chart_inner_gradient]
    have hPΨz₀ : P (Ψ z₀) = z₀ := by
      rw [hΨz₀, map_add, map_smul, hPe, smul_zero, add_zero, hPz z₀ hz₀j]
    have hval : Dg z e = a j - fderiv ℝ b (P (Ψ z)) (P a) := by
      simp only [hDgdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, hπ,
        hadef]
    have hdz : dist z z₀ ≤ 2 * s := by
      have h1 := dist_triangle z 0 z₀
      have h2 : dist z 0 < s := Metric.mem_ball.mp hz
      have h3 : dist (0 : EuclideanSpace ℝ (Fin n)) z₀ < s := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hz₀
      linarith
    have hdzβ : dist z z₀ ^ (β : ℝ) ≤ T := Real.rpow_le_rpow dist_nonneg hdz β.coe_nonneg
    have he1 : ‖e‖ = 1 := gt836_chart_single_norm j
    have hda : ‖a - a₀‖ ≤ H * T := by
      calc ‖a - a₀‖ = ‖(fderiv ℝ Ψ z - fderiv ℝ Ψ z₀) e‖ := by
            rw [ContinuousLinearMap.sub_apply]
        _ ≤ ‖fderiv ℝ Ψ z - fderiv ℝ Ψ z₀‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ H * T := by
            rw [he1, mul_one]
            exact (hΨH z hz z₀ hz₀).trans (mul_le_mul_of_nonneg_left hdzβ hH)
    have ha : ‖a‖ ≤ L₀ := by
      calc ‖a‖ ≤ ‖fderiv ℝ Ψ z‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ L₀ := by rw [he1, mul_one]; exact hΨD z hz
    have hdP : dist (P (Ψ z)) z₀ ≤ L₀ * (2 * s) := by
      rw [dist_eq_norm]
      calc ‖P (Ψ z) - z₀‖ = ‖P (Ψ z - Ψ z₀)‖ := by rw [map_sub, hPΨz₀]
        _ ≤ ‖Ψ z - Ψ z₀‖ := gt836_normalProjection_norm_le n j _
        _ ≤ L₀ * ‖z - z₀‖ := hΨL z hz z₀ hz₀
        _ ≤ L₀ * (2 * s) := by
            rw [← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left hdz (by linarith)
    have hL₀β : L₀ ^ (β : ℝ) ≤ L₀ := by
      calc L₀ ^ (β : ℝ) ≤ L₀ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL₀ (by exact_mod_cast hβ1)
        _ = L₀ := Real.rpow_one L₀
    have hdb : ‖fderiv ℝ b (P (Ψ z)) - fderiv ℝ b z₀‖ ≤ M * (L₀ * T) := by
      refine (hbH _ (hPR z hz) z₀ (hsub z₀ hz₀)).trans (mul_le_mul_of_nonneg_left ?_ hM)
      calc dist (P (Ψ z)) z₀ ^ (β : ℝ) ≤ (L₀ * (2 * s)) ^ (β : ℝ) :=
            Real.rpow_le_rpow dist_nonneg hdP β.coe_nonneg
        _ = L₀ ^ (β : ℝ) * T := Real.mul_rpow (by linarith) (by linarith)
        _ ≤ L₀ * T := mul_le_mul_of_nonneg_right hL₀β hT0
    have e1 : |(a - a₀) j| ≤ H * T := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (a - a₀) j).trans hda
    have e2 : |(fderiv ℝ b (P (Ψ z)) - fderiv ℝ b z₀) (P a)| ≤ M * (L₀ * T) * L₀ := by
      rw [← Real.norm_eq_abs]
      calc _ ≤ ‖fderiv ℝ b (P (Ψ z)) - fderiv ℝ b z₀‖ * ‖P a‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (L₀ * T) * L₀ :=
            mul_le_mul hdb ((gt836_normalProjection_norm_le n j a).trans ha) (norm_nonneg _)
              (mul_nonneg hM (mul_nonneg (by linarith) hT0))
    have e3 : |fderiv ℝ b z₀ (P (a - a₀))| ≤ M * (H * T) := by
      rw [← Real.norm_eq_abs]
      calc _ ≤ ‖fderiv ℝ b z₀‖ * ‖P (a - a₀)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (H * T) :=
            mul_le_mul (hbD z₀ (hsub z₀ hz₀))
              ((gt836_normalProjection_norm_le n j _).trans hda) (norm_nonneg _) hM
    have key : a j - fderiv ℝ b (P (Ψ z)) (P a) =
        (a₀ j - fderiv ℝ b z₀ (P a₀)) + ((a - a₀) j -
          (fderiv ℝ b (P (Ψ z)) - fderiv ℝ b z₀) (P a) - fderiv ℝ b z₀ (P (a - a₀))) := by
      simp only [PiLp.sub_apply, ContinuousLinearMap.sub_apply, map_sub]
      ring
    have hbase : a₀ j - fderiv ℝ b z₀ (P a₀) = 1 + ‖G‖ ^ 2 := by
      rw [ha₀j, hPa₀, map_neg, hDbG]
      ring
    have hsum : H * T + M * (L₀ * T) * L₀ + M * (H * T) =
        (H + M * H + M * L₀ ^ 2) * T := by ring
    have n1 := neg_abs_le ((a - a₀) j)
    have n2 := le_abs_self ((fderiv ℝ b (P (Ψ z)) - fderiv ℝ b z₀) (P a))
    have n3 := le_abs_self (fderiv ℝ b z₀ (P (a - a₀)))
    have hG2 : 0 ≤ ‖G‖ ^ 2 := sq_nonneg _
    rw [hval, key, hbase]
    linarith
  obtain ⟨c, hc, hgy⟩ := gt836_chart_side j hg hlow hzero y hy
  have hgy' : Ψ y j - b (P (Ψ y)) = y j * c := by
    rw [← hgy]
    simp only [hgdef, hπ]
  refine ⟨hPR y hy, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : 0 < y j * c := mul_pos h (by linarith)
    linarith
  · by_contra hneg
    have hneg' : y j ≤ 0 := not_lt.mp hneg
    have : y j * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg' (by linarith)
    linarith
  · rw [h, zero_mul] at hgy'
    linarith
  · have h0 : y j * c = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact h'
    · linarith

end PaperFormalization.Internal

end
