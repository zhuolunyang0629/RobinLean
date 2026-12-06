module

public import PaperFormalization.Internal.Section8BondLift

/-! # Section 8 bonding: composition of the reference bonding function with the lifted graph -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

/-- `Γ = g ∘ (t ↦ Q⁻¹(t, h t))` is `C¹` on the ball with bounded derivative and Lipschitz derivative,
the constants depending only on `L` (bounds for `h`), `G1`, `K`. -/
theorem section8_bond_compose {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (R : ℝ) (h : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ContDiffOn ℝ 1 h (Metric.ball 0 R)) (L : ℝ) (hL : 0 ≤ L)
    (hdh : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, ‖fderiv ℝ h t‖ ≤ L)
    (hdl : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        ‖fderiv ℝ h t - fderiv ℝ h t'‖ ≤ L * ‖t - t'‖)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (F O : Set (EuclideanSpace ℝ (Fin n)))
    (hO : IsOpen O) (hFO : F ⊆ O) (hg : ContDiffOn ℝ 1 g O) (K : ℝ≥0)
    (hK : LipschitzOnWith K (fderiv ℝ g) O) (G1 : ℝ) (hG1 : 0 ≤ G1)
    (hG : ∀ y ∈ F, ‖fderiv ℝ g y‖ ≤ G1)
    (hmem : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      section8BondLift Q h t ∈ F) :
    ContDiffOn ℝ 1 (fun t => g (section8BondLift Q h t)) (Metric.ball 0 R) ∧
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ‖fderiv ℝ (fun t => g (section8BondLift Q h t)) t‖ ≤ G1 * (1 + L)) ∧
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        ‖fderiv ℝ (fun t => g (section8BondLift Q h t)) t -
          fderiv ℝ (fun t => g (section8BondLift Q h t)) t'‖ ≤
        (K * (1 + L) * (1 + L) + G1 * L) * ‖t - t'‖) := by
  have hhd : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      HasFDerivAt h (fderiv ℝ h t) t := fun t ht =>
    ((hh.differentiableOn (by norm_num)).differentiableAt
      (Metric.isOpen_ball.mem_nhds ht)).hasFDerivAt
  have hgd : ∀ y ∈ O, HasFDerivAt g (fderiv ℝ g y) y := fun y hy =>
    ((hg.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hy)).hasFDerivAt
  have hder : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      fderiv ℝ (fun t => g (section8BondLift Q h t)) t =
        (fderiv ℝ g (section8BondLift Q h t)).comp (section8BondLiftD Q (fderiv ℝ h t)) :=
    fun t ht =>
      ((hgd _ (hFO (hmem t ht))).comp t (section8BondLift_hasFDerivAt Q (hhd t ht))).fderiv
  have hmean : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, |h t - h t'| ≤ L * ‖t - t'‖ := by
    intro t ht t' ht'
    have := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hhd z hz).differentiableAt) hdh
      (convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) ht' ht
    rw [Real.norm_eq_abs] at this
    exact this
  refine ⟨ContDiffOn.comp hg (section8BondLift_contDiffOn Q hh) (fun t ht => hFO (hmem t ht)),
    ?_, ?_⟩
  · intro t ht
    rw [hder t ht]
    calc _ ≤ ‖fderiv ℝ g (section8BondLift Q h t)‖ * ‖section8BondLiftD Q (fderiv ℝ h t)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ G1 * (1 + L) := by
        apply mul_le_mul (hG _ (hmem t ht)) _ (norm_nonneg _) hG1
        exact (section8BondLiftD_norm_le Q _).trans (by linarith [hdh t ht])
  · intro t ht t' ht'
    rw [hder t ht, hder t' ht']
    set A := fderiv ℝ g (section8BondLift Q h t)
    set A' := fderiv ℝ g (section8BondLift Q h t')
    set B := section8BondLiftD Q (fderiv ℝ h t)
    set B' := section8BondLiftD Q (fderiv ℝ h t')
    have hsplit : A.comp B - A'.comp B' = (A - A').comp B + A'.comp (B - B') := by
      ext v; simp
    have hB : ‖B‖ ≤ 1 + L := (section8BondLiftD_norm_le Q _).trans (by linarith [hdh t ht])
    have hBB : ‖B - B'‖ ≤ L * ‖t - t'‖ :=
      (section8BondLiftD_sub_norm_le Q _ _).trans (hdl t ht t' ht')
    have hdist : ‖section8BondLift Q h t - section8BondLift Q h t'‖ ≤ (1 + L) * ‖t - t'‖ := by
      have := section8BondLift_dist_le Q h t t'
      have h2 := hmean t ht t' ht'
      linarith
    have hAA : ‖A - A'‖ ≤ K * ((1 + L) * ‖t - t'‖) := by
      have := hK.dist_le_mul _ (hFO (hmem t ht)) _ (hFO (hmem t' ht'))
      rw [dist_eq_norm, dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left hdist K.2)
    rw [hsplit]
    calc _ ≤ ‖(A - A').comp B‖ + ‖A'.comp (B - B')‖ := norm_add_le _ _
      _ ≤ ‖A - A'‖ * ‖B‖ + ‖A'‖ * ‖B - B'‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ (K * ((1 + L) * ‖t - t'‖)) * (1 + L) + G1 * (L * ‖t - t'‖) := by
        gcongr
        · exact hG _ (hmem t' ht')
      _ = _ := by ring

end PaperFormalization.Internal

end
