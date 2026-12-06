module

public import PaperFormalization.Internal.GT836DirichletStep2
public import PaperFormalization.Internal.GT836DirichletCoeff
public import PaperFormalization.Internal.GT836DirichletChartDet

/-! # Outer Dirichlet estimate, Step 3 (coefficients, chart form)

On `B(0, 3)`: uniform ellipticity and boundedness of `coeffA Ψ χ` (`coeffA_chart_bounds`) and its `β`-Hölder
bound (`coeffA_chart_holder`), with constants depending only on `n` and `L = 2 s (M + 1) + 3 / s` (and `s, M`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11
/-- Step 3 (pointwise part): on `B(0, 3)` the chart coefficients are uniformly elliptic and
bounded, with constants depending only on `n` and `L = 2 s (M + 1) + 3 / s`. -/
theorem coeffA_chart_bounds {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hs3 : s * 3 ≤ r)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    {z : E n} (hz : z ∈ Metric.ball (0 : E n) 3) :
    (∀ ξ : E n, 1 / ((n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n) /
        (2 * s * (M + 1) + 3 / s) ^ 2 * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ k, coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k z * ξ i * ξ k) ∧
    (∀ i k, |coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k z| ≤
      (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
        (n * (2 * s * (M + 1) + 3 / s) ^ 2)) := by
  have hM1 : M + 1 ≠ 0 := by linarith
  have hpk := chart_package a Q K b hs hM hs3 hbC hbL
  have hL0 : 0 < 2 * s * (M + 1) + 3 / s := by positivity
  have hU := chart_mem_U0 a Q K b (M := M) hs hs3 hz
  have hΨd : DifferentiableAt ℝ (chart a Q K b s M) z :=
    (hpk.1.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hχd : DifferentiableAt ℝ (chartInv a Q K b s M) (chart a Q K b s M z) :=
    ((chartInv_contDiffOn a Q K b hbC).contDiffAt ((isOpen_U0 a Q r).mem_nhds hU)).differentiableAt
      one_ne_zero
  have hNP := fderiv_inv_comp_of_open (Y := Set.univ) isOpen_univ
    (fun y _ => chartInv_chart a Q K b hs.ne' hM1 y) (Set.mem_univ z) hΨd hχd
  have hP := hpk.2.1 z hz
  have hN := hpk.2.2.2 _ hU
  have hlow := abs_det_ge_of_left_inv _ _ hNP hL0 hN
  have hup : |LinearMap.det ((fderiv ℝ (chart a Q K b s M) z : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)| ≤
      (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n :=
    (abs_det_le_factorial _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hP n) (Nat.cast_nonneg _))
  refine ⟨fun ξ => ?_, fun i k => ?_⟩
  · exact gram_elliptic _ _ hNP hL0 hP (by positivity) hlow ξ
  · exact gram_entry_abs_le _ _ hN hup i k

/-- Lipschitz bound for the Gram entries `Σₗ (N eₗ)ᵢ (N eₗ)ₖ` in `N`. -/
theorem gram_entry_sub_abs_le {n : ℕ} (N N' : E n →L[ℝ] E n) {L : ℝ} (hN : ‖N‖ ≤ L)
    (hN' : ‖N'‖ ≤ L) (i k : Fin n) :
    |∑ l, (N (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k -
        ∑ l, (N' (PiLp.single 2 l (1 : ℝ))) i * (N' (PiLp.single 2 l (1 : ℝ))) k| ≤
      n * (2 * L * ‖N - N'‖) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ l : Fin n,
      |(N (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k -
        (N' (PiLp.single 2 l (1 : ℝ))) i * (N' (PiLp.single 2 l (1 : ℝ))) k| ≤
        2 * L * ‖N - N'‖ := by
    intro l
    have e : (N (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k -
        (N' (PiLp.single 2 l (1 : ℝ))) i * (N' (PiLp.single 2 l (1 : ℝ))) k =
        ((N - N') (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k +
          (N' (PiLp.single 2 l (1 : ℝ))) i * ((N - N') (PiLp.single 2 l (1 : ℝ))) k := by
      simp only [ContinuousLinearMap.sub_apply, PiLp.sub_apply]
      ring
    have h1 := abs_apply_single_le (N - N') i l
    have h2 := (abs_apply_single_le N k l).trans hN
    have h3 := (abs_apply_single_le N' i l).trans hN'
    have h4 := abs_apply_single_le (N - N') k l
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hL : 0 ≤ L := (norm_nonneg _).trans hN
    have hd : 0 ≤ ‖N - N'‖ := norm_nonneg _
    calc |((N - N') (PiLp.single 2 l (1 : ℝ))) i| * |(N (PiLp.single 2 l (1 : ℝ))) k| +
          |(N' (PiLp.single 2 l (1 : ℝ))) i| * |((N - N') (PiLp.single 2 l (1 : ℝ))) k|
        ≤ ‖N - N'‖ * L + L * ‖N - N'‖ :=
          add_le_add (mul_le_mul h1 h2 (abs_nonneg _) hd) (mul_le_mul h3 h4 (abs_nonneg _) hL)
      _ = 2 * L * ‖N - N'‖ := by ring
  calc ∑ l, |(N (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k -
        (N' (PiLp.single 2 l (1 : ℝ))) i * (N' (PiLp.single 2 l (1 : ℝ))) k|
      ≤ ∑ _l : Fin n, 2 * L * ‖N - N'‖ := Finset.sum_le_sum fun l _ => hterm l
    _ = n * (2 * L * ‖N - N'‖) := by simp

/-- Step 3 (Hölder part): on `B(0, 3)` the chart coefficients are `β`-Hölder:
`|A_ik(z) − A_ik(z')| ≤ n! Lⁿ · n (2 L) · L² · s M (s |z − z'|)^β`. -/
theorem coeffA_chart_holder {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ} (β : ℝ≥0)
    (hs : 0 < s) (hM : 0 < M) (hs3 : s * 3 ≤ r)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    (hHol : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    {z z' : E n} (hz : z ∈ Metric.ball (0 : E n) 3) (hz' : z' ∈ Metric.ball (0 : E n) 3)
    (i k : Fin n) :
    |coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k z -
        coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k z'| ≤
      (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
        (n * (2 * (2 * s * (M + 1) + 3 / s) *
          ((2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * (s * dist z z') ^ (β : ℝ)))))) := by
  have hM1 : M + 1 ≠ 0 := by linarith
  have hsM : s * (M + 1) ≠ 0 := mul_ne_zero hs.ne' hM1
  have hpk := chart_package a Q K b hs hM hs3 hbC hbL
  have hL0 : 0 < 2 * s * (M + 1) + 3 / s := by positivity
  have hU := chart_mem_U0 a Q K b (M := M) hs hs3 hz
  have hU' := chart_mem_U0 a Q K b (M := M) hs hs3 hz'
  have hχC := chartInv_contDiffOn a Q K b (s := s) (M := M) hbC
  have hY : ∀ w ∈ Metric.ball (0 : E n) 3, s • (K.symm w).fst ∈ Metric.ball (0 : E (n - 1)) r := by
    intro w hw
    have h := chart_mem_U0 a Q K b (M := M) hs hs3 hw
    rwa [Set.mem_ofPred_eq, chart_frame_fst] at h
  have hd : ∀ w ∈ Metric.ball (0 : E n) 3, DifferentiableAt ℝ b (s • (K.symm w).fst) :=
    fun w hw => (hbC.contDiffAt (Metric.isOpen_ball.mem_nhds (hY w hw))).differentiableAt
      one_ne_zero
  have hΨd : ∀ w ∈ Metric.ball (0 : E n) 3, DifferentiableAt ℝ (chart a Q K b s M) w :=
    fun w hw => (hpk.1.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero
  have hχd : ∀ w ∈ Metric.ball (0 : E n) 3,
      DifferentiableAt ℝ (chartInv a Q K b s M) (chart a Q K b s M w) :=
    fun w hw => (hχC.contDiffAt ((isOpen_U0 a Q r).mem_nhds
      (chart_mem_U0 a Q K b hs hs3 hw))).differentiableAt one_ne_zero
  have hNP := fderiv_inv_comp_of_open (Y := Set.univ) isOpen_univ
    (fun y _ => chartInv_chart a Q K b hs.ne' hM1 y) (Set.mem_univ z) (hΨd z hz) (hχd z hz)
  have hPN' := fderiv_comp_inv_of_open Metric.isOpen_ball (isOpen_U0 a Q r) hpk.1 hχC
    (fun w hw => chart_mem_U0 a Q K b hs hs3 hw) (fun y _ => chartInv_chart a Q K b hs.ne' hM1 y)
    (fun x _ => chart_chartInv a Q K b hs.ne' hM1 x) hz'
  have hN := hpk.2.2.2 _ hU
  have hN' := hpk.2.2.2 _ hU'
  have hdet : |LinearMap.det ((fderiv ℝ (chart a Q K b s M) z : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)| =
      |LinearMap.det ((fderiv ℝ (chart a Q K b s M) z' : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)| := by
    rw [(hasFDerivAt_chart a Q K b s M z (hd z hz)).fderiv,
      (hasFDerivAt_chart a Q K b s M z' (hd z' hz')).fderiv, det_chartDeriv_eq Q K b hsM z z']
  have hup : |LinearMap.det ((fderiv ℝ (chart a Q K b s M) z : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)| ≤
      (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n :=
    (abs_det_le_factorial _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hpk.2.1 z hz) n) (Nat.cast_nonneg _))
  have hinv := inv_sub_norm_le _ _ _ _ hNP hPN' hN hN'
  have hholΨ := fderiv_chart_sub_le a Q K b β hs hM.le hs3 hbC hHol hz hz'
  have hG := gram_entry_sub_abs_le _ _ hN hN' i k
  have e : coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k z -
      coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k z' =
      |LinearMap.det ((fderiv ℝ (chart a Q K b s M) z : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)| *
        (∑ l, ((fderiv ℝ (chartInv a Q K b s M) (chart a Q K b s M z)) (PiLp.single 2 l (1 : ℝ))) i *
            ((fderiv ℝ (chartInv a Q K b s M) (chart a Q K b s M z)) (PiLp.single 2 l (1 : ℝ))) k -
          ∑ l, ((fderiv ℝ (chartInv a Q K b s M) (chart a Q K b s M z'))
              (PiLp.single 2 l (1 : ℝ))) i *
            ((fderiv ℝ (chartInv a Q K b s M) (chart a Q K b s M z'))
              (PiLp.single 2 l (1 : ℝ))) k) := by
    unfold coeffA
    rw [hdet, mul_sub]
  rw [e, abs_mul, abs_abs]
  have hL := hL0.le
  refine mul_le_mul hup (hG.trans ?_) (abs_nonneg _) (by positivity)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hinv.trans ?_) (by positivity))
    (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left hholΨ (by positivity)

end PaperFormalization.Internal.GT836V11

end
