module

public import PaperFormalization.Internal.GT836DirichletCoeffChart
public import PaperFormalization.Internal.GT836DirichletDataBounds
public import PaperFormalization.Internal.GT836ConormalCoverAux

/-! # Outer Dirichlet estimate: `C^β` bounds of the coefficients and of the data on `W*`

`coeffA_chart_c0beta`: `sup |A_ik| + [A_ik]_β ≤ K'` on any `H ⊆ B(0,3)`; `data_chart_c0beta`:
`sup ‖f‖ + [f]_β ≤ dataConst n β s M · NF` for `f_i = −Σₖ A_ik (∇Ê)_k`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11

/-- Coefficient hypotheses of the GT core estimate: on any `H ⊆ B(0, 3)` the chart coefficients have the
`C^β` bound `sup |A_ik| + [A_ik]_β ≤ KA + HA` with
`KA = n! Lⁿ · n L²`, `HA = n! Lⁿ · n (2L) L² · s M s^β` (`L = 2 s (M + 1) + 3 / s`). -/
theorem coeffA_chart_c0beta {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ} (β : ℝ≥0)
    (hs : 0 < s) (hM : 0 < M) (hs3 : s * 3 ≤ r)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    (hHol : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    {H : Set (E n)} (hH3 : H ⊆ Metric.ball (0 : E n) 3) (i k : Fin n) :
    (⨆ x : H, ENNReal.ofReal |coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x|) +
        eHolderNorm β (fun x : H => coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x) ≤
      ENNReal.ofReal ((n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
          (n * (2 * s * (M + 1) + 3 / s) ^ 2) +
        (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
          (n * (2 * (2 * s * (M + 1) + 3 / s) *
            ((2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * s ^ (β : ℝ))))))) := by
  have hL0 : 0 < 2 * s * (M + 1) + 3 / s := by positivity
  refine gt836_v10_c0_le_of_pointwise β (by positivity) (by positivity)
    (fun x hx => (coeffA_chart_bounds a Q K b hs hM hs3 hbC hbL (hH3 hx)).2 i k)
    (fun x hx y hy => ?_)
  refine (coeffA_chart_holder a Q K b β hs hM hs3 hbC hbL hHol (hH3 hx) (hH3 hy) i k).trans
    (le_of_eq ?_)
  rw [Real.mul_rpow hs.le dist_nonneg]
  ring
/-- The constant of the data bound (`L = 2 s (M + 1) + 3 / s`). -/
noncomputable def dataConst (n : ℕ) (β : ℝ≥0) (s M : ℝ) : ℝ :=
  n * (n * ((n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
      (n * (2 * s * (M + 1) + 3 / s) ^ 2) * (2 * s * (M + 1) + 3 / s))) +
    n * (n * ((n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
        (n * (2 * s * (M + 1) + 3 / s) ^ 2) *
        (s * (M * s ^ (β : ℝ)) + (2 * s * (M + 1) + 3 / s) *
          (2 * s * (M + 1) + 3 / s) ^ (β : ℝ)) +
      (2 * s * (M + 1) + 3 / s) * ((n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
        (n * (2 * (2 * s * (M + 1) + 3 / s) *
          ((2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * s ^ (β : ℝ)))))))))

/-- Data hypothesis of the GT core estimate: for `H ⊆ B(0, 3)` on which `∇Ê = DΨᵀ ∇F ∘ Ψ`, the data
`f_i = −Σₖ A_ik (∇Ê)_k` satisfy `sup ‖f‖ + [f]_β ≤ dataConst n β s M · NF` on `H`, where `NF` bounds
`‖∇F‖` and `[∇F]_β` globally. -/
theorem data_chart_c0beta {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M r : ℝ} (β : ℝ≥0)
    (hs : 0 < s) (hM : 0 < M) (hs3 : s * 3 ≤ r)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    (hHol : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    (F : E n → ℝ) {NF : ℝ} (hNF0 : 0 ≤ NF) (hFs : ∀ x, ‖gradient F x‖ ≤ NF)
    (hFh : ∀ x y, ‖gradient F x - gradient F y‖ ≤ NF * dist x y ^ (β : ℝ))
    (Ê : E n → ℝ) {H : Set (E n)} (hH3 : H ⊆ Metric.ball (0 : E n) 3)
    (hÊ : ∀ z ∈ H, gradient Ê z = ContinuousLinearMap.adjoint (fderiv ℝ (chart a Q K b s M) z)
      (gradient F (chart a Q K b s M z))) :
    (⨆ x : H, ENNReal.ofReal ‖(WithLp.toLp 2 (fun i => -∑ k,
        coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x * gradient Ê x k) : E n)‖) +
      eHolderNorm β (fun x : H => (WithLp.toLp 2 (fun i => -∑ k,
        coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x * gradient Ê x k) : E n)) ≤
      ENNReal.ofReal (dataConst n β s M * NF) := by
  have hL0 : 0 < 2 * s * (M + 1) + 3 / s := by positivity
  have hAs : ∀ x ∈ H, ∀ i k, |coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x| ≤
      (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n * (n * (2 * s * (M + 1) + 3 / s) ^ 2) :=
    fun x hx i k => (coeffA_chart_bounds a Q K b hs hM hs3 hbC hbL (hH3 hx)).2 i k
  have hAh : ∀ x ∈ H, ∀ y ∈ H, ∀ i k,
      |coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x -
        coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k y| ≤
      (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
        (n * (2 * (2 * s * (M + 1) + 3 / s) *
          ((2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * s ^ (β : ℝ)))))) * dist x y ^ (β : ℝ) := by
    intro x hx y hy i k
    refine (coeffA_chart_holder a Q K b β hs hM hs3 hbC hbL hHol (hH3 hx) (hH3 hy) i k).trans
      (le_of_eq ?_)
    rw [Real.mul_rpow hs.le dist_nonneg]
    ring
  have hgs : ∀ x ∈ H, ‖gradient Ê x‖ ≤ (2 * s * (M + 1) + 3 / s) * NF := fun x hx => by
    rw [hÊ x hx]
    exact (lift_gradient_bounds a Q K b β hs hM hs3 hbC hbL hHol F hNF0 hFs hFh (hH3 hx)
      (hH3 hx)).1
  have hgh : ∀ x ∈ H, ∀ y ∈ H, ‖gradient Ê x - gradient Ê y‖ ≤
      ((s * (M * s ^ (β : ℝ)) + (2 * s * (M + 1) + 3 / s) *
        (2 * s * (M + 1) + 3 / s) ^ (β : ℝ)) * NF) * dist x y ^ (β : ℝ) := by
    intro x hx y hy
    rw [hÊ x hx, hÊ y hy]
    refine (lift_gradient_bounds a Q K b β hs hM hs3 hbC hbL hHol F hNF0 hFs hFh (hH3 hx)
      (hH3 hy)).2.trans (le_of_eq ?_)
    rw [Real.mul_rpow hs.le dist_nonneg, Real.mul_rpow hL0.le dist_nonneg]
    ring
  have hfd := fun i => flux_data_pointwise (S := H) (coeffA (chart a Q K b s M)
    (chartInv a Q K b s M)) (gradient Ê) hAs hAh hgs hgh i
  have hKA : 0 ≤ (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
      (n * (2 * s * (M + 1) + 3 / s) ^ 2) := by positivity
  have hHA : 0 ≤ (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
      (n * (2 * (2 * s * (M + 1) + 3 / s) *
        ((2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * s ^ (β : ℝ)))))) := by positivity
  set L := 2 * s * (M + 1) + 3 / s with hLdef
  set KA := (n.factorial : ℝ) * L ^ n * (n * L ^ 2) with hKAdef
  set HA := (n.factorial : ℝ) * L ^ n * (n * (2 * L * (L ^ 2 * (s * (M * s ^ (β : ℝ)))))) with hHAdef
  set X := s * (M * s ^ (β : ℝ)) + L * L ^ (β : ℝ) with hXdef
  have hX : 0 ≤ X := by positivity
  have hsup : ∀ x ∈ H, ‖(WithLp.toLp 2 (fun i => -∑ k,
      coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x * gradient Ê x k) : E n)‖ ≤
      n * (n * (KA * (L * NF))) := by
    intro x hx
    refine (norm_toLp_le_sum_abs _).trans ?_
    calc ∑ i, |-∑ k, coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x * gradient Ê x k|
        ≤ ∑ _i : Fin n, n * (KA * (L * NF)) := Finset.sum_le_sum fun i _ => (hfd i).1 x hx
      _ = n * (n * (KA * (L * NF))) := by simp
  have hhol : ∀ x ∈ H, ∀ y ∈ H,
      ‖(WithLp.toLp 2 (fun i => -∑ k,
        coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x * gradient Ê x k) : E n) -
      (WithLp.toLp 2 (fun i => -∑ k,
        coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k y * gradient Ê y k) : E n)‖ ≤
      (n * (n * (KA * (X * NF) + L * NF * HA))) * dist x y ^ (β : ℝ) := by
    intro x hx y hy
    rw [← WithLp.toLp_sub]
    refine (norm_toLp_le_sum_abs _).trans ?_
    calc ∑ i, |((fun i => -∑ k, coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x *
            gradient Ê x k) - (fun i => -∑ k, coeffA (chart a Q K b s M) (chartInv a Q K b s M)
              i k y * gradient Ê y k)) i|
        ≤ ∑ _i : Fin n, n * (KA * (X * NF) + L * NF * HA) * dist x y ^ (β : ℝ) :=
          Finset.sum_le_sum fun i _ => (hfd i).2 x hx y hy
      _ = (n * (n * (KA * (X * NF) + L * NF * HA))) * dist x y ^ (β : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  refine (vec_c0beta_le_of_pointwise β _ (by positivity) (by positivity) hsup hhol).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  unfold dataConst
  rw [← hLdef, ← hKAdef, ← hHAdef, ← hXdef]
  ring

end PaperFormalization.Internal.GT836V11

end
