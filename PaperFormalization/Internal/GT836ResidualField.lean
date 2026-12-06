module

public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Internal.GT836ConormalChartNorms
public import PaperFormalization.Internal.GT836ConormalChartMap
public import PaperFormalization.Internal.GT836NormalLiftGeometry
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # V05c: the residual field (`gt836_residual_field_statement`)

`F_i = (if i = j then -q(Px) else 0) - ∑_k A_ik ∂_k w`. On the plane `P = id`, `∂w = -q e_j` and
`A_jj = 1`, `A_jk = 0`, so `F_j = 0`. On the closed upper half ball `P` maps into the plane piece and
is `1`-Lipschitz; `|F_i| ≤ sup|q| + n K Nw` and `[F_i]_β ≤ [q]_β + n (K [Dw]_β + [A]_β ‖Dw‖)`, giving
the constant `Nq + 3 n K Nw`. -/

set_option autoImplicit false

public section

open Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization in
/-- V05c, exactly `gt836_residual_field_statement`: with the lift jet `∂w = -q e_j` and `A_jj = 1`,
`A_jk = 0` on the plane, the normal component of `F` vanishes there and every component of `F` has
the explicit `C^β` bound `Nq + 3 n K Nw` on the closed upper half ball. -/
theorem gt836_residual_field :
  ∀ (n : ℕ) (j : Fin n) (β : ℝ≥0), 0 < β → β < 1 → ∀ (s : ℝ), 0 < s →
  let E := EuclideanSpace ℝ (Fin n)
  let P : E → E := fun x => WithLp.toLp 2 (fun i => if i = j then 0 else x i)
  let H : Set E := {x ∈ Metric.ball (0 : E) s | 0 ≤ x j}
  let T : Set E := {x ∈ Metric.ball (0 : E) s | x j = 0}
  ∀ (A : Fin n → Fin n → E → ℝ) (q w : E → ℝ) (K Nq Nw : ℝ),
  0 ≤ K → 0 ≤ Nq → 0 ≤ Nw →
  (∀ y ∈ T, A j j y = 1 ∧ ∀ k : Fin n, k ≠ j → A j k y = 0) →
  (∀ i k : Fin n, (⨆ x : Metric.ball (0 : E) s, ENNReal.ofReal |A i k x|) +
      eHolderNorm β (fun x : Metric.ball (0 : E) s => A i k x) ≤ ENNReal.ofReal K) →
  (⨆ x : T, ENNReal.ofReal |q x|) + eHolderNorm β (fun x : T => q x) ≤ ENNReal.ofReal Nq →
  ∀ (hw : ∀ x ∈ Metric.ball (0 : E) s, DifferentiableAt ℝ w x),
  ContDiffOn ℝ 1 w (Metric.ball (0 : E) s) →
  (∀ y ∈ T, ∀ i : Fin n,
    (fderiv ℝ w y) (PiLp.single 2 i (1 : ℝ)) = if i = j then -q y else 0) →
  Section2.section2C1BetaNorm β (Metric.ball (0 : E) s) ⟨w, hw⟩ ≤ ENNReal.ofReal Nw →
  let F := fun i x => (if i = j then -q (P x) else 0) - ∑ k, A i k x * (gradient w x) k
  (∀ y ∈ T, F j y = 0) ∧
  ∀ i : Fin n, (⨆ x : H, ENNReal.ofReal |F i x|) + eHolderNorm β (fun x : H => F i x) ≤
    ENNReal.ofReal (Nq + 3 * n * K * Nw) := by
  intro n j β hβ0 hβ1 s hs E P H T A q w K Nq Nw hK hNq hNw hAjet hA hq hw hwC hwjet hNwb F
  have hPeq : ∀ x : E, gt836_normalProjection n j x = P x := by
    intro x
    ext i
    rw [gt836_normalProjection_apply]
  have hPT : ∀ y ∈ T, P y = y := by
    intro y hy
    rw [← hPeq]
    exact gt836_normalProjection_eq_self n j y hy.2
  have hgrad : ∀ x : E, ∀ k : Fin n,
      (gradient w x) k = fderiv ℝ w x (PiLp.single 2 k (1 : ℝ)) :=
    fun x k => gt836_chart_gradient_apply w x k
  refine ⟨?_, ?_⟩
  · intro y hy
    show (if j = j then -q (P y) else 0) - ∑ k, A j k y * (gradient w y) k = 0
    have hjj : (if j = j then -q (P y) else (0 : ℝ)) = -q (P y) := by simp
    rw [hjj, hPT y hy]
    have hterm : ∀ k : Fin n, A j k y * (gradient w y) k = if k = j then -q y else 0 := by
      intro k
      rw [hgrad, hwjet y hy k]
      by_cases hk : k = j
      · subst hk
        simp [(hAjet y hy).1]
      · simp [hk]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  · intro i
    -- real bounds for `q` on the plane piece
    have hSqfin : (⨆ x : T, ENNReal.ofReal |q x|) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hq)
    have hHqfin : eHolderNorm β (fun x : T => q x) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hq)
    set a := (⨆ x : T, ENNReal.ofReal |q x|).toReal with ha
    set c := (eHolderNorm β (fun x : T => q x)).toReal with hc
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    have hac : a + c ≤ Nq := by
      rw [ha, hc, ← ENNReal.toReal_add hSqfin hHqfin]
      exact ENNReal.toReal_le_of_le_ofReal hNq hq
    have hqb : ∀ y ∈ T, |q y| ≤ a :=
      gt836_chart_le_of_iSup_le ha0 (g := fun x => |q x|) (by rw [ha, ENNReal.ofReal_toReal hSqfin])
    have hqh : ∀ y ∈ T, ∀ y' ∈ T, |q y - q y'| ≤ c * dist y y' ^ (β : ℝ) := by
      have h := gt836_chart_dist_le_of_eHolderNorm_le (f := q) (S := T) hc0
        (by rw [hc, ENNReal.ofReal_toReal hHqfin])
      intro y hy y' hy'
      simpa [Real.dist_eq] using h y hy y' hy'
    -- bounds for the coefficients
    have hAb : ∀ i k, ∀ x ∈ Metric.ball (0 : E) s, |A i k x| ≤ K := fun i k =>
      gt836_chart_le_of_iSup_le hK (g := fun x => |A i k x|) (le_self_add.trans (hA i k))
    have hAh : ∀ i k, ∀ x ∈ Metric.ball (0 : E) s, ∀ x' ∈ Metric.ball (0 : E) s,
        |A i k x - A i k x'| ≤ K * dist x x' ^ (β : ℝ) := by
      intro i k x hx x' hx'
      have h := gt836_chart_dist_le_of_eHolderNorm_le (f := A i k) hK (le_add_self.trans (hA i k))
      simpa [Real.dist_eq] using h x hx x' hx'
    -- bounds for the derivative of `w`
    simp only [Section2.section2C1BetaNorm, Section3.section3SupNorm,
      Section3.section3HolderSeminorm] at hNwb
    have hDb : ∀ x ∈ Metric.ball (0 : E) s, ‖fderiv ℝ w x‖ ≤ Nw :=
      gt836_chart_le_of_iSup_le hNw (g := fun x => ‖fderiv ℝ w x‖)
        ((le_add_self.trans le_self_add).trans hNwb)
    have hDh : ∀ x ∈ Metric.ball (0 : E) s, ∀ x' ∈ Metric.ball (0 : E) s,
        ‖fderiv ℝ w x - fderiv ℝ w x'‖ ≤ Nw * dist x x' ^ (β : ℝ) := by
      intro x hx x' hx'
      have h := gt836_chart_dist_le_of_eHolderNorm_le (f := fderiv ℝ w) hNw
        (le_add_self.trans hNwb)
      simpa [dist_eq_norm] using h x hx x' hx'
    have hdk : ∀ x ∈ Metric.ball (0 : E) s, ∀ k : Fin n, |(gradient w x) k| ≤ Nw := by
      intro x hx k
      rw [hgrad, ← Real.norm_eq_abs]
      refine ((fderiv ℝ w x).le_opNorm _).trans ?_
      rw [gt836_chart_single_norm, mul_one]
      exact hDb x hx
    have hdkh : ∀ x ∈ Metric.ball (0 : E) s, ∀ x' ∈ Metric.ball (0 : E) s, ∀ k : Fin n,
        |(gradient w x) k - (gradient w x') k| ≤ Nw * dist x x' ^ (β : ℝ) := by
      intro x hx x' hx' k
      rw [hgrad, hgrad, ← sub_apply, ← Real.norm_eq_abs]
      refine ((fderiv ℝ w x - fderiv ℝ w x').le_opNorm _).trans ?_
      rw [gt836_chart_single_norm, mul_one]
      exact hDh x hx x' hx'
    -- geometry of the half ball
    have hPH : ∀ x ∈ H, P x ∈ T := by
      intro x hx
      refine ⟨?_, by simp [P]⟩
      have h1 : x ∈ Metric.ball (0 : E) s := hx.1
      rw [mem_ball_zero_iff] at h1 ⊢
      rw [← hPeq]
      exact (gt836_normalProjection_norm_le n j x).trans_lt h1
    have hPd : ∀ x x' : E, dist (P x) (P x') ≤ dist x x' := by
      intro x x'
      rw [← hPeq, ← hPeq]
      simpa using (gt836_normalProjection_lipschitz n j).dist_le_mul x x'
    -- the pointwise bounds for `F i`
    have hsum_b : ∀ x ∈ H, |F i x| ≤ a + n * (K * Nw) := by
      intro x hx
      have hxB : x ∈ Metric.ball (0 : E) s := hx.1
      show |(if i = j then -q (P x) else 0) - ∑ k, A i k x * (gradient w x) k| ≤ _
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · split_ifs
        · rw [abs_neg]
          exact hqb _ (hPH x hx)
        · rw [abs_zero]
          exact ha0
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k, |A i k x * (gradient w x) k| ≤ ∑ _k : Fin n, K * Nw := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hAb i k x hxB) (hdk x hxB k) (abs_nonneg _) hK
          _ = n * (K * Nw) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_h : ∀ x ∈ H, ∀ x' ∈ H,
        |F i x - F i x'| ≤ (c + n * (2 * K * Nw)) * dist x x' ^ (β : ℝ) := by
      intro x hx x' hx'
      have hxB : x ∈ Metric.ball (0 : E) s := hx.1
      have hxB' : x' ∈ Metric.ball (0 : E) s := hx'.1
      set d := dist x x' ^ (β : ℝ) with hd
      have hd0 : 0 ≤ d := Real.rpow_nonneg dist_nonneg _
      show |((if i = j then -q (P x) else 0) - ∑ k, A i k x * (gradient w x) k) -
          ((if i = j then -q (P x') else 0) - ∑ k, A i k x' * (gradient w x') k)| ≤ _
      have hsplit : ((if i = j then -q (P x) else 0) - ∑ k, A i k x * (gradient w x) k) -
          ((if i = j then -q (P x') else 0) - ∑ k, A i k x' * (gradient w x') k) =
          ((if i = j then -q (P x) else 0) - (if i = j then -q (P x') else 0)) -
            ∑ k, (A i k x * (gradient w x) k - A i k x' * (gradient w x') k) := by
        rw [Finset.sum_sub_distrib]
        ring
      rw [hsplit, add_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · split_ifs
        · rw [neg_sub_neg, abs_sub_comm]
          refine (hqh _ (hPH x hx) _ (hPH x' hx')).trans ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg (hPd x x') β.coe_nonneg) hc0
        · rw [sub_self, abs_zero]
          exact mul_nonneg hc0 hd0
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k, |A i k x * (gradient w x) k - A i k x' * (gradient w x') k|
            ≤ ∑ _k : Fin n, 2 * K * Nw * d := by
              refine Finset.sum_le_sum fun k _ => ?_
              refine (gt836_chart_abs_mul_sub_le _ _ _ _).trans ?_
              have h1 := hAh i k x hxB x' hxB'
              have h2 := hdk x hxB k
              have h3 := hAb i k x' hxB'
              have h4 := hdkh x hxB x' hxB' k
              calc |A i k x - A i k x'| * |(gradient w x) k| +
                    |A i k x'| * |(gradient w x) k - (gradient w x') k|
                  ≤ (K * d) * Nw + K * (Nw * d) :=
                    add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hK hd0))
                      (mul_le_mul h3 h4 (abs_nonneg _) hK)
                _ = 2 * K * Nw * d := by ring
          _ = n * (2 * K * Nw) * d := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    calc (⨆ x : H, ENNReal.ofReal |F i x|) + eHolderNorm β (fun x : H => F i x)
        ≤ ENNReal.ofReal ((a + n * (K * Nw)) + (c + n * (2 * K * Nw))) :=
          gt836_chart_norm0_le (add_nonneg ha0 (by positivity))
            (add_nonneg hc0 (by positivity)) hsum_b hsum_h
      _ ≤ ENNReal.ofReal (Nq + 3 * n * K * Nw) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [hac]

end PaperFormalization.Internal

end
