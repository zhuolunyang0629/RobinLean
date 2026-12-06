module

public import PaperFormalization.Internal.GT836ConormalChartMatrix
public import PaperFormalization.Internal.GT836ConormalChartMap
public import PaperFormalization.Internal.GT836ConormalChartDet
public import PaperFormalization.Internal.GT836ConormalChartNorms

/-! # Conormal chart: ellipticity, Hölder bound and conormal zeros of the pulled-back matrix -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_matrix_props {n : ℕ} (j : Fin n) {β : ℝ≥0} {s L₀ H lam K : ℝ}
    (hL₀ : 0 < L₀) (hH : 0 ≤ H) (hlam : lam = 1 / (2 ^ n * L₀ ^ 2))
    (hK : L₀ ^ n * (n * 2 ^ 2) + (n * L₀ ^ (n - 1) * H * (n * 2 ^ 2) +
      L₀ ^ n * (n * (2 * 2 * (4 * H)))) ≤ K)
    {b : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ψ χ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hD : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖fderiv ℝ Ψ y‖ ≤ L₀)
    (hHo : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ‖fderiv ℝ Ψ y - fderiv ℝ Ψ y'‖ ≤ H * dist y y' ^ (β : ℝ))
    (hχD : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ‖fderiv ℝ χ (Ψ y)‖ ≤ 2)
    (hinv : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ∀ v,
      fderiv ℝ χ (Ψ y) (fderiv ℝ Ψ y v) = v ∧ fderiv ℝ Ψ y (fderiv ℝ χ (Ψ y) v) = v)
    (hχH : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      ‖fderiv ℝ χ (Ψ y) - fderiv ℝ χ (Ψ y')‖ ≤ 4 * H * dist y y' ^ (β : ℝ))
    (hdet : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
      1 / 2 ^ n ≤ |LinearMap.det (fderiv ℝ Ψ y).toLinearMap|)
    (hbnd : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, y j = 0 → ∀ v,
      fderiv ℝ Ψ y v = v + fderiv ℝ b y v • PiLp.single 2 j (1 : ℝ) - v j • gradient b y)
    (hgj : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, y j = 0 → (gradient b y) j = 0) :
    let A := fun i k y =>
      |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| *
        ∑ l : Fin n,
          ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) i *
          ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) k
    (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ k : Fin n, A i k y * ξ i * ξ k) ∧
    (∀ i k : Fin n,
      (⨆ x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, ENNReal.ofReal |A i k x|) +
        eHolderNorm β (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s => A i k x) ≤
        ENNReal.ofReal K) ∧
    (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s, y j = 0 →
      ∀ i : Fin n, i ≠ j → A i j y = 0 ∧ A j i y = 0) := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · intro y hy ξ
    set Mx := fderiv ℝ Ψ y with hMx
    set B := fderiv ℝ χ (Ψ y) with hB
    set J := |LinearMap.det Mx.toLinearMap| with hJ
    set Q := ∑ l, (∑ i, (B (PiLp.single 2 l (1 : ℝ))) i * ξ i) ^ 2 with hQ
    have hQl := gt836_chart_sum_sq_lower Mx B (fun x => (hinv y hy x).1) ξ
    have hM2 : ‖Mx‖ ^ 2 ≤ L₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD y hy) 2
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun l _ => sq_nonneg _
    have h1 : ‖ξ‖ ^ 2 ≤ L₀ ^ 2 * Q := hQl.trans (mul_le_mul_of_nonneg_right hM2 hQ0)
    have hJ1 := hdet y hy
    have heq : ∑ i : Fin n, ∑ k : Fin n, A i k y * ξ i * ξ k = J * Q :=
      gt836_chart_quadratic_eq J (fun l i => (B (PiLp.single 2 l (1 : ℝ))) i) (fun i => ξ i)
    rw [heq, hlam]
    have hL2 : 0 < L₀ ^ 2 := pow_pos hL₀ 2
    have h2 : ‖ξ‖ ^ 2 / L₀ ^ 2 ≤ Q := by
      rw [div_le_iff₀ hL2]
      linarith
    calc 1 / (2 ^ n * L₀ ^ 2) * ‖ξ‖ ^ 2 = 1 / 2 ^ n * (‖ξ‖ ^ 2 / L₀ ^ 2) := by ring
      _ ≤ J * Q := mul_le_mul hJ1 h2 (div_nonneg (sq_nonneg _) hL2.le) (abs_nonneg _)
  · intro i k
    have hJb : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
        |(|LinearMap.det (fderiv ℝ Ψ y).toLinearMap|)| ≤ L₀ ^ n := by
      intro y hy
      rw [abs_abs]
      exact (gt836_chart_abs_det_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (hD y hy) n)
    have hJh : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
        ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s,
        |(|LinearMap.det (fderiv ℝ Ψ y).toLinearMap|) -
          (|LinearMap.det (fderiv ℝ Ψ y').toLinearMap|)| ≤
          (n * L₀ ^ (n - 1) * H) * dist y y' ^ (β : ℝ) := by
      intro y hy y' hy'
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      refine (gt836_chart_abs_det_sub_le _ _ (hD y hy) (hD y' hy')).trans ?_
      have hc : 0 ≤ (n : ℝ) * L₀ ^ (n - 1) :=
        mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hL₀.le _)
      calc (n : ℝ) * L₀ ^ (n - 1) * ‖fderiv ℝ Ψ y - fderiv ℝ Ψ y'‖ ≤
            n * L₀ ^ (n - 1) * (H * dist y y' ^ (β : ℝ)) :=
            mul_le_mul_of_nonneg_left (hHo y hy y' hy') hc
        _ = _ := by ring
    obtain ⟨hsup, hhol⟩ := gt836_chart_entry_bounds
      (J := fun y => |LinearMap.det (fderiv ℝ Ψ y).toLinearMap|)
      (B := fun y => fderiv ℝ χ (Ψ y)) (hB := 4 * H)
      (pow_nonneg hL₀.le n) zero_le_two hJb hJh hχD hχH i k
    have hcJ : 0 ≤ L₀ ^ n * (n * 2 ^ 2) :=
      mul_nonneg (pow_nonneg hL₀.le n) (mul_nonneg (Nat.cast_nonneg n) (by norm_num))
    have hhJ : 0 ≤ n * L₀ ^ (n - 1) * H * (n * 2 ^ 2) + L₀ ^ n * (n * (2 * 2 * (4 * H))) := by
      have h1 : 0 ≤ (n : ℝ) * L₀ ^ (n - 1) * H :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hL₀.le _)) hH
      have h2 : 0 ≤ (n : ℝ) * (2 * 2 * (4 * H)) :=
        mul_nonneg (Nat.cast_nonneg n) (by linarith)
      exact add_nonneg (mul_nonneg h1 (mul_nonneg (Nat.cast_nonneg n) (by norm_num)))
        (mul_nonneg (pow_nonneg hL₀.le n) h2)
    exact (gt836_chart_norm0_le hcJ hhJ hsup hhol).trans (ENNReal.ofReal_le_ofReal hK)
  · intro y hy hyj i hij
    set Mx := fderiv ℝ Ψ y with hMx
    set B := fderiv ℝ χ (Ψ y) with hB
    have hMv := hbnd y hy hyj
    have horth : ∀ z, inner ℝ (Mx z) (Mx (PiLp.single 2 j (1 : ℝ))) =
        z j * ‖Mx (PiLp.single 2 j (1 : ℝ))‖ ^ 2 := fun z =>
      (gt836_chart_boundary_inner j (fderiv ℝ b y) (gradient b y)
        (gt836_chart_inner_gradient b y) (hgj y hy hyj) Mx hMv z).2
    have hu0 : ‖Mx (PiLp.single 2 j (1 : ℝ))‖ ≠ 0 := by
      intro h0
      have h1 : Mx (PiLp.single 2 j (1 : ℝ)) = 0 := norm_eq_zero.mp h0
      have h2 := (hinv y hy (PiLp.single 2 j (1 : ℝ))).1
      rw [← hMx, h1, map_zero] at h2
      have h3 := gt836_chart_single_norm (n := n) j
      rw [← h2, norm_zero] at h3
      exact zero_ne_one h3
    have hz := gt836_chart_conormal_zero j Mx B (fun x => (hinv y hy x).1)
      (fun x => (hinv y hy x).2) hu0 horth i hij
    have hz' : ∑ l, (B (PiLp.single 2 l (1 : ℝ))) j * (B (PiLp.single 2 l (1 : ℝ))) i = 0 := by
      rw [← hz]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    constructor
    · show |LinearMap.det Mx.toLinearMap| *
          ∑ l, (B (PiLp.single 2 l (1 : ℝ))) i * (B (PiLp.single 2 l (1 : ℝ))) j = 0
      rw [hz, mul_zero]
    · show |LinearMap.det Mx.toLinearMap| *
          ∑ l, (B (PiLp.single 2 l (1 : ℝ))) j * (B (PiLp.single 2 l (1 : ℝ))) i = 0
      rw [hz', mul_zero]

end PaperFormalization.Internal

end
