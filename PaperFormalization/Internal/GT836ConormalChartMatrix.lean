module

public import PaperFormalization.Internal.GT836ConormalChartCoord
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Conormal chart: quadratic form, ellipticity and conormal zero of the pulled-back matrix -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_quadratic_eq {n : ℕ} (J : ℝ) (a : Fin n → Fin n → ℝ) (ξ : Fin n → ℝ) :
    ∑ i, ∑ k, (J * ∑ l, a l i * a l k) * ξ i * ξ k = J * ∑ l, (∑ i, a l i * ξ i) ^ 2 := by
  have h1 : ∀ i k, (J * ∑ l, a l i * a l k) * ξ i * ξ k =
      ∑ l, J * ((a l i * ξ i) * (a l k * ξ k)) := by
    intro i k
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h2 : J * ∑ l, (∑ i, a l i * ξ i) ^ 2 =
      ∑ l, ∑ i, ∑ k, J * ((a l i * ξ i) * (a l k * ξ k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h2]
  simp_rw [h1]
  calc ∑ i, ∑ k, ∑ l, J * ((a l i * ξ i) * (a l k * ξ k))
      = ∑ i, ∑ l, ∑ k, J * ((a l i * ξ i) * (a l k * ξ k)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ k, J * ((a l i * ξ i) * (a l k * ξ k)) := Finset.sum_comm

theorem gt836_chart_sum_sq_lower {n : ℕ}
    (M B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hBM : ∀ x, B (M x) = x) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖ξ‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ l, (∑ i, (B (PiLp.single 2 l (1 : ℝ))) i * ξ i) ^ 2 := by
  set c : Fin n → ℝ := fun l => ∑ i, (B (PiLp.single 2 l (1 : ℝ))) i * ξ i with hc
  have hξ : ∀ i, ξ i = ∑ l, (M ξ) l * (B (PiLp.single 2 l (1 : ℝ))) i := by
    intro i
    have h := gt836_chart_apply_eq_sum B (M ξ) i
    rwa [hBM] at h
  have hsq : ‖ξ‖ ^ 2 = ∑ l, (M ξ) l * c l := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, ξ i ^ 2 = ∑ i, ξ i * ∑ l, (M ξ) l * (B (PiLp.single 2 l (1 : ℝ))) i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, ← hξ i]
      _ = ∑ l, (M ξ) l * c l := by
          simp only [hc, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  have hCS : (∑ l, (M ξ) l * c l) ^ 2 ≤ (∑ l, (M ξ) l ^ 2) * ∑ l, c l ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [← hsq, ← EuclideanSpace.real_norm_sq_eq] at hCS
  have hMξ : ‖M ξ‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖ξ‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm ξ) 2
  have hQ : 0 ≤ ∑ l, c l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  rcases (sq_nonneg ‖ξ‖).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · have h : ‖ξ‖ ^ 2 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 * (‖M‖ ^ 2 * ∑ l, c l ^ 2) := by
      calc ‖ξ‖ ^ 2 * ‖ξ‖ ^ 2 = (‖ξ‖ ^ 2) ^ 2 := by ring
        _ ≤ ‖M ξ‖ ^ 2 * ∑ l, c l ^ 2 := hCS
        _ ≤ (‖M‖ ^ 2 * ‖ξ‖ ^ 2) * ∑ l, c l ^ 2 := by gcongr
        _ = ‖ξ‖ ^ 2 * (‖M‖ ^ 2 * ∑ l, c l ^ 2) := by ring
    exact le_of_mul_le_mul_left h hpos

theorem gt836_chart_conormal_zero {n : ℕ} (j : Fin n)
    (M B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hBM : ∀ x, B (M x) = x) (hMB : ∀ x, M (B x) = x)
    (hu0 : ‖M (PiLp.single 2 j (1 : ℝ))‖ ≠ 0)
    (horth : ∀ z, inner ℝ (M z) (M (PiLp.single 2 j (1 : ℝ))) =
      z j * ‖M (PiLp.single 2 j (1 : ℝ))‖ ^ 2)
    (i : Fin n) (hij : i ≠ j) :
    ∑ l, (B (PiLp.single 2 l (1 : ℝ))) i * (B (PiLp.single 2 l (1 : ℝ))) j = 0 := by
  set u := M (PiLp.single 2 j (1 : ℝ))
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hBj : ∀ x, (B x) j = inner ℝ x u / ‖u‖ ^ 2 := by
    intro x
    have h := horth (B x)
    rw [hMB] at h
    rw [h]
    field_simp
  have hBu : B u = PiLp.single 2 j (1 : ℝ) := hBM _
  calc ∑ l, (B (PiLp.single 2 l (1 : ℝ))) i * (B (PiLp.single 2 l (1 : ℝ))) j
      = ∑ l, u l * (B (PiLp.single 2 l (1 : ℝ))) i / ‖u‖ ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hBj, EuclideanSpace.inner_single_left]
        simp only [map_one, one_mul]
        ring
    _ = (B u) i / ‖u‖ ^ 2 := by rw [gt836_chart_apply_eq_sum B u i, Finset.sum_div]
    _ = 0 := by
        rw [hBu]
        simp [hij]

end PaperFormalization.Internal

end
