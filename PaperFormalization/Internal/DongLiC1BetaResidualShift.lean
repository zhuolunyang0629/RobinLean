module

public import PaperFormalization.Internal.DongLiC1BetaShift
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! C¹,β geometry for the Dong–Li chart and identity-coefficient assumptions. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators
namespace PaperFormalization.Internal

theorem dongli_c1beta_norm_le_components {d : ℕ} (q : dongli_Y d) :
    ‖q‖ ≤ ‖q.ofLp.1‖ + |q.ofLp.2| := by
  have he : q = WithLp.toLp 2 (q.ofLp.1, (0 : ℝ)) + WithLp.toLp 2 (0, q.ofLp.2) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp
  calc
    ‖q‖ = ‖WithLp.toLp 2 (q.ofLp.1, (0 : ℝ)) + WithLp.toLp 2 (0, q.ofLp.2)‖ := congrArg norm he
    _ ≤ ‖WithLp.toLp 2 (q.ofLp.1, (0 : ℝ))‖ + ‖WithLp.toLp 2 (0, q.ofLp.2)‖ := norm_add_le _ _
    _ = _ := by simp

/-- The shifted-cylinder argument for a tangent-linear defining function with a Hölder error. -/
theorem dongli_c1beta_residual_shift {d : ℕ} (Ω : dongli_O d) (x : dongli_E d)
    (Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d) (g : dongli_E d → ℝ)
    (β : ℝ≥0) (M K ρ r : ℝ) (hM : 1 ≤ M) (hK : 0 < K) (hr : 0 < r)
    (hchart : ∀ w, ‖w‖ < ρ →
      (x + w ∈ (Ω : Set (dongli_E d)) ↔ g w < (Q w).ofLp.2) ∧
      |g w| ≤ K * ‖w‖ ^ (1 + (β : ℝ)))
    (hsmall : 4 * M * r < ρ)
    (hδM : 2 * (K * (4 * M) ^ (1 + (β : ℝ)) * r ^ (1 + (β : ℝ))) < M * r) :
    let δ := K * (4 * M) ^ (1 + (β : ℝ)) * r ^ (1 + (β : ℝ))
    let o := x + Q.symm (WithLp.toLp 2 (0, δ))
    let y := fun z => (Q (z - o)).ofLp
    (y x).1 = 0 ∧ -(M * r) < (y x).2 ∧ (y x).2 ≤ 0 ∧
    (∀ z, ‖(y z).1‖ < r → 0 < (y z).2 → (y z).2 < M * r →
      z ∈ (Ω : Set (dongli_E d))) ∧
    (∀ z, ‖(y z).1‖ < r → -(2 * M * r) < (y z).2 →
      (y z).2 < -(M * r) → z ∉ (Ω : Set (dongli_E d))) ∧
    volume {z : dongli_E d | z ∈ (Ω : Set (dongli_E d)) ∧ ‖(y z).1‖ < r ∧
      -(M * r) < (y z).2 ∧ (y z).2 < 0} ≤
      volume (Metric.ball (0 : dongli_E (d - 1)) r) * ENNReal.ofReal (2 * δ) := by
  let δ := K * (4 * M) ^ (1 + (β : ℝ)) * r ^ (1 + (β : ℝ))
  let o := x + Q.symm (WithLp.toLp 2 (0, δ))
  let y := fun z => (Q (z - o)).ofLp
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hMr : 0 < M * r := mul_pos (by linarith only [hM]) hr
  have hrM : r ≤ M * r := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hr.le
  have hyx : y x = (0, -δ) := by
    dsimp only [y, o]
    rw [dongli_c1beta_shift_coordinates]
    simp
  have hgood (z : dongli_E d) (ha : ‖(y z).1‖ < r)
      (ht : -(2 * M * r) < (y z).2) (ht' : (y z).2 < M * r) :
      (z ∈ (Ω : Set (dongli_E d)) ↔ g (z - x) < δ + (y z).2) ∧ |g (z - x)| ≤ δ := by
    have hcoords : (Q (z - x)).ofLp = ((y z).1, δ + (y z).2) := by
      dsimp only [y, o]
      rw [dongli_c1beta_shift_coordinates]
      apply Prod.ext
      · rfl
      · dsimp only
        ring
    have habs : |(y z).2| < 2 * M * r := by
      rw [abs_lt]
      constructor
      · exact ht
      · linarith only [ht', hMr]
    have hnorm : ‖z - x‖ < 4 * M * r := by
      have hh := dongli_c1beta_norm_le_components (Q (z - x))
      rw [Q.norm_map, hcoords] at hh
      dsimp only at hh
      have hadd := abs_add_le δ (y z).2
      rw [abs_of_nonneg hδ] at hadd
      change 2 * δ < M * r at hδM
      linarith only [hh, hadd, ha, habs, hδM, hrM, hMr]
    have hc := hchart (z - x) (hnorm.trans hsmall)
    have hmem : (z ∈ (Ω : Set (dongli_E d)) ↔ g (z - x) < δ + (y z).2) := by
      have hz : x + (z - x) = z := by abel
      simpa only [hz, hcoords] using hc.1
    refine ⟨hmem, hc.2.trans ?_⟩
    calc
      K * ‖z - x‖ ^ (1 + (β : ℝ)) ≤ K * (4 * M * r) ^ (1 + (β : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm.le (by positivity)) hK.le
      _ = δ := by
        rw [Real.mul_rpow (by linarith only [hM] : (0 : ℝ) ≤ 4 * M) hr.le]
        dsimp only [δ]
        ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (y x).1 = 0
    rw [hyx]
  · change -(M * r) < (y x).2
    rw [hyx]
    dsimp only
    change 2 * δ < M * r at hδM
    linarith only [hδM, hδ]
  · change (y x).2 ≤ 0
    rw [hyx]
    exact neg_nonpos.mpr hδ
  · intro z ha ht ht'
    have hg := hgood z ha (by linarith only [ht, hMr]) ht'
    apply hg.1.2
    have hb := (abs_le.mp hg.2).2
    linarith only [hb, ht]
  · intro z ha ht ht' hz
    have hg := hgood z ha ht (by linarith only [ht', hMr])
    have hm := hg.1.1 hz
    have hb := (abs_le.mp hg.2).1
    change 2 * δ < M * r at hδM
    linarith only [hm, hb, ht', hδM]
  · apply dongli_c1beta_strip_volume_le o Q
    intro z hz
    have hg := hgood z hz.2.1 (by linarith only [hz.2.2.1, hMr])
      (by linarith only [hz.2.2.2, hMr])
    have hm := hg.1.1 hz.1
    have hb := (abs_le.mp hg.2).1
    exact ⟨hz.2.1, by linarith only [hm, hb], hz.2.2.2⟩
end PaperFormalization.Internal

end
