module

public import PaperFormalization.Internal.Section5AffineForcingArith
public import PaperFormalization.Internal.Section5AffineForcingCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Core of the affine forcing bounds (Section 5)

The pointwise estimate for the coefficient triple `(A, b, bn)` abstracted from
`section5AffineCoefficients`: the cancellations of the constants, the Taylor–Hölder bound of the
interior traces, the quadratic normal factor, and the two branches `μγ ≠ 1` and `μγ = 1`. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem section5_af_ite_zero {α : Type*} (a b : α) : (if (0 : Fin 2) = 0 then a else b) = a :=
  by simp

theorem section5_af_ite_one {α : Type*} (a b : α) : (if (1 : Fin 2) = 0 then a else b) = b :=
  by simp

theorem section5_af_core (d : ℕ) (R μ γ k₀ K ε Aq BX C A bn : ℝ) (σ β : ℝ≥0)
    (hR : 0 < R) (hγ : 0 < γ) (hβσ : β ≤ σ) (hσ1 : σ < 1) (hk₀ : 0 < k₀) (hK : 0 ≤ K)
    (hAq : 0 ≤ Aq) (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (h : Fin 2 → section4C2Graph d R) (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin 2 → ℝ) (b : EuclideanSpace ℝ (Fin d)) (hk : ∀ i, k₀ ≤ k i)
    (hh : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0)
    (hhn : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hgap : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ‖gradient (h 0).val t - gradient (h 1).val t - (2 * μ) • t‖ ≤ Aq * ‖t‖ ^ (1 + (σ : ℝ)))
    (hgc : ∀ i, ContDiffOn ℝ 1 (g i) (Metric.ball 0 R))
    (hgn : ∀ i, section3SupNorm (Metric.ball 0 R) (fderiv ℝ (g i)) +
      section3HolderSeminorm β (Metric.ball 0 R) (fderiv ℝ (g i)) ≤ ENNReal.ofReal (K / k i))
    (n1 : g 0 0 - A - bn * (ε / 2) - γ * bn = 0)
    (n2 : g 1 0 - A + bn * (ε / 2) + γ * bn = 0)
    (n3 : μ * γ ≠ 1 → gradient (g 0) 0 + gradient (g 1) 0 + (2 * (μ * γ - 1)) • b = 0)
    (n4 : μ * γ = 1 → b = 0)
    (hb : ‖b‖ ≤ K / (k₀ * |μ * γ - 1|)) (hbn : |bn| ≤ K / γ)
    (hBX : K / k₀ * (1 + R ^ (β : ℝ)) * R + K + K / (k₀ * |μ * γ - 1|) * R +
      K / γ * (M 0 + M 1) * R ^ 2 ≤ BX)
    (hC1 : γ⁻¹ * (2 * (K / k₀) + K / γ * (M 0 + M 1) * R ^ (1 - (β : ℝ)) +
      γ * (K / (k₀ * |μ * γ - 1|)) * Aq * R ^ ((σ : ℝ) - β) +
      (M 0 ^ 2 + M 1 ^ 2) / 2 * BX * R ^ (1 - (β : ℝ))) ≤ C)
    (hC2 : γ⁻¹ * K * (1 + R ^ (β : ℝ)) ≤ C)
    (hC3 : γ⁻¹ * (K / γ * (M 0 + M 1) + (M 0 ^ 2 + M 1 ^ 2) / 2 * BX) ≤ C) :
    let scale : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun i t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
    let gNew : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun i t => g i t - A - inner ℝ b t -
      bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
      γ * ((if i = 0 then -inner ℝ b (gradient (h i).val t) + bn
        else inner ℝ b (gradient (h i).val t) - bn) / scale i t)
    let G₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun t =>
      -γ⁻¹ * scale 0 t * gNew 0 t - γ⁻¹ * scale 1 t * gNew 1 t
    let Gcrit : EuclideanSpace ℝ (Fin d) → ℝ := fun t =>
      -γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0)
    ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      (μ * γ ≠ 1 → |G₂ t| ≤ C * ‖t‖ ^ (1 + (β : ℝ))) ∧
      (μ * γ = 1 → |Gcrit t| ≤ C * (1 / k 0 + 1 / k 1) * ‖t‖ ∧
        |G₂ t - Gcrit t| ≤ C * ‖t‖ ^ 2) := by
  intro scale gNew G₂ Gcrit t ht
  have hP : ‖t‖ < R := mem_ball_zero_iff.1 ht
  have hP0 : 0 ≤ ‖t‖ := norm_nonneg t
  have hR0 : 0 ≤ R := hR.le
  have hM0 := hM 0
  have hM1 := hM 1
  have hkpos : ∀ i, 0 < k i := fun i => lt_of_lt_of_le hk₀ (hk i)
  have hKk : ∀ i, K / k i ≤ K / k₀ := fun i => div_le_div_of_nonneg_left hK hk₀ (hk i)
  have jet := fun i => section5_af_g_jet β (g i) hR hK (hkpos i) (hgc i) (hgn i)
  have hKd0 : 0 ≤ K / k₀ := div_nonneg hK hk₀.le
  have hBb0 : 0 ≤ K / (k₀ * |μ * γ - 1|) := by positivity
  have hBn0 : 0 ≤ K / γ := by positivity
  have hRb0 : 0 ≤ R ^ (β : ℝ) := Real.rpow_nonneg hR0 _
  have hBX0 : 0 ≤ BX := le_trans (by positivity) hBX
  have hv : ∀ i, |(h i).val t| ≤ M i * ‖t‖ ^ 2 := fun i =>
    section5_af_val_le σ (h i) (hM i) (hhn i) (hh i).2 (hh i).1 ht
  have hgr : ∀ i, ‖fderiv ℝ (h i).val t‖ ≤ M i * ‖t‖ := fun i =>
    section5_af_grad_le σ (h i) (hM i) (hhn i) (hh i).2 ht
  have hs : ∀ i, 1 ≤ scale i t ∧ |scale i t - 1| ≤ M i ^ 2 / 2 * ‖t‖ ^ 2 := by
    intro i
    obtain ⟨s1, s2⟩ := section5_af_scale_bounds ‖fderiv ℝ (h i).val t‖
    have hsd : scale i t = Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2) := rfl
    rw [hsd]
    refine ⟨s1, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    have := pow_le_pow_left₀ (norm_nonneg _) (hgr i) 2
    rw [mul_pow] at this
    linarith
  have hMi : ∀ i, M i ≤ M 0 + M 1 := Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩
  obtain ⟨X0, hX0⟩ : ∃ x : ℝ, x = g 0 t - A - inner ℝ b t - bn * (ε / 2 + (h 0).val t) :=
    ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ x : ℝ, x = g 1 t - A - inner ℝ b t - bn * (-ε / 2 + (h 1).val t) :=
    ⟨_, rfl⟩
  have hX0e : X0 = (g 0 t - g 0 0) + γ * bn + (-inner ℝ b t) + (-(bn * (h 0).val t)) := by
    rw [hX0]; linarith [n1]
  have hX1e : X1 = (g 1 t - g 1 0) + (-(γ * bn)) + (-inner ℝ b t) + (-(bn * (h 1).val t)) := by
    rw [hX1]; linarith [n2]
  have hgd : ∀ i, |g i t - g i 0| ≤ K / k₀ * (1 + R ^ (β : ℝ)) * R := fun i =>
    ((jet i).2.2 t ht).trans (mul_le_mul (mul_le_mul_of_nonneg_right (hKk i)
      (by positivity)) hP.le hP0 (by positivity))
  have hbt : |inner ℝ b t| ≤ K / (k₀ * |μ * γ - 1|) * R :=
    (abs_real_inner_le_norm b t).trans (mul_le_mul hb hP.le hP0 hBb0)
  have hgb : |γ * bn| ≤ K := by
    rw [abs_mul, abs_of_pos hγ]
    calc γ * |bn| ≤ γ * (K / γ) := mul_le_mul_of_nonneg_left hbn hγ.le
      _ = K := by field_simp
  have hbh : ∀ i, |bn * (h i).val t| ≤ K / γ * (M 0 + M 1) * R ^ 2 := by
    intro i
    rw [abs_mul]
    calc |bn| * |(h i).val t| ≤ K / γ * (M i * ‖t‖ ^ 2) :=
          mul_le_mul hbn (hv i) (abs_nonneg _) hBn0
      _ ≤ K / γ * ((M 0 + M 1) * R ^ 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hMi i) (pow_le_pow_left₀ hP0 hP.le 2) (by positivity) (by linarith)) hBn0
      _ = _ := by ring
  have hXb0 : |X0| ≤ BX := by
    have := section5_af_abs4 (B₁ := K / k₀ * (1 + R ^ (β : ℝ)) * R) (B₂ := K)
      (B₃ := K / (k₀ * |μ * γ - 1|) * R) (B₄ := K / γ * (M 0 + M 1) * R ^ 2) hX0e (hgd 0) hgb
      (by rw [abs_neg]; exact hbt) (by rw [abs_neg]; exact hbh 0)
    linarith
  have hXb1 : |X1| ≤ BX := by
    have := section5_af_abs4 (B₁ := K / k₀ * (1 + R ^ (β : ℝ)) * R) (B₂ := K)
      (B₃ := K / (k₀ * |μ * γ - 1|) * R) (B₄ := K / γ * (M 0 + M 1) * R ^ 2) hX1e (hgd 1)
      (by rw [abs_neg]; exact hgb) (by rw [abs_neg]; exact hbt) (by rw [abs_neg]; exact hbh 1)
    linarith
  have hZ : |(scale 0 t - 1) * X0 + (scale 1 t - 1) * X1| ≤
      (M 0 ^ 2 + M 1 ^ 2) / 2 * BX * ‖t‖ ^ 2 := by
    have e0 : |(scale 0 t - 1) * X0| ≤ M 0 ^ 2 / 2 * ‖t‖ ^ 2 * BX := by
      rw [abs_mul]; exact mul_le_mul (hs 0).2 hXb0 (abs_nonneg _) (by positivity)
    have e1 : |(scale 1 t - 1) * X1| ≤ M 1 ^ 2 / 2 * ‖t‖ ^ 2 * BX := by
      rw [abs_mul]; exact mul_le_mul (hs 1).2 hXb1 (abs_nonneg _) (by positivity)
    have := abs_add_le ((scale 0 t - 1) * X0) ((scale 1 t - 1) * X1)
    linarith
  have hG2 : G₂ t = -γ⁻¹ * ((X0 + X1 + γ * (inner ℝ b (gradient (h 0).val t) -
      inner ℝ b (gradient (h 1).val t))) + ((scale 0 t - 1) * X0 + (scale 1 t - 1) * X1)) := by
    have := section5_af_G2_identity γ (scale 0 t) (scale 1 t) X0 X1
      (inner ℝ b (gradient (h 0).val t)) (inner ℝ b (gradient (h 1).val t)) bn hγ.ne'
      (lt_of_lt_of_le one_pos (hs 0).1).ne' (lt_of_lt_of_le one_pos (hs 1).1).ne'
    rw [← this, hX0, hX1]
    simp only [G₂, gNew, section5_af_ite_one, ↓reduceIte]
  refine ⟨fun hne => ?_, fun hc => ?_⟩
  · have lin := section5_af_linear (gradient (g 0) 0) (gradient (g 1) 0) b t
      (2 * (μ * γ - 1)) (n3 hne)
    rw [section5_af_inner_gradient, section5_af_inner_gradient] at lin
    have hΔ : inner ℝ b (gradient (h 0).val t) - inner ℝ b (gradient (h 1).val t) =
        inner ℝ b (gradient (h 0).val t - gradient (h 1).val t - (2 * μ) • t) +
          (2 * μ) * inner ℝ b t := by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right]; ring
    have hY : X0 + X1 + γ * (inner ℝ b (gradient (h 0).val t) -
          inner ℝ b (gradient (h 1).val t)) =
        (g 0 t - g 0 0 - fderiv ℝ (g 0) 0 t) + (g 1 t - g 1 0 - fderiv ℝ (g 1) 0 t) -
          bn * ((h 0).val t + (h 1).val t) +
          γ * inner ℝ b (gradient (h 0).val t - gradient (h 1).val t - (2 * μ) • t) := by
      rw [hX0e, hX1e, hΔ]; linear_combination lin
    have hp : |inner ℝ b (gradient (h 0).val t - gradient (h 1).val t - (2 * μ) • t)| ≤
        K / (k₀ * |μ * γ - 1|) * (Aq * ‖t‖ ^ (1 + (σ : ℝ))) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hb (hgap t ht) (norm_nonneg _) hBb0)
    have hT : ∀ i, |g i t - g i 0 - fderiv ℝ (g i) 0 t| ≤ K / k₀ * ‖t‖ ^ (1 + (β : ℝ)) :=
      fun i => ((jet i).2.1 t ht).trans (mul_le_mul_of_nonneg_right (hKk i)
        (Real.rpow_nonneg hP0 _))
    rw [hG2, hY]
    refine (section5_af_noncrit_arith hγ hP0 hP.le NNReal.zero_le_coe (by exact_mod_cast hβσ)
      hKd0 hBn0 hBb0 hAq hM0 hM1 hBX0 (by exact_mod_cast hσ1.le) (hT 0) (hT 1) hbn (hv 0)
      (hv 1) hp hZ).trans ?_
    exact mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hP0 _)
  · have hb0 := n4 hc
    subst hb0
    have key : X0 + X1 + γ * (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (gradient (h 0).val t) -
        inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (gradient (h 1).val t)) =
        (g 0 t - g 0 0 + g 1 t - g 1 0) - bn * ((h 0).val t + (h 1).val t) := by
      rw [hX0, hX1]; simp only [inner_zero_left]; linarith [n1, n2]
    have hGc : Gcrit t = -γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0) := rfl
    have hγi : 0 < γ⁻¹ := inv_pos.2 hγ
    constructor
    · rw [hGc, abs_mul, abs_neg, abs_of_pos hγi]
      have h0 := abs_le.1 ((jet 0).2.2 t ht)
      have h1 := abs_le.1 ((jet 1).2.2 t ht)
      have hsum : |g 0 t - g 0 0 + g 1 t - g 1 0| ≤
          K / k 0 * (1 + R ^ (β : ℝ)) * ‖t‖ + K / k 1 * (1 + R ^ (β : ℝ)) * ‖t‖ :=
        abs_le.2 ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩
      calc γ⁻¹ * |g 0 t - g 0 0 + g 1 t - g 1 0|
          ≤ γ⁻¹ * (K / k 0 * (1 + R ^ (β : ℝ)) * ‖t‖ + K / k 1 * (1 + R ^ (β : ℝ)) * ‖t‖) :=
            mul_le_mul_of_nonneg_left hsum hγi.le
        _ = (γ⁻¹ * K * (1 + R ^ (β : ℝ))) * (1 / k 0 + 1 / k 1) * ‖t‖ := by ring
        _ ≤ C * (1 / k 0 + 1 / k 1) * ‖t‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2
              (add_nonneg (by have := hkpos 0; positivity) (by have := hkpos 1; positivity))) hP0
    · have e : G₂ t - Gcrit t = γ⁻¹ * (bn * ((h 0).val t + (h 1).val t) -
          ((scale 0 t - 1) * X0 + (scale 1 t - 1) * X1)) := by
        rw [hG2, hGc, key]; ring
      have hH : |(h 0).val t + (h 1).val t| ≤ (M 0 + M 1) * ‖t‖ ^ 2 :=
        (abs_add_le _ _).trans (by linarith [hv 0, hv 1])
      have hbH : |bn * ((h 0).val t + (h 1).val t)| ≤ K / γ * ((M 0 + M 1) * ‖t‖ ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hbn hH (abs_nonneg _) hBn0
      have hin : |bn * ((h 0).val t + (h 1).val t) -
          ((scale 0 t - 1) * X0 + (scale 1 t - 1) * X1)| ≤
          (K / γ * (M 0 + M 1) + (M 0 ^ 2 + M 1 ^ 2) / 2 * BX) * ‖t‖ ^ 2 := by
        have := abs_sub (bn * ((h 0).val t + (h 1).val t))
          ((scale 0 t - 1) * X0 + (scale 1 t - 1) * X1)
        linarith [hbH, hZ]
      rw [e, abs_mul, abs_of_pos hγi]
      calc γ⁻¹ * |_| ≤ γ⁻¹ * ((K / γ * (M 0 + M 1) + (M 0 ^ 2 + M 1 ^ 2) / 2 * BX) * ‖t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hin hγi.le
        _ = (γ⁻¹ * (K / γ * (M 0 + M 1) + (M 0 ^ 2 + M 1 ^ 2) / 2 * BX)) * ‖t‖ ^ 2 := by ring
        _ ≤ C * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_right hC3 (by positivity)

end PaperFormalization.Internal

end
