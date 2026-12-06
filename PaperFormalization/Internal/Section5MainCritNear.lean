module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Scale
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-! # Theorem 1.1, critical case: near-centre arithmetic and near/far assembly

At a centre with `ξ = (Q(x₀−a))'`, `r = √q/4`, `ρ_m = ‖ξ‖ + 2r ∈ [2r, 6r]`:
`log(R/ρ_m) ≤ log(2R/√q) ≤ |log 2R| + |log q|`, so the first estimate of Theorem 3.1 with the critical profile
gives `|∇V(x₀)| ≤ C (1 + κ|log q|)` (`κ ≤ κ₀` absorbs `κ|log 2R|`). Far centres
(`‖ξ‖ ≥ R/16`) use `|∇V| ≤ K_N q^{−τ/2} ≤ K_N (R/16)^{−τ}`. -/

set_option autoImplicit false

public section

open Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- Near-centre arithmetic for the critical profile. -/
theorem section5_crit_near_arith {d : ℕ} {ε R C₁ C5 CΦ L K κ κ₀ P G : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) (hρR : ‖ξ‖ + 2 * section3Scale ε ξ < R)
    (hC₁ : 0 ≤ C₁) (hC5 : 0 ≤ C5) (hCΦ : 0 ≤ CΦ) (hL : 0 ≤ L) (hK : 0 ≤ K) (hκ : 0 ≤ κ)
    (hκ₀ : κ ≤ κ₀)
    (hP : P ≤ CΦ * (‖ξ‖ + 2 * section3Scale ε ξ) *
      (1 + κ * Real.log (R / (‖ξ‖ + 2 * section3Scale ε ξ))))
    (hG : G ≤ C₁ * (C5 * (P + L * section3Scale ε ξ ^ ((1 : ℝ≥0) : ℝ)) / section3Scale ε ξ + K)) :
    G ≤ C₁ * (C5 * (6 * CΦ * (1 + κ₀ * |Real.log (2 * R)|) + L) + K) *
      (1 + κ * |Real.log (ε + ‖ξ‖ ^ 2)|) := by
  generalize hrdef : section3Scale ε ξ = r at hG hP hρR
  have hr : r = Real.sqrt (ε + ‖ξ‖ ^ 2) / 4 := by rw [← hrdef]; rfl
  have hq : 0 < ε + ‖ξ‖ ^ 2 := by positivity
  have hsq : 0 < Real.sqrt (ε + ‖ξ‖ ^ 2) := Real.sqrt_pos.2 hq
  have hr0 : 0 < r := by rw [hr]; positivity
  have hξr : ‖ξ‖ ≤ 4 * r := by
    have h1 : Real.sqrt (‖ξ‖ ^ 2) ≤ Real.sqrt (ε + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_sq (norm_nonneg ξ)] at h1
    rw [hr]; linarith
  have hR : 0 < R := by linarith [norm_nonneg ξ]
  have hρm0 : 0 < ‖ξ‖ + 2 * r := by positivity
  have hρm6 : ‖ξ‖ + 2 * r ≤ 6 * r := by linarith
  have hlog0 : 0 ≤ Real.log (R / (‖ξ‖ + 2 * r)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hρm0]; linarith)
  have hlog1 : Real.log (R / (‖ξ‖ + 2 * r)) ≤ Real.log (R / (2 * r)) :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left hR.le (by positivity) (by linarith [norm_nonneg ξ]))
  have hlog2 : Real.log (R / (2 * r)) = Real.log (2 * R) - Real.log (ε + ‖ξ‖ ^ 2) / 2 := by
    have hsqne : Real.sqrt (ε + ‖ξ‖ ^ 2) ≠ 0 := hsq.ne'
    have e : R / (2 * r) = (2 * R) / Real.sqrt (ε + ‖ξ‖ ^ 2) := by
      rw [hr]; field_simp; norm_num
    rw [e, Real.log_div (by positivity) hsq.ne', Real.log_sqrt hq.le]
  have hlog3 : Real.log (R / (‖ξ‖ + 2 * r)) ≤
      |Real.log (2 * R)| + |Real.log (ε + ‖ξ‖ ^ 2)| := by
    have a1 := le_abs_self (Real.log (2 * R))
    have a2 := neg_abs_le (Real.log (ε + ‖ξ‖ ^ 2))
    have a3 := abs_nonneg (Real.log (ε + ‖ξ‖ ^ 2))
    linarith
  generalize hℓ : |Real.log (ε + ‖ξ‖ ^ 2)| = ℓ at hlog3 ⊢
  have hℓ0 : 0 ≤ ℓ := by rw [← hℓ]; exact abs_nonneg _
  have hκ₀0 : 0 ≤ κ₀ := hκ.trans hκ₀
  generalize hA : 1 + κ₀ * |Real.log (2 * R)| = A
  have hA1 : 1 ≤ A := by
    rw [← hA]; have := mul_nonneg hκ₀0 (abs_nonneg (Real.log (2 * R))); linarith
  have hfac : 1 + κ * Real.log (R / (‖ξ‖ + 2 * r)) ≤ A + κ * ℓ := by
    have b1 : κ * Real.log (R / (‖ξ‖ + 2 * r)) ≤ κ * (|Real.log (2 * R)| + ℓ) :=
      mul_le_mul_of_nonneg_left hlog3 hκ
    have b2 : κ * |Real.log (2 * R)| ≤ κ₀ * |Real.log (2 * R)| :=
      mul_le_mul_of_nonneg_right hκ₀ (abs_nonneg _)
    rw [← hA]; linarith
  have hfac0 : 0 ≤ 1 + κ * Real.log (R / (‖ξ‖ + 2 * r)) := by
    have := mul_nonneg hκ hlog0; linarith
  have hPr : P / r ≤ 6 * CΦ * (A + κ * ℓ) := by
    rw [div_le_iff₀ hr0]
    calc P ≤ CΦ * (‖ξ‖ + 2 * r) * (1 + κ * Real.log (R / (‖ξ‖ + 2 * r))) := hP
      _ ≤ CΦ * (6 * r) * (A + κ * ℓ) := by gcongr
      _ = 6 * CΦ * (A + κ * ℓ) * r := by ring
  have hrne : r ≠ 0 := hr0.ne'
  have hm : C5 * (P + L * r ^ ((1 : ℝ≥0) : ℝ)) / r = C5 * (P / r + L) := by
    rw [NNReal.coe_one, Real.rpow_one]; field_simp
  rw [hm] at hG
  have hfin : C₁ * (C5 * (P / r + L) + K) ≤ C₁ * (C5 * (6 * CΦ * (A + κ * ℓ) + L) + K) := by
    gcongr
  have hCn : 6 * C₁ * C5 * CΦ ≤ C₁ * (C5 * (6 * CΦ * A + L) + K) := by
    have h1 := mul_le_mul_of_nonneg_left hA1 (by positivity : 0 ≤ 6 * C₁ * C5 * CΦ)
    have h2 := mul_nonneg hC₁ (mul_nonneg hC5 hL)
    have h3 := mul_nonneg hC₁ hK
    have e : C₁ * (C5 * (6 * CΦ * A + L) + K) = 6 * C₁ * C5 * CΦ * A + C₁ * (C5 * L) + C₁ * K := by
      ring
    rw [e]; linarith
  have hκℓ : 0 ≤ κ * ℓ := mul_nonneg hκ hℓ0
  calc G ≤ C₁ * (C5 * (6 * CΦ * (A + κ * ℓ) + L) + K) := hG.trans hfin
    _ = C₁ * (C5 * (6 * CΦ * A + L) + K) + 6 * C₁ * C5 * CΦ * (κ * ℓ) := by ring
    _ ≤ C₁ * (C5 * (6 * CΦ * A + L) + K) + C₁ * (C5 * (6 * CΦ * A + L) + K) * (κ * ℓ) := by
      gcongr
    _ = C₁ * (C5 * (6 * CΦ * A + L) + K) * (1 + κ * ℓ) := by ring

/-- Near/far assembly for the critical bound `C (1 + κ|log q|)`. -/
theorem section5_crit_assemble {n : ℕ} {R ε KN τ Cn C κ : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hτ : 0 ≤ τ) (hκ : 0 ≤ κ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hgrad : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ KN * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(τ / 2)))
    (hsmall : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 16),
      ‖fderiv ℝ V x‖ ≤ Cn * (1 + κ * |Real.log (ε + ‖(Q (x - a)).fst‖ ^ 2)|))
    (hKN : 0 ≤ KN) (hC : max Cn (KN * ((R / 16) ^ 2) ^ (-(τ / 2))) ≤ C) :
    ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ C * (1 + κ * |Real.log (ε + ‖(Q (x - a)).fst‖ ^ 2)|) := by
  intro x hx
  have hf0 : 1 ≤ 1 + κ * |Real.log (ε + ‖(Q (x - a)).fst‖ ^ 2)| := by
    have := mul_nonneg hκ (abs_nonneg (Real.log (ε + ‖(Q (x - a)).fst‖ ^ 2))); linarith
  by_cases hsm : ‖(Q (x - a)).fst‖ < R / 16
  · have hx16 : x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 16) :=
      ⟨trivial, hx.2.1, hx.2.2.1, hx.2.2.2.1, by rw [sub_zero]; exact hsm⟩
    exact (hsmall x hx16).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC) (by linarith))
  · rw [not_lt] at hsm
    have hR16 : (0 : ℝ) < R / 16 := by positivity
    have hq : (R / 16) ^ 2 ≤ ε + ‖(Q (x - a)).fst‖ ^ 2 := by
      nlinarith [mul_le_mul hsm hsm hR16.le (norm_nonneg (Q (x - a)).fst)]
    have hpow : (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(τ / 2)) ≤ ((R / 16) ^ 2) ^ (-(τ / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith)
    have hCf : KN * ((R / 16) ^ 2) ^ (-(τ / 2)) ≤ C := (le_max_right _ _).trans hC
    have hC0 : 0 ≤ C := le_trans (mul_nonneg hKN (Real.rpow_nonneg (by positivity) _)) hCf
    calc ‖fderiv ℝ V x‖ ≤ KN * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(τ / 2)) := hgrad x hx
      _ ≤ KN * ((R / 16) ^ 2) ^ (-(τ / 2)) := mul_le_mul_of_nonneg_left hpow hKN
      _ ≤ C := hCf
      _ ≤ C * (1 + κ * |Real.log (ε + ‖(Q (x - a)).fst‖ ^ 2)|) := le_mul_of_one_le_right hC0 hf0

end PaperFormalization.Internal

end
