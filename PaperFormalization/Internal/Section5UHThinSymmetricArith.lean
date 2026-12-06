module

public import PaperFormalization.Internal.Section5UHPatchDecayAux
public import PaperFormalization.Frozen.Section3Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! # Section 5 (Lemma 5.5): real and `ℝ≥0∞` arithmetic and the exponent facts -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-! ### real arithmetic -/

theorem section5_ts_rpow_le_max {x X e : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) : x ^ e ≤ max 1 X := by
  rcases le_or_gt x 1 with h1 | h1
  · exact (Real.rpow_le_one hx h1 he0).trans (le_max_left _ _)
  · calc x ^ e ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le he1
      _ = x := Real.rpow_one x
      _ ≤ X := hxX
      _ ≤ max 1 X := le_max_right _ _

theorem section5_ts_rpow_shift {x X β θ : ℝ} (hx : 0 < x) (hxX : x ≤ X) (hβθ : β ≤ θ)
    (hθβ : θ ≤ β + 1) : x ^ θ ≤ max 1 X * x ^ β := by
  have h := section5_ts_rpow_le_max hx.le hxX (by linarith) (by linarith : θ - β ≤ 1)
  calc x ^ θ = x ^ (θ - β) * x ^ β := by rw [← Real.rpow_add hx, sub_add_cancel]
    _ ≤ max 1 X * x ^ β := by gcongr

theorem section5_ts_one_le_rpow {s s₀ β : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : 1 ≤ max 1 s₀⁻¹ * s ^ β := by
  have hs0 : 0 < s := hs₀.trans_le hs
  rcases le_or_gt 1 s with h1 | h1
  · calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ max 1 s₀⁻¹ * s ^ β :=
          mul_le_mul (le_max_left _ _) (Real.one_le_rpow h1 hβ0) zero_le_one
            (zero_le_one.trans (le_max_left _ _))
  · have h2 : s ^ (1 : ℝ) ≤ s ^ β := Real.rpow_le_rpow_of_exponent_ge hs0 h1.le hβ1
    rw [Real.rpow_one] at h2
    have h3 : s⁻¹ ≤ s₀⁻¹ := inv_anti₀ hs₀ hs
    calc (1 : ℝ) = s⁻¹ * s := (inv_mul_cancel₀ hs0.ne').symm
      _ ≤ max 1 s₀⁻¹ * s ^ β := mul_le_mul (h3.trans (le_max_right _ _)) h2 hs0.le
          (zero_le_one.trans (le_max_left _ _))

theorem section5_ts_sqrt_rpow {D e : ℝ} (hD : 0 ≤ D) : Real.sqrt D ^ e = D ^ (e / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD]
  congr 1
  ring

theorem section5_ts_scale_rpow {d : ℕ} {ε : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d))
    {β : ℝ} (hβ0 : 0 ≤ β) (_hβ1 : β ≤ 1) :
    section3Scale ε ξ ^ β ≤ (ε + ‖ξ‖ ^ 2) ^ (β / 2) ∧
    section3Scale ε ξ ^ (β - 1) ≤ 4 * (ε + ‖ξ‖ ^ 2) ^ ((β - 1) / 2) := by
  have hD : 0 < ε + ‖ξ‖ ^ 2 := by positivity
  have hs : 0 < Real.sqrt (ε + ‖ξ‖ ^ 2) := Real.sqrt_pos.2 hD
  unfold section3Scale
  constructor
  · rw [← section5_ts_sqrt_rpow hD.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hβ0
  · rw [Real.div_rpow hs.le (by norm_num), ← section5_ts_sqrt_rpow hD.le]
    have h4 : (4 : ℝ)⁻¹ ≤ 4 ^ (β - 1) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hp : 0 < Real.sqrt (ε + ‖ξ‖ ^ 2) ^ (β - 1) := Real.rpow_pos_of_pos hs _
    rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem section5_ts_far_arith {D s₀ β : ℝ} (hs₀ : 0 < s₀) (hD : s₀ ^ 2 ≤ D) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    1 ≤ max 1 s₀⁻¹ * D ^ (β / 2) ∧ D ^ (-(1 / 2 : ℝ)) ≤ max 1 s₀⁻¹ * D ^ ((β - 1) / 2) := by
  have hD0 : 0 ≤ D := le_trans (by positivity) hD
  have hss : s₀ ≤ Real.sqrt D := by
    calc s₀ = Real.sqrt (s₀ ^ 2) := (Real.sqrt_sq hs₀.le).symm
      _ ≤ Real.sqrt D := Real.sqrt_le_sqrt hD
  have hs : 0 < Real.sqrt D := hs₀.trans_le hss
  have h1 := section5_ts_one_le_rpow hs₀ hss hβ0 hβ1
  refine ⟨by rwa [← section5_ts_sqrt_rpow hD0], ?_⟩
  have e1 : D ^ (-(1 / 2 : ℝ)) = (Real.sqrt D)⁻¹ := by
    rw [Real.rpow_neg hD0, ← Real.sqrt_eq_rpow]
  have e2 : D ^ ((β - 1) / 2) = Real.sqrt D ^ β / Real.sqrt D := by
    rw [← section5_ts_sqrt_rpow hD0, Real.rpow_sub_one hs.ne']
  rw [e1, e2, mul_div_assoc', le_div_iff₀ hs, inv_mul_cancel₀ hs.ne']
  exact h1

theorem section5_ts_grad_arith {C₁ K θ R r D G : ℝ} (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hD : 0 < D) (hr : r = Real.sqrt D / 4) (hrR : r ≤ R)
    (hG : G ≤ C₁ * (K + r ^ θ * (2 * K)) / r) :
    G ≤ 4 * C₁ * (1 + 2 * max 1 R) * K * D ^ (-(1 / 2 : ℝ)) := by
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hs' : Real.sqrt D ≠ 0 := hs.ne'
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrθ : r ^ θ ≤ max 1 R := section5_ts_rpow_le_max hr0.le hrR hθ0 hθ1
  have hDs : D ^ (-(1 / 2 : ℝ)) = (Real.sqrt D)⁻¹ := by
    rw [Real.rpow_neg hD.le, ← Real.sqrt_eq_rpow]
  calc G ≤ C₁ * (K + r ^ θ * (2 * K)) / r := hG
    _ ≤ C₁ * (K + max 1 R * (2 * K)) / r := by gcongr
    _ = 4 * C₁ * (1 + 2 * max 1 R) * K * D ^ (-(1 / 2 : ℝ)) := by
        rw [hDs, hr, div_div_eq_mul_div, div_eq_mul_inv]; ring

theorem section5_ts_near_arith {C₁ CB Q₀ K R r β θ : ℝ} (hC₁ : 0 ≤ C₁) (_hQ₀ : 0 ≤ Q₀)
    (hK : 0 ≤ K) (hr : 0 < r) (hrR : r ≤ R) (hβθ : β ≤ θ) (hθ1 : θ ≤ 1) (hβ0 : 0 ≤ β) :
    C₁ * (Q₀ * K * r ^ β + r ^ θ * (2 * K)) / r ≤ C₁ * (Q₀ + 2 * max 1 R) * K * r ^ (β - 1) ∧
    CB * (Q₀ * K * r ^ β + r * (C₁ * (Q₀ + 2 * max 1 R) * K * r ^ (β - 1))) =
      CB * (Q₀ + C₁ * (Q₀ + 2 * max 1 R)) * K * r ^ β := by
  have h1 := section5_ts_rpow_shift hr hrR hβθ (by linarith)
  have e : r ^ (β - 1) = r ^ β / r := Real.rpow_sub_one hr.ne' β
  constructor
  · rw [e]
    calc C₁ * (Q₀ * K * r ^ β + r ^ θ * (2 * K)) / r
        ≤ C₁ * (Q₀ * K * r ^ β + max 1 R * r ^ β * (2 * K)) / r := by gcongr
      _ = C₁ * (Q₀ + 2 * max 1 R) * K * (r ^ β / r) := by ring
  · have hr' : r * (r ^ β / r) = r ^ β := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hr.ne']
    rw [e]
    calc CB * (Q₀ * K * r ^ β + r * (C₁ * (Q₀ + 2 * max 1 R) * K * (r ^ β / r)))
        = CB * (Q₀ * K * r ^ β + C₁ * (Q₀ + 2 * max 1 R) * K * (r * (r ^ β / r))) := by ring
      _ = CB * (Q₀ + C₁ * (Q₀ + 2 * max 1 R)) * K * r ^ β := by rw [hr']; ring

theorem section5_ts_decay_arith {CT CA Kk K ρ D β : ℝ} {wF wG : ℝ≥0∞} (hCT : 0 ≤ CT)
    (hCA : 0 ≤ CA) (hKk : 0 ≤ Kk) (hK : 0 ≤ K) (hρ : 0 < ρ) (hρD : ρ ^ 2 ≤ D) (hβ : 0 ≤ β)
    (hF : wF ≤ ENNReal.ofReal (CA * Kk)) (hG : wG ≤ ENNReal.ofReal (CA * Kk)) :
    ENNReal.ofReal CT * (wF + wG + 2 * ENNReal.ofReal K) * ENNReal.ofReal (ρ ^ β) ≤
      ENNReal.ofReal (CT * (2 * CA * Kk + 2 * K) * D ^ (β / 2)) := by
  have hD0 : 0 ≤ D := le_trans (by positivity) hρD
  have hρβ : ρ ^ β ≤ D ^ (β / 2) := by
    have e : ρ ^ β = (ρ ^ 2) ^ (β / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
      congr 1; push_cast; ring
    rw [e]; exact Real.rpow_le_rpow (by positivity) hρD (by positivity)
  calc ENNReal.ofReal CT * (wF + wG + 2 * ENNReal.ofReal K) * ENNReal.ofReal (ρ ^ β)
      ≤ ENNReal.ofReal CT * (ENNReal.ofReal (CA * Kk) + ENNReal.ofReal (CA * Kk) +
          2 * ENNReal.ofReal K) * ENNReal.ofReal (D ^ (β / 2)) := by
        gcongr
    _ = ENNReal.ofReal (CT * (2 * CA * Kk + 2 * K) * D ^ (β / 2)) := by
        have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal K = ENNReal.ofReal (2 * K) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        rw [h2, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hCT, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-! ### exponent facts -/

theorem section5_ts_alpha_ge3 {nr γ' : ℝ} (hn : 3 ≤ nr) (hγ' : 0 < γ') :
    0 < (-(nr - 1) + Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2))) / 2 ∧
    (-(nr - 1) + Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2))) / 2 ≤
      min ((-(nr - 1) + Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2 + 2 / γ'))) / 2) 1 := by
  have h1 : nr - 1 < Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2)) := by
    rw [Real.lt_sqrt (by linarith)]; nlinarith
  have h2 : Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2)) ≤
      Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2 + 2 / γ')) := by
    apply Real.sqrt_le_sqrt
    have : 0 < 2 / γ' := by positivity
    linarith
  have h3 : Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2)) ≤ nr + 1 := by
    calc Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2)) ≤ Real.sqrt ((nr + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = nr + 1 := Real.sqrt_sq (by linarith)
  refine ⟨by linarith, le_min (by linarith) (by linarith)⟩

theorem section5_ts_alpha_two {nr μ γ₀ γ : ℝ} (hnr : nr = 2) (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ ≤ γ) :
    0 < (-(nr - 1) + Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2 + 2 / (μ * γ)))) / 2 ∧
    4 / (μ * (1 + Real.sqrt (1 + 8 / (μ * γ₀)))) ≤
      γ * ((-(nr - 1) + Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2 + 2 / (μ * γ)))) / 2) := by
  subst hnr
  have hγ0 : 0 < γ := hγ₀.trans_le hγ
  have hμγ : 0 < μ * γ := mul_pos hμ hγ0
  have e : ((2 : ℝ) - 1) ^ 2 + 4 * ((2 : ℝ) - 2 + 2 / (μ * γ)) = 1 + 8 / (μ * γ) := by ring
  rw [e]
  have hX : 0 ≤ 1 + 8 / (μ * γ) := by positivity
  have hs2 : Real.sqrt (1 + 8 / (μ * γ)) ^ 2 = 1 + 8 / (μ * γ) := Real.sq_sqrt hX
  have hs1 : 1 < Real.sqrt (1 + 8 / (μ * γ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : 0 < 8 / (μ * γ) := by positivity
    linarith
  have hss : Real.sqrt (1 + 8 / (μ * γ)) ≤ Real.sqrt (1 + 8 / (μ * γ₀)) := by
    apply Real.sqrt_le_sqrt
    have : 8 / (μ * γ) ≤ 8 / (μ * γ₀) := by gcongr
    linarith
  have hdc : 8 / (μ * γ) * (μ * γ) = 8 := div_mul_cancel₀ 8 hμγ.ne'
  constructor
  · linarith
  · have h8 : μ * γ * (Real.sqrt (1 + 8 / (μ * γ)) ^ 2 - 1) = 8 := by
      rw [hs2]; linear_combination hdc
    have key : γ * ((-(2 - 1) + Real.sqrt (1 + 8 / (μ * γ))) / 2) =
        4 / (μ * (1 + Real.sqrt (1 + 8 / (μ * γ)))) := by
      rw [eq_div_iff (by positivity)]
      linear_combination h8 / 2
    rw [key]
    gcongr

theorem section5_ts_kappa {γ₀ γ κ₀ α p q : ℝ} (hγ : 0 < γ) (hγγ : γ₀ ≤ γ) (hκα : κ₀ ≤ γ * α)
    (hqp : q ≤ p) (hq : 0 ≤ q) :
    min (min κ₀ γ₀) (γ₀ * q) ≤ γ * min (min α 1) p := by
  rw [mul_min_of_nonneg _ _ hγ.le, mul_min_of_nonneg _ _ hγ.le, mul_one]
  refine le_min (le_min ?_ ?_) ?_
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans hκα)
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans hγγ)
  · exact (min_le_right _ _).trans (mul_le_mul hγγ hqp hq hγ.le)

end PaperFormalization.Internal
