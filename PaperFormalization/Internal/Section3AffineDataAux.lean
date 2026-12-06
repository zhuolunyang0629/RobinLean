module

public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.Section3AffineGeometry
import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set

/-! # Section 3 normalized affine data: auxiliary estimates

Lipschitz bounds for the graphs, their derivatives and the area factor, the increment of the
normalized data, the lower bound of `p - q`, and elementary `rpow` / Hölder helpers. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- The map `x ↦ 1 / √(1 + x²)` is `1`-Lipschitz on `ℝ`. -/
theorem section3_inv_sqrt_one_add_sq_sub_le (a b : ℝ) :
    |1 / Real.sqrt (1 + a ^ 2) - 1 / Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
  have hu2 : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hv2 : Real.sqrt (1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hau : |a| ≤ Real.sqrt (1 + a ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hbv : |b| ≤ Real.sqrt (1 + b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu1 : 1 ≤ Real.sqrt (1 + a ^ 2) := by
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg a]
  have hv1 : 1 ≤ Real.sqrt (1 + b ^ 2) := by
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg b]
  set u := Real.sqrt (1 + a ^ 2) with hu
  set v := Real.sqrt (1 + b ^ 2) with hv
  have hprod : (u - v) * (u + v) = (a - b) * (a + b) := by
    have : (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring
    rw [this, hu2, hv2]
    ring
  have hpos : 0 < u + v := by linarith
  have huv : |u - v| ≤ |a - b| := by
    have hab : |a + b| ≤ u + v := (abs_add_le a b).trans (add_le_add hau hbv)
    have heq : |u - v| * (u + v) = |a - b| * |a + b| := by
      rw [← abs_mul, ← hprod, abs_mul, abs_of_pos hpos]
    have hle : |u - v| * (u + v) ≤ |a - b| * (u + v) := by
      rw [heq]
      exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    exact le_of_mul_le_mul_right hle hpos
  have hu0 : u ≠ 0 := ne_of_gt (show (0 : ℝ) < u by linarith)
  have hv0 : v ≠ 0 := ne_of_gt (show (0 : ℝ) < v by linarith)
  have huv0 : 0 < u * v := mul_pos (by linarith) (by linarith)
  have hkey : 1 / u - 1 / v = (v - u) / (u * v) := by
    rw [div_sub_div _ _ hu0 hv0]
    ring
  rw [hkey, abs_div, abs_of_pos huv0, abs_sub_comm v u]
  exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hu1 hv1)).trans huv

/-- The derivative of a Section 3 graph is `c₂`-Lipschitz on `ball 0 R`. -/
theorem section3_graph_deriv_sub_le {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₂ : 0 < c₂) (i : Fin 2)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 R) (hy : y ∈ Metric.ball 0 R) :
    ‖fderiv ℝ (h i) x - fderiv ℝ (h i) y‖ ≤ c₂ * ‖x - y‖ := by
  have hterm : section3HolderSeminorm 1 (Metric.ball 0 R) (fderiv ℝ (h i)) ≤
      ENNReal.ofReal c₂ := by
    refine le_trans ?_ hg.2.2
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j : Fin 2 => section3SupNorm (Metric.ball 0 R) (h j) +
        section3SupNorm (Metric.ball 0 R) (fderiv ℝ (h j)) +
        section3HolderSeminorm 1 (Metric.ball 0 R) (fderiv ℝ (h j)))
      (fun j _ => bot_le) (Finset.mem_univ i))
    exact le_add_self
  have hw := (section3HolderSeminorm_le_iff_holderWith 1 (Metric.ball 0 R)
    (fderiv ℝ (h i)) c₂ hc₂.le).mp hterm
  have hd := hw.dist_le ⟨x, hx⟩ ⟨y, hy⟩
  rw [Subtype.dist_eq, NNReal.coe_one, Real.rpow_one, dist_eq_norm, dist_eq_norm] at hd
  exact hd

/-- A Section 3 graph is `c₂`-Lipschitz on `ball 0 R`. -/
theorem section3_graph_value_sub_le {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₂ : 0 < c₂) (i : Fin 2)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 R) (hy : y ∈ Metric.ball 0 R) :
    |h i x - h i y| ≤ c₂ * ‖x - y‖ := by
  have := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).norm_image_sub_le_of_norm_fderiv_le
    (f := h i) (x := y) (y := x)
    (fun z hz => ((hg.1 i).2.2.differentiableOn_one).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz))
    (fun z hz => section3_graph_deriv_norm_le hg hc₂ i hz) hy hx
  simpa [Real.norm_eq_abs] using this

/-- Triangle inequality for a double difference. -/
theorem section3_abs_sub_sub_le (X Y Z : ℝ) : |X - Y - Z| ≤ |X| + |Y| + |Z| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [neg_abs_le X, le_abs_self Y, le_abs_self Z]
  · linarith [le_abs_self X, neg_abs_le Y, neg_abs_le Z]

/-- Increment of the normalized Section 3 data `g̃ᵢ` between two points of `ball 0 R`. -/
theorem section3_affine_data_corr_sub_le {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₂ : 0 < c₂)
    (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (ε γ A₀ B₀ : ℝ) (hγ : 0 ≤ γ) (i : Fin 2)
    {t t' : EuclideanSpace ℝ (Fin d)} (ht : t ∈ Metric.ball 0 R) (ht' : t' ∈ Metric.ball 0 R) :
    |(g i t - B₀ - A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * ((if i = 0 then A₀ else -A₀) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))) -
      (g i t' - B₀ - A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t') -
        γ * ((if i = 0 then A₀ else -A₀) / Real.sqrt (1 + ‖fderiv ℝ (h i) t'‖ ^ 2)))| ≤
      |g i t - g i t'| + (1 + γ) * |A₀| * c₂ * ‖t - t'‖ := by
  set σ : ℝ := if i = 0 then A₀ else -A₀ with hσdef
  have hσ : |σ| = |A₀| := by
    by_cases hi : i = 0
    · rw [hσdef, ite_eq_left hi]
    · rw [hσdef, ite_eq_right hi, abs_neg]
  have hsplit : (g i t - B₀ - A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * (σ / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))) -
      (g i t' - B₀ - A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t') -
        γ * (σ / Real.sqrt (1 + ‖fderiv ℝ (h i) t'‖ ^ 2))) =
      (g i t - g i t') - A₀ * (h i t - h i t') -
        γ * σ * (1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) -
          1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t'‖ ^ 2)) := by
    ring
  rw [hsplit]
  have hY : |h i t - h i t'| ≤ c₂ * ‖t - t'‖ := section3_graph_value_sub_le hg hc₂ i ht ht'
  have hZ : |1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) -
      1 / Real.sqrt (1 + ‖fderiv ℝ (h i) t'‖ ^ 2)| ≤ c₂ * ‖t - t'‖ :=
    (section3_inv_sqrt_one_add_sq_sub_le _ _).trans ((abs_norm_sub_norm_le _ _).trans
      (section3_graph_deriv_sub_le hg hc₂ i ht ht'))
  refine (section3_abs_sub_sub_le _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hγ, hσ]
  have h1 := mul_le_mul_of_nonneg_left hY (abs_nonneg A₀)
  have h2 := mul_le_mul_of_nonneg_left hZ (mul_nonneg hγ (abs_nonneg A₀))
  linarith

/-- The denominator `p - q` of the affine correction is at least `2γ / √(1 + c₂²)`. -/
theorem section3_affine_data_pq_lower {d : ℕ} {R c₁ c₂ ε γ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε : 0 < ε)
    (hγ : 0 < γ) (hξ : ξ ∈ Metric.ball 0 R) :
    2 * γ / Real.sqrt (1 + c₂ ^ 2) ≤
      (ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2)) -
        (-ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2)) := by
  have hfrac : ∀ i : Fin 2,
      γ / Real.sqrt (1 + c₂ ^ 2) ≤ γ / Real.sqrt (1 + ‖fderiv ℝ (h i) ξ‖ ^ 2) := by
    intro i
    have hD := section3_graph_deriv_norm_le hg hc₂ i hξ
    have hsq : ‖fderiv ℝ (h i) ξ‖ ^ 2 ≤ c₂ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hD 2
    exact div_le_div_of_nonneg_left hγ.le (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_sqrt (by linarith))
  have hsep : 0 ≤ h 0 ξ - h 1 ξ :=
    le_trans (by positivity) (hg.2.1 ξ hξ)
  have h0 := hfrac 0
  have h1 := hfrac 1
  have : 2 * γ / Real.sqrt (1 + c₂ ^ 2) =
      γ / Real.sqrt (1 + c₂ ^ 2) + γ / Real.sqrt (1 + c₂ ^ 2) := by ring
  linarith

/-- For `0 ≤ x ≤ 4` and `0 < β ≤ 1`, `x ≤ 4 x^β`. -/
theorem section3_le_four_mul_rpow {x : ℝ} {β : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) : x ≤ 4 * x ^ β := by
  rcases hx0.eq_or_lt with hx | hxpos
  · rw [← hx, Real.zero_rpow hβ0.ne']
    norm_num
  · have h1 : (x / 4) ^ (1 : ℝ) ≤ (x / 4) ^ β :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hβ1
    rw [Real.rpow_one, Real.div_rpow hx0 (by norm_num : (0 : ℝ) ≤ 4)] at h1
    have h4 : 1 ≤ (4 : ℝ) ^ β := Real.one_le_rpow (by norm_num) hβ0.le
    have h2 : x ^ β / 4 ^ β ≤ x ^ β := div_le_self (by positivity) h4
    linarith

/-- For `1 ≤ c`, `0 ≤ r` and `0 ≤ β ≤ 1`, `(c r)^β ≤ c r^β`. -/
theorem section3_mul_rpow_le {c r β : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r) (_hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : (c * r) ^ β ≤ c * r ^ β := by
  rw [Real.mul_rpow (by linarith : (0 : ℝ) ≤ c) hr]
  have hcβ : c ^ β ≤ c := by
    simpa using Real.rpow_le_rpow_of_exponent_le hc hβ1
  exact mul_le_mul_of_nonneg_right hcβ (Real.rpow_nonneg hr _)

/-- A finite all-pairs Hölder seminorm bound gives the pointwise real Hölder inequality. -/
theorem section3_holder_pairs_of_le {d : ℕ} (β : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hf : section3HolderSeminorm β S f ≤ ENNReal.ofReal a) :
    ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ a * ‖x - y‖ ^ (β : ℝ) := by
  intro x hx y hy
  have hw := (section3HolderSeminorm_le_iff_holderWith β S f a ha).mp hf
  have hd := hw.dist_le ⟨x, hx⟩ ⟨y, hy⟩
  rw [Subtype.dist_eq, Real.dist_eq, dist_eq_norm] at hd
  exact hd

end PaperFormalization.Internal
