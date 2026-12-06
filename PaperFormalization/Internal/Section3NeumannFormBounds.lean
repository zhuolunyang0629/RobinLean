module

public import PaperFormalization.Internal.Section3NeumannFormCoeff
public import PaperFormalization.Internal.Section3NeumannFormMatrixLip
public import PaperFormalization.Internal.Section3NeumannFormScalar
public import PaperFormalization.Internal.Section3LocalChartBounds
public import PaperFormalization.Internal.Section3LocalChartDeriv
public import PaperFormalization.Internal.Section3LocalChartBlock
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Section 3 Neumann form, coefficient bounds: pointwise and Lipschitz/Hölder bounds of the coefficients on the slab. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

section NFBounds

open PaperFormalization.Section3

variable {n : ℕ}

theorem section3NF_vert_norm
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {γ : ℝ} (hγ : 0 < γ) (r x : ℝ) :
    ‖(r * γ⁻¹ * x) • section3NFVert Q‖ = γ⁻¹ * |r * x| := by
  rw [norm_smul, section3NFVert_norm, mul_one, Real.norm_eq_abs,
    show r * γ⁻¹ * x = γ⁻¹ * (r * x) by ring, abs_mul, abs_of_pos (inv_pos.2 hγ)]

theorem section3NF_vert_sub_norm
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {γ : ℝ} (hγ : 0 < γ) (r x y : ℝ) :
    ‖(r * γ⁻¹ * x) • section3NFVert Q - (r * γ⁻¹ * y) • section3NFVert Q‖ =
      γ⁻¹ * |r * x - r * y| := by
  rw [← sub_smul, norm_smul, section3NFVert_norm, mul_one, Real.norm_eq_abs,
    show r * γ⁻¹ * x - r * γ⁻¹ * y = γ⁻¹ * (r * x - r * y) by ring, abs_mul,
    abs_of_pos (inv_pos.2 hγ)]

theorem section3NFDrift_norm_le {R c₁ c₂ r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    ‖section3NFDrift γ h Q ξ r z‖ ≤ γ⁻¹ * (r * (1 + c₂)) := by
  rw [section3NFDrift, section3NF_vert_norm Q hγ]
  have hq := section3NF_q_abs_le hr (section3LocalChartLam_mem hr Q hz)
    (section3NFArea_bounds hr hc₂ hg Q hball hz 0) (section3NFArea_bounds hr hc₂ hg Q hball hz 1)
  exact mul_le_mul_of_nonneg_left hq (inv_pos.2 hγ).le

theorem section3NFDrift_sub_le {R c₁ c₂ r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z y : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hy : y ∈ section3LocalChartSlab Q r 2) :
    ‖section3NFDrift γ h Q ξ r z - section3NFDrift γ h Q ξ r y‖ ≤
      γ⁻¹ * ((1 + c₂ + c₂ * r ^ 2) * ‖z - y‖) := by
  rw [section3NFDrift, section3NFDrift, section3NF_vert_sub_norm Q hγ]
  have hq := section3NF_q_sub_le hr (norm_nonneg (z - y)) (section3LocalChartLam_mem hr Q hy)
    (section3LocalChartLam_sub_abs_le hr Q z y)
    (section3NFArea_bounds hr hc₂ hg Q hball hz 0) (section3NFArea_bounds hr hc₂ hg Q hball hz 1)
    (section3NFArea_sub_le hr hc₂ hg Q hball hz hy 0)
    (section3NFArea_sub_le hr hc₂ hg Q hball hz hy 1)
  exact mul_le_mul_of_nonneg_left hq (inv_pos.2 hγ).le

theorem section3NFZeroth_abs_le {R c₁ c₂ r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    |section3NFZeroth γ h Q ξ r z| ≤ γ⁻¹ * (1 + c₂) := by
  have h0 := section3NFArea_bounds hr hc₂ hg Q hball hz 0
  have h1 := section3NFArea_bounds hr hc₂ hg Q hball hz 1
  have hγi := inv_pos.2 hγ
  rw [section3NFZeroth, abs_neg,
    abs_of_nonneg (div_nonneg (mul_nonneg hγi.le (add_nonneg h0.1 h1.1)) zero_le_two)]
  have : γ⁻¹ * (section3NFArea h Q ξ r 0 z + section3NFArea h Q ξ r 1 z) ≤
      γ⁻¹ * (2 * (1 + c₂)) := mul_le_mul_of_nonneg_left (by linarith) hγi.le
  linarith

theorem section3NFFlux_norm_le {R c₁ c₂ r γ S0 S1 : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hc₂ : 0 < c₂) {h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hS0 : |section3NFData g Q ξ r 0 z| ≤ S0) (hS1 : |section3NFData g Q ξ r 1 z| ≤ S1) :
    ‖section3NFFlux γ h g Q ξ r z‖ ≤ γ⁻¹ * (r * (1 + c₂) * (S0 + S1)) := by
  rw [section3NFFlux, section3NF_vert_norm Q hγ]
  have hp := section3NF_p_abs_le hr (section3LocalChartLam_mem hr Q hz)
    (section3NFArea_bounds hr hc₂ hg Q hball hz 0) (section3NFArea_bounds hr hc₂ hg Q hball hz 1)
    hS0 hS1
  exact mul_le_mul_of_nonneg_left hp (inv_pos.2 hγ).le

theorem section3NFSource_abs_le {R c₁ c₂ r γ S0 S1 : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hc₂ : 0 < c₂) {h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hS0 : |section3NFData g Q ξ r 0 z| ≤ S0) (hS1 : |section3NFData g Q ξ r 1 z| ≤ S1) :
    |section3NFSource γ h g Q ξ r z| ≤ γ⁻¹ * ((1 + c₂) * (S0 + S1)) := by
  have h0 := section3NFArea_bounds hr hc₂ hg Q hball hz 0
  have h1 := section3NFArea_bounds hr hc₂ hg Q hball hz 1
  have hγi := inv_pos.2 hγ
  have hS0' : 0 ≤ S0 := (abs_nonneg _).trans hS0
  have hS1' : 0 ≤ S1 := (abs_nonneg _).trans hS1
  have hsum : |section3NFArea h Q ξ r 0 z * section3NFData g Q ξ r 0 z +
      section3NFArea h Q ξ r 1 z * section3NFData g Q ξ r 1 z| ≤ (1 + c₂) * (S0 + S1) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0.1, abs_of_nonneg h1.1]
    have := mul_le_mul h0.2 hS0 (abs_nonneg _) (by linarith)
    have := mul_le_mul h1.2 hS1 (abs_nonneg _) (by linarith)
    nlinarith
  rw [section3NFSource, abs_neg, abs_div, abs_mul, abs_of_pos hγi, abs_two]
  have : γ⁻¹ * |section3NFArea h Q ξ r 0 z * section3NFData g Q ξ r 0 z +
      section3NFArea h Q ξ r 1 z * section3NFData g Q ξ r 1 z| ≤
      γ⁻¹ * ((1 + c₂) * (S0 + S1)) := mul_le_mul_of_nonneg_left hsum hγi.le
  have hnn : 0 ≤ γ⁻¹ * ((1 + c₂) * (S0 + S1)) := by positivity
  linarith

theorem section3NFFlux_sub_le {R c₁ c₂ r γ S0 S1 H0 H1 : ℝ} (β : ℝ≥0) (hr : 0 < r)
    (hγ : 0 < γ) (hc₂ : 0 < c₂) {h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z y : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hy : y ∈ section3LocalChartSlab Q r 2)
    (hS0 : |section3NFData g Q ξ r 0 z| ≤ S0) (hS1 : |section3NFData g Q ξ r 1 z| ≤ S1)
    (hH0 : |section3NFData g Q ξ r 0 z - section3NFData g Q ξ r 0 y| ≤
      H0 * ‖z - y‖ ^ (β : ℝ))
    (hH1 : |section3NFData g Q ξ r 1 z - section3NFData g Q ξ r 1 y| ≤
      H1 * ‖z - y‖ ^ (β : ℝ)) :
    ‖section3NFFlux γ h g Q ξ r z - section3NFFlux γ h g Q ξ r y‖ ≤
      γ⁻¹ * (((1 + c₂) / 2 + c₂ * r ^ 2) * (S0 + S1) * ‖z - y‖ +
        r * (1 + c₂) * (H0 + H1) * ‖z - y‖ ^ (β : ℝ)) := by
  rw [section3NFFlux, section3NFFlux, section3NF_vert_sub_norm Q hγ]
  have hp := section3NF_p_sub_le hr (norm_nonneg (z - y)) (section3LocalChartLam_mem hr Q hy)
    (section3LocalChartLam_sub_abs_le hr Q z y)
    (section3NFArea_bounds hr hc₂ hg Q hball hz 0) (section3NFArea_bounds hr hc₂ hg Q hball hz 1)
    (section3NFArea_bounds hr hc₂ hg Q hball hy 0) (section3NFArea_bounds hr hc₂ hg Q hball hy 1)
    (section3NFArea_sub_le hr hc₂ hg Q hball hz hy 0)
    (section3NFArea_sub_le hr hc₂ hg Q hball hz hy 1) hS0 hS1 hH0 hH1
  exact mul_le_mul_of_nonneg_left hp (inv_pos.2 hγ).le

end NFBounds

section NFPackage

open MeasureTheory PaperFormalization.Section3

variable {n : ℕ}

theorem section3NFCoeffA_props {R c₁ c₂ κ₁ κ₂ ε r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2)
    (hc₂ : 0 < c₂) (hκ₁ : 0 < κ₁)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hsix : ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r)
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2) :
    (∀ z ∈ section3LocalChartSlab Q r 2,
      ‖section3NFCoeffA ε h Q ξ r z‖ ≤ κ₂ / 2 * (1 + 3 * c₂ / (κ₁ / 2) + 1 / (κ₁ / 2)) ^ 2 ∧
      ∀ v, κ₁ / 2 / (1 + 3 * c₂ + κ₂ / 2) ^ 2 * ‖v‖ ^ 2 ≤
        inner ℝ (section3NFCoeffA ε h Q ξ r z v) v) ∧
    (∀ z ∈ section3LocalChartSlab Q r 2, ∀ y ∈ section3LocalChartSlab Q r 2,
      ‖section3NFCoeffA ε h Q ξ r z - section3NFCoeffA ε h Q ξ r y‖ ≤
        (6 * c₂ * (1 + 3 * c₂ / (κ₁ / 2) + 1 / (κ₁ / 2)) ^ 2 +
          2 * (κ₂ / 2) * (1 + 3 * c₂ / (κ₁ / 2) + 1 / (κ₁ / 2)) *
            (3 * c₂ * (6 * c₂) / (κ₁ / 2) ^ 2 + (3 * c₂ * (R / 2) + 6 * c₂) / (κ₁ / 2) +
              6 * c₂ / (κ₁ / 2) ^ 2)) * ‖z - y‖) := by
  have hm : 0 < κ₁ / 2 := half_pos hκ₁
  refine ⟨fun z hz => ?_, fun z hz y hy => ?_⟩
  · have hμ := section3LocalChartMu_bounds hr Q hthick hz
    have hℓ := section3LocalChartEll_norm_le hr hc₂ hg Q hball hz
    exact ⟨section3NFMatA_norm_le Q _ hm hμ.1 hμ.2 hℓ,
      fun v => section3NFMatA_coercive Q _ hm hμ.1 hμ.2 hℓ v⟩
  · have hμz := section3LocalChartMu_bounds hr Q hthick hz
    have hμy := section3LocalChartMu_bounds hr Q hthick hy
    have hℓz := section3LocalChartEll_norm_le hr hc₂ hg Q hball hz
    have hℓy := section3LocalChartEll_norm_le hr hc₂ hg Q hball hy
    have hdℓ := section3LocalChartEll_sub_norm_le hr hc₂ hg Q hball hsix hz hy
    have hdℓ' : ‖section3LocalChartEll h Q ξ r z - section3LocalChartEll h Q ξ r y‖ ≤
        (3 * c₂ * (R / 2) + 6 * c₂) * ‖z - y‖ := by
      refine hdℓ.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      nlinarith
    have hdμ := section3LocalChartMu_sub_abs_le (ε := ε) hr hc₂ hg Q hball hsix hz hy
    exact section3NFMatA_sub_norm_le Q _ _ hm hμz.1 hμy.1 hμy.2 hℓz hℓy hdℓ' hdμ

theorem section3NF_slab_isOpen
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (r : ℝ) :
    IsOpen (section3LocalChartSlab Q r 2) :=
  (isOpen_lt (f := fun z => ‖(Q z).fst‖) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun z => |(Q z).snd|) (by fun_prop) continuous_const)

theorem section3NF_slab_sub_norm_le {R r : ℝ} (hrR : r ≤ R / 2)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {z y : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hy : y ∈ section3LocalChartSlab Q r 2) : ‖z - y‖ ≤ 4 + R := by
  have hn : ∀ x ∈ section3LocalChartSlab Q r 2, ‖x‖ ≤ 2 + R / 2 := by
    intro x hx
    have h1 := section3LocalChart_norm_toLp_le (Q x).fst (Q x).snd
    have h2 : ‖x‖ = ‖(WithLp.toLp 2 ((Q x).fst, (Q x).snd) :
        WithLp 2 (Section4FlatteningE (n - 1) × ℝ))‖ := by
      rw [← Q.norm_map x]; rfl
    rw [Real.norm_eq_abs] at h1
    linarith [hx.1, hx.2]
  have := norm_sub_le z y
  linarith [hn z hz, hn y hy]

end NFPackage

end PaperFormalization.Internal
