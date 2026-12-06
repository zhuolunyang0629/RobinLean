module

public import PaperFormalization.Internal.Section3LocalChartMaps
import PaperFormalization.Internal.Section3LocalChartGraph
import PaperFormalization.Internal.Section3FlatteningC1
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Section 3 local chart: regularity and Lipschitz bound of the inverse chart -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

open PaperFormalization.Section3

section Inverse

variable {n : ℕ}

/-- The fibre fraction `u(x) = (xₙ + ε/2 − h₁ t)/δ(t)` of a gap point. -/
noncomputable def section3LocalChartU (ε : ℝ) (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (x : Section4FlatteningE n) : ℝ :=
  ((Q (x - a)).snd + ε / 2 - h 1 (Q (x - a)).fst) /
    section4FlatteningDelta ε (h 0) (h 1) (Q (x - a)).fst

theorem section3LocalChartInv_chart {ε : ℝ} (hε : ε ≠ 0)
    (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (x : Section4FlatteningE n) :
    Q (section3LocalChartInv ε h a Q ξ r x) =
      WithLp.toLp 2 (r⁻¹ • ((Q (x - a)).fst - ξ),
        2 * r * section3LocalChartU ε h a Q x - r) := by
  simp only [section3LocalChartInv]
  rw [section3LocalChartTinv_chart, section4FlatteningInv_chart]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, section3LocalChartU]
  congr 2
  field_simp

theorem section3LocalChart_gap_chart_sub_le
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (x y : Section4FlatteningE n) :
    ‖(Q (x - a)).fst - (Q (y - a)).fst‖ ≤ ‖x - y‖ ∧
      |(Q (x - a)).snd - (Q (y - a)).snd| ≤ ‖x - y‖ := by
  have hQd : Q (x - a) - Q (y - a) = Q (x - y) := by
    rw [← map_sub]
    congr 1
    abel
  constructor
  · rw [← WithLp.sub_fst, hQd]
    exact (section3LocalChart_chart_norm_le Q (x - y)).1
  · rw [← WithLp.sub_snd, hQd]
    exact (section3LocalChart_chart_norm_le Q (x - y)).2

theorem section3LocalChartU_sub_le {R c₁ c₂ κ₁ ε r : ℝ} (hr : 0 < r)
    (hc₂ : 0 < c₂) (hκ₁ : 0 < κ₁)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)}
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r), κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t)
    {x y : Section4FlatteningE n} (hx : x ∈ section3GapSet Set.univ a Q ε R h ξ (2 * r))
    (hy : y ∈ section3GapSet Set.univ a Q ε R h ξ (2 * r)) :
    |section3LocalChartU ε h a Q x - section3LocalChartU ε h a Q y| * (κ₁ * r ^ 2) ≤
      (1 + 3 * c₂) * ‖x - y‖ := by
  rcases hx with ⟨-, htx, hlox, hupx, hξx⟩
  rcases hy with ⟨-, hty, hloy, hupy, -⟩
  obtain ⟨hdt, hds⟩ := section3LocalChart_gap_chart_sub_le a Q x y
  have htxb : (Q (x - a)).fst ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact htx
  have htyb : (Q (y - a)).fst ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hty
  have hxi : (Q (x - a)).fst ∈ Metric.ball ξ (2 * r) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hξx
  have hδx : κ₁ * r ^ 2 ≤ section4FlatteningDelta ε (h 0) (h 1) (Q (x - a)).fst :=
    hthick _ hxi
  have hδxpos : 0 < section4FlatteningDelta ε (h 0) (h 1) (Q (x - a)).fst :=
    lt_of_lt_of_le (by positivity) hδx
  have hδy : 0 < section4FlatteningDelta ε (h 0) (h 1) (Q (y - a)).fst := by
    simp only [section4FlatteningDelta]
    linarith
  have hAy0 : 0 ≤ ((Q (y - a)).snd + ε / 2 - h 1 (Q (y - a)).fst) /
      section4FlatteningDelta ε (h 0) (h 1) (Q (y - a)).fst :=
    div_nonneg (by linarith) hδy.le
  have hAy1 : ((Q (y - a)).snd + ε / 2 - h 1 (Q (y - a)).fst) /
      section4FlatteningDelta ε (h 0) (h 1) (Q (y - a)).fst ≤ 1 := by
    rw [div_le_one hδy]
    simp only [section4FlatteningDelta]
    linarith
  have hratio := section3LocalChart_ratio_sub_le
    (A := (Q (x - a)).snd + ε / 2 - h 1 (Q (x - a)).fst) hδxpos hδy hAy0 hAy1
  have hl0 := section3LocalChart_value_lip hg hc₂ 0 htxb htyb
  have hl1 := section3LocalChart_value_lip hg hc₂ 1 htxb htyb
  have hct : c₂ * ‖(Q (x - a)).fst - (Q (y - a)).fst‖ ≤ c₂ * ‖x - y‖ :=
    mul_le_mul_of_nonneg_left hdt hc₂.le
  obtain ⟨a0, b0⟩ := abs_le.mp hl0
  obtain ⟨a1, b1⟩ := abs_le.mp hl1
  obtain ⟨as, bs⟩ := abs_le.mp hds
  have hA : |((Q (x - a)).snd + ε / 2 - h 1 (Q (x - a)).fst) -
      ((Q (y - a)).snd + ε / 2 - h 1 (Q (y - a)).fst)| ≤ (1 + c₂) * ‖x - y‖ := by
    rw [abs_le]
    constructor <;> linarith
  have hδd : |section4FlatteningDelta ε (h 0) (h 1) (Q (y - a)).fst -
      section4FlatteningDelta ε (h 0) (h 1) (Q (x - a)).fst| ≤ 2 * c₂ * ‖x - y‖ := by
    simp only [section4FlatteningDelta]
    rw [abs_le]
    constructor <;> linarith
  have h1 : |section3LocalChartU ε h a Q x - section3LocalChartU ε h a Q y| *
      section4FlatteningDelta ε (h 0) (h 1) (Q (x - a)).fst ≤
      (1 + c₂) * ‖x - y‖ + 2 * c₂ * ‖x - y‖ := by
    rw [← le_div_iff₀ hδxpos]
    refine hratio.trans (div_le_div_of_nonneg_right ?_ hδxpos.le)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hδx
    (abs_nonneg (section3LocalChartU ε h a Q x - section3LocalChartU ε h a Q y))
  linarith

theorem section3LocalChartInv_lip {R c₁ c₂ κ₁ ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hc₂ : 0 < c₂) (hκ₁ : 0 < κ₁)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)}
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r), κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t)
    {x y : Section4FlatteningE n} (hx : x ∈ section3GapSet Set.univ a Q ε R h ξ (2 * r))
    (hy : y ∈ section3GapSet Set.univ a Q ε R h ξ (2 * r)) :
    ‖section3LocalChartInv ε h a Q ξ r x - section3LocalChartInv ε h a Q ξ r y‖ ≤
      (1 + (2 + 6 * c₂) / κ₁) / r * ‖x - y‖ := by
  have hu := section3LocalChartU_sub_le hr hc₂ hκ₁ hg a Q hthick hx hy
  have hdt := (section3LocalChart_gap_chart_sub_le a Q x y).1
  have hv : 2 * r * |section3LocalChartU ε h a Q x - section3LocalChartU ε h a Q y| ≤
      (2 + 6 * c₂) / κ₁ / r * ‖x - y‖ := by
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have e : 2 * r * |section3LocalChartU ε h a Q x - section3LocalChartU ε h a Q y| *
        (κ₁ * r) = 2 * (|section3LocalChartU ε h a Q x - section3LocalChartU ε h a Q y| *
          (κ₁ * r ^ 2)) := by ring
    rw [e]
    linarith
  have hnorm : ‖section3LocalChartInv ε h a Q ξ r x - section3LocalChartInv ε h a Q ξ r y‖ =
      ‖Q (section3LocalChartInv ε h a Q ξ r x) - Q (section3LocalChartInv ε h a Q ξ r y)‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  rw [hnorm, section3LocalChartInv_chart hε.ne', section3LocalChartInv_chart hε.ne',
    ← WithLp.toLp_sub, Prod.mk_sub_mk]
  refine (section3LocalChart_norm_toLp_le _ _).trans ?_
  have e1 : r⁻¹ • ((Q (x - a)).fst - ξ) - r⁻¹ • ((Q (y - a)).fst - ξ) =
      r⁻¹ • ((Q (x - a)).fst - (Q (y - a)).fst) := by
    rw [← smul_sub]
    congr 1
    abel
  have e2 : 2 * r * section3LocalChartU ε h a Q x - r -
      (2 * r * section3LocalChartU ε h a Q y - r) =
      2 * r * (section3LocalChartU ε h a Q x - section3LocalChartU ε h a Q y) := by ring
  rw [e1, e2, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_pos hr, abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
  have ht1 : r⁻¹ * ‖(Q (x - a)).fst - (Q (y - a)).fst‖ ≤ r⁻¹ * ‖x - y‖ :=
    mul_le_mul_of_nonneg_left hdt (inv_nonneg.mpr hr.le)
  have e3 : (1 + (2 + 6 * c₂) / κ₁) / r * ‖x - y‖ =
      r⁻¹ * ‖x - y‖ + (2 + 6 * c₂) / κ₁ / r * ‖x - y‖ := by
    ring
  rw [e3]
  linarith

theorem section3LocalChartInv_contDiffOn (hn : 2 ≤ n) {R c₁ c₂ ε r s : ℝ} (hε : 0 < ε)
    (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) :
    ContDiffOn ℝ 1 (section3LocalChartInv ε h a Q ξ r)
      (section3GapSet Set.univ a Q ε R h ξ s) := by
  have hP1 := section3_flattening_c1 n hn ε R c₁ c₂ hε hR hc₁ hc₂ (h 0) (h 1)
    (section3LocalChart_geom_pair hg) a Q
  exact ((section3LocalChartTinv_contDiff Q ξ r ε).comp_contDiffOn hP1.2.1).mono
    (section3LocalChart_gap_subset a Q ε R h ξ s)

theorem section3LocalChartInv_fderiv_norm_le {R c₁ c₂ κ₁ ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hc₂ : 0 < c₂) (hκ₁ : 0 < κ₁)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)}
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r), κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t)
    {x : Section4FlatteningE n} (hx : x ∈ section3GapSet Set.univ a Q ε R h ξ (2 * r)) :
    ‖fderiv ℝ (section3LocalChartInv ε h a Q ξ r) x‖ ≤ (1 + (2 + 6 * c₂) / κ₁) / r := by
  have hopen := section3LocalChart_gap_isOpen a Q ε R h
    (fun i => (hg.1 i).2.2.continuousOn) ξ (2 * r)
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact section3LocalChartInv_lip hε hr hc₂ hκ₁ hg a Q hthick hy hx

end Inverse

end PaperFormalization.Internal
