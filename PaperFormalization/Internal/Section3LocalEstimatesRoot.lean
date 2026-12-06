module

public import PaperFormalization.Internal.Section3LocalEstimatesRootStatement
public import PaperFormalization.Internal.Section3LocalEstimatesRootFirst
public import PaperFormalization.Internal.GapDomainBoundary
public import PaperFormalization.Internal.Section3NormUtil
public import PaperFormalization.Internal.Section3FirstEstimateData
public import PaperFormalization.Internal.Section3LocalChartMaps
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Section 3 root: Theorem 3.1 conditional on the Dong premise

`section3_local_estimates_of_dong27_of_mean_control` proves
`section3_local_estimates_of_dong27_statement` (the Dong premise implies the frozen root
`section3_local_estimates`) from the gap domain existence (`section3_gap_domain_exists`), the first
estimate (`section3_first_estimate`), the averaged `L²` shift (`section3_averageL2_shift`) and the
mean control, taken as the explicit hypothesis `section3_local_estimates_root_mean_input` (the
verbatim body of `section3_mean_control_statement`). The constants are `C₁` from the first estimate
and `C₂ = C₁ (1 + C (1 + γ))` with `C` from the mean control. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- The 2r gap patch of a legal centre is a measurable subset of `W` of positive finite volume. -/
theorem section3_local_estimates_root_patch_facts {n : ℕ}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R c₁ c₂ : ℝ} (hε : 0 < ε) {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h 0 (R / 2)) :
    MeasurableSet (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst)) ∧
      0 < volume (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst)) ∧
      volume (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst)) < (∞ : ℝ≥0∞) ∧
      section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst) ⊆
        (W : Set (EuclideanSpace ℝ (Fin n))) := by
  have hsub : section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
      (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst) ⊆
      (W : Set (EuclideanSpace ℝ (Fin n))) := fun x hx => hx.1
  have hopen := section3LocalChart_gap_isOpen a Q ε R h (fun i => (hg.1 i).2.2.continuousOn)
    (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst)
  rw [← section3_first_estimate_gapSet_eq (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h hW]
    at hopen
  have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by
    unfold section3Scale
    have : 0 < ε + ‖(Q (x₀ - a)).fst‖ ^ 2 := by positivity
    positivity
  have hmem : x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
      (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst) := by
    obtain ⟨hxW, h1, h2, h3, -⟩ := hx₀
    exact ⟨hxW, h1, h2, h3, by rw [sub_self, norm_zero]; positivity⟩
  refine ⟨hopen.measurableSet, hopen.measure_pos volume ⟨x₀, hmem⟩, ?_, hsub⟩
  exact (measure_mono hsub).trans_lt hb.measure_lt_top

/-- The final `ℝ≥0∞` bookkeeping of the root: (3.1), the mean shift and the mean control
give (3.2) with `C₂ = C₁ (1 + K)`. -/
theorem section3_local_estimates_root_combine {L a₀ a m J G Y : ℝ≥0∞} {C₁ K : ℝ}
    (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (h1 : L ≤ ENNReal.ofReal C₁ * (a₀ + J + G))
    (h2 : a₀ ≤ a + m) (h3 : m ≤ ENNReal.ofReal K * (a + J + G + Y)) :
    L ≤ ENNReal.ofReal (C₁ * (1 + K)) * (a + J + G + Y) := by
  calc L ≤ ENNReal.ofReal C₁ * (a₀ + J + G) := h1
    _ ≤ ENNReal.ofReal C₁ * ((a + J + G + Y) + ENNReal.ofReal K * (a + J + G + Y)) := by
        gcongr ENNReal.ofReal C₁ * ?_
        calc a₀ + J + G ≤ (a + m) + J + G := by gcongr
          _ = (a + J + G) + m := by ring
          _ ≤ (a + J + G + Y) + ENNReal.ofReal K * (a + J + G + Y) :=
              add_le_add le_self_add h3
    _ = ENNReal.ofReal (C₁ * (1 + K)) * (a + J + G + Y) := by
        rw [ENNReal.ofReal_mul hC₁, ENNReal.ofReal_add zero_le_one hK, ENNReal.ofReal_one]
        ring

/-- Theorem 3.1 conditional on the Dong premise, from the gap domain existence
(`section3_gap_domain_exists`), the first estimate (`section3_first_estimate`), the averaged `L²`
shift (`section3_averageL2_shift`) and the mean control, taken as the explicit hypothesis
`section3_local_estimates_root_mean_input` (the verbatim body of `section3_mean_control_statement`). -/
theorem section3_local_estimates_of_dong27_of_mean_control
    (hM : section3_local_estimates_root_mean_input) :
    section3_local_estimates_of_dong27_statement := by
  intro hDong27 n hn β hβ_pos hβ_lt γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨C₁, hC₁, hE1⟩ :=
    section3_first_estimate hDong27 n hn β hβ_pos hβ_lt γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨C, hC, hM'⟩ := hM n hn β hβ_pos hβ_lt γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  refine ⟨C₁, hC₁, fun γ hγ => ?_⟩
  have hγpos : 0 < γ := hγ₀.trans_le hγ
  have hK : 0 ≤ C * (1 + γ) := by positivity
  refine ⟨C₁ * (1 + C * (1 + γ)), by positivity, ?_⟩
  intro ε hε hεR a Q h hg
  obtain ⟨W, hW, hb, hl⟩ := section3_gap_domain_exists n hn R c₁ c₂ ε hR hc₁ hε a Q h hg
  refine ⟨W, hW, hb, hl, ?_⟩
  intro g u hgH hrobin x₀ hx₀
  dsimp only
  intro hlegal
  obtain ⟨v, hv, hvae, hsup, hL⟩ :=
    hE1 γ ε hγ hε hεR a Q h hg W hb hl hW g u hgH hrobin x₀ hx₀ hlegal
  have hmean := hM' γ ε hγ hε hεR a Q h hg W hb hl hW g u hgH hrobin x₀ hx₀ hlegal v hv hvae hsup
  obtain ⟨hmeas, hpos, hfin, hsub⟩ := section3_local_estimates_root_patch_facts hb hε hg hW hx₀
  have hmem : MemLp (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) 2
      (volume.restrict (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst))) :=
    (Lp.memLp u.val.fst).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hshift := section3_averageL2_shift n _ _
    (section3Mean (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
      (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst)) u.val.fst)
    ((g 0 0 + g 1 0) / 2) hmeas hpos hfin hmem
  exact ⟨v, hv, hvae, hL, section3_local_estimates_root_combine hC₁.le hK hL hshift hmean⟩

end PaperFormalization.Internal

end
