module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section8S3CVGlobal
public import PaperFormalization.Internal.Section5UHThinGeneralAux
public import PaperFormalization.Internal.Section5UHThinSymmetricNorms
public import PaperFormalization.Internal.Section5UHThinSymmetricArith
public import PaperFormalization.Internal.Section5UHS3Global
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5GapScales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # Section 8: the initial gradient bound from the variable Theorem 3.1

Variable analogue of the first half of `section5_tg_grad_start`: the first estimate of the variable
Theorem 3.1 (`section8_s3cv_global_representative`) at every admissible centre of the half gap, with the
averaged `L²` bound `‖V‖ ≤ K`, gives `|∇V| ≤ Kg K (ε + |t|²)^{-1/2}`. With `gᵢ(0) = 0` the
Robin-weighted centre value is `0` and `J = 0`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Internal.A52

theorem section8_grad_start_of_nodes : s8_grad_start_of_nodes_statement := by
  intro hT31 hD n hn γ₀ Λ R c₁ c₂ θ hR hγ₀ hc₁ hc₂ hθ hθ1
  obtain ⟨C₁, C₂, hC₁, hC₂, hA1⟩ := section8_s3cv_global_representative hT31 hD n hn θ hθ hθ1 γ₀ Λ R
    c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨Kg, hKg⟩ : ∃ Kg : ℝ, Kg = max 1 (4 * C₁ * (1 + 2 * max 1 R)) := ⟨_, rfl⟩
  have hKg1 : 1 ≤ Kg := by rw [hKg]; exact le_max_left _ _
  have hKgC : 4 * C₁ * (1 + 2 * max 1 R) ≤ Kg := by rw [hKg]; exact le_max_right _ _
  refine ⟨Kg, hKg1, ?_⟩
  intro ε hε hεR4 hεR16 a Q h hgeom W hb hl hW Γ g u V K hK hbond hsol hV hVu hVbd hg0 hgθ
  have hθ1' : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1.le
  have hgapW : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ s =
        section3GapSet Set.univ a Q ε R h ξ s :=
    fun ξ s => section5_ts_gapSet_W hW ξ s
  have hNsubW : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      section3GapSet Set.univ a Q ε R h ξ s ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) := by
    intro ξ s; rw [← hgapW ξ s]; exact section5_sg_gapSet_subset _ _ _ _ _ _ _ _
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) :=
    fun i => (hgeom.1 i).2.2.continuousOn
  have hNopen : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      IsOpen (section3GapSet Set.univ a Q ε R h ξ s) :=
    fun ξ s => section5_uh_gap_set_isOpen a Q ε R h hhc ξ s
  have hA1x := hA1 ε hε hεR4 a Q h hgeom W hb hl hW Γ g u V hbond
    (fun i => lt_of_le_of_lt (hgθ i) ENNReal.ofReal_lt_top) hsol hV hVu
  have hleg : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ‖(Q (x₀ - a)).fst‖ + 2 * section3Scale ε (Q (x₀ - a)).fst ≤ R := by
    intro x₀ hx₀
    have hξ : ‖(Q (x₀ - a)).fst‖ ≤ R / 2 := by
      have := hx₀.2.2.2.2; rw [sub_zero] at this; exact this.le
    exact (section5_legal_small_gap_scale (n - 1) R ε (Q (x₀ - a)).fst hR hε hεR16 hξ).le
  -- the first estimate at every admissible centre
  have hcentre : ∀ x₀ ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ∀ m : ℝ, 0 ≤ m →
      section3AverageL2 (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst)) V ≤ ENNReal.ofReal m →
      ∀ y ∈ section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
        (section3Scale ε (Q (x₀ - a)).fst),
      ‖fderiv ℝ V y‖ ≤ C₁ * (m + section3Scale ε (Q (x₀ - a)).fst ^ (θ : ℝ) * (2 * K)) /
        section3Scale ε (Q (x₀ - a)).fst := by
    intro x₀ hx₀ m hm havg y hy
    have hx₀W : x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h 0 (R / 2) := by
      rw [hgapW]; exact hx₀
    obtain ⟨hL1, -⟩ := hA1x x₀ hx₀W (hleg x₀ hx₀)
    have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
    have hsubN₂ : section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst) ⊆
          (W : Set (EuclideanSpace ℝ (Fin n))) :=
      section5_sg_gapSet_subset _ _ _ _ _ _ _ _
    refine section5_ts_grad_of_s3 hr hC₁.le hm (by positivity) (by positivity) hL1 ?_
      (section5_ts_J_zero g hg0 _) (section5_ts_G_le hK g hgθ _ _) y (by rw [hgapW]; exact hy)
    rw [section5_ts_avgL2_congr (hgapW _ _) (g := V) ?_]
    · exact havg
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubN₂ hVu] with x hx
      rw [hg0 0, hg0 1, ← hx]; ring
  -- the gradient bound `‖∇V‖ ≤ Kg K (ε + |t|²)^{-1/2}` on the half gap
  have hgrad : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ Kg * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hr : 0 < section3Scale ε (Q (x - a)).fst := by unfold section3Scale; positivity
    have hmeas := (hNopen (Q (x - a)).fst (2 * section3Scale ε (Q (x - a)).fst)).measurableSet
    have havg : section3AverageL2 (section3GapSet Set.univ a Q ε R h
        (Q (x - a)).fst (2 * section3Scale ε (Q (x - a)).fst)) V ≤ ENNReal.ofReal K :=
      section5_ts_avgL2_le _ V K ((hV.continuousOn.mono (hNsubW _ _)).aestronglyMeasurable hmeas)
        ((ae_restrict_iff' hmeas).2 (Eventually.of_forall fun y hy => hVbd y (hNsubW _ _ hy)))
    have hxN : x ∈ section3GapSet Set.univ a Q ε R h (Q (x - a)).fst
        (section3Scale ε (Q (x - a)).fst) :=
      ⟨trivial, hx.2.1, hx.2.2.1, hx.2.2.2.1, by rw [sub_self, norm_zero]; exact hr⟩
    have h1 := hcentre x hx K hK havg x hxN
    have hrR : section3Scale ε (Q (x - a)).fst ≤ R := by
      linarith [norm_nonneg (Q (x - a)).fst, hleg x hx]
    have h2 := section5_ts_grad_arith (r := section3Scale ε (Q (x - a)).fst) hC₁.le hK
      (by positivity) hθ1' (by positivity : 0 < ε + ‖(Q (x - a)).fst‖ ^ 2) rfl hrR h1
    calc ‖fderiv ℝ V x‖ ≤ 4 * C₁ * (1 + 2 * max 1 R) * K *
          (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := h2
      _ ≤ Kg * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by gcongr
  exact hgrad

end PaperFormalization.Internal

end
