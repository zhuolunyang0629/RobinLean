module

public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set

/-! # Fixed-shape character helpers: chart bounds, frame coordinates and recentring of a `C¹,β` chart

A chart `(r, Q, f)` of `W` at `x₀` with `f 0 = 0`, `f ∈ C¹(B(0, r))` and `Df` `β`-Hölder with constant
`C₀` has `‖Df‖ ≤ K := ‖Df 0‖ + C₀ r^β` and `|f| ≤ K r` on `B(0, r)`. A frontier point `x` of `W`
in the cylinder lies on the graph (`section2_fixed_shape_on_graph`), and the recentred chart
`g y = f (y' + y) - f y'` (same frame `Q`) is a chart of `W` at `x` on every radius `ρ ≤ r / 2`
when `dist x x₀ < r / 2`, with chart bound `2 K r + K + C₀` (`section2_fixed_shape_recentre`). -/

set_option autoImplicit false

public section

open Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization.Section2

/-- Pointwise bounds of a `C¹` chart function with Hölder derivative on `B(0, r)`, `f 0 = 0`. -/
theorem section2_fixed_shape_chart_pointwise {m : ℕ} (β : ℝ≥0) {r : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf0 : f 0 = 0)
    (hfC : ContDiffOn ℝ 1 f (Metric.ball 0 r)) {C₀ : ℝ≥0}
    (hH : HolderWith C₀ β
      (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r => fderiv ℝ f y)) :
    ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r,
      ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f 0‖ + C₀ * r ^ (β : ℝ) ∧
      |f y| ≤ (‖fderiv ℝ f 0‖ + C₀ * r ^ (β : ℝ)) * r := by
  have hD : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r,
      ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f 0‖ + C₀ * r ^ (β : ℝ) := by
    intro y hy
    have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r :=
      Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hy))
    have hd := hH.dist_le (⟨y, hy⟩ : Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) ⟨0, h0⟩
    simp only [Subtype.dist_eq] at hd
    have hyr : dist y 0 ^ (β : ℝ) ≤ r ^ (β : ℝ) :=
      Real.rpow_le_rpow dist_nonneg (le_of_lt (Metric.mem_ball.1 hy)) (NNReal.coe_nonneg β)
    have hC : (C₀ : ℝ) * dist y 0 ^ (β : ℝ) ≤ C₀ * r ^ (β : ℝ) :=
      mul_le_mul_of_nonneg_left hyr (NNReal.coe_nonneg C₀)
    have htri : ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f 0‖ + dist (fderiv ℝ f y) (fderiv ℝ f 0) := by
      have := norm_sub_norm_le (fderiv ℝ f y) (fderiv ℝ f 0)
      rw [dist_eq_norm]
      linarith
    linarith
  refine fun y hy => ⟨hD y hy, ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r :=
    Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hy))
  have hdiff : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r, DifferentiableAt ℝ f z :=
    fun z hz => (hfC.differentiableOn one_ne_zero z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hmv := (convex_ball (0 : EuclideanSpace ℝ (Fin m)) r).norm_image_sub_le_of_norm_fderiv_le
    hdiff hD h0 hy
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
  have hK : 0 ≤ ‖fderiv ℝ f 0‖ + C₀ * r ^ (β : ℝ) :=
    add_nonneg (norm_nonneg _) (mul_nonneg (NNReal.coe_nonneg C₀) (Real.rpow_nonneg (le_of_lt
      (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hy))) _))
  exact hmv.trans (mul_le_mul_of_nonneg_left (le_of_lt (mem_ball_zero_iff.1 hy)) hK)

/-- Frame coordinates `x = x₀ + Q⁻¹(y, t)` of a point. -/
theorem section2_fixed_shape_frame {n : ℕ} (x₀ p : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    p = x₀ + Q.symm (WithLp.toLp 2 ((Q (p - x₀)).fst, (Q (p - x₀)).snd)) ∧
      ‖(Q (p - x₀)).fst‖ ≤ dist p x₀ ∧ |(Q (p - x₀)).snd| ≤ dist p x₀ := by
  have h1 : WithLp.toLp 2 ((Q (p - x₀)).fst, (Q (p - x₀)).snd) = Q (p - x₀) := rfl
  refine ⟨by rw [h1, LinearIsometryEquiv.symm_apply_apply]; abel, ?_, ?_⟩
  · rw [dist_eq_norm, ← Q.norm_map]
    exact WithLp.norm_fst_le (x := Q (p - x₀))
  · rw [dist_eq_norm, ← Q.norm_map, ← Real.norm_eq_abs]
    exact WithLp.norm_snd_le (x := Q (p - x₀))

/-- A frontier point `x` lying in the chart cylinder of `x₀` is on the graph: `f y = t` for its
frame coordinates `(y, t)`. -/
theorem section2_fixed_shape_on_graph {n : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hfc : ContinuousOn f (Metric.ball 0 r))
    (hchart : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
      (x₀ + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔ f y < t))
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    (hxr : dist x x₀ < r) :
    f (Q (x - x₀)).fst = (Q (x - x₀)).snd := by
  have hYc : Continuous (fun p : EuclideanSpace ℝ (Fin n) => (Q (p - x₀)).fst) := by
    have h := (WithLp.continuous_fst ..).comp (Q.continuous.comp (continuous_sub_right x₀))
    exact h
  have hTc : Continuous (fun p : EuclideanSpace ℝ (Fin n) => (Q (p - x₀)).snd) := by
    have h := (WithLp.continuous_snd ..).comp (Q.continuous.comp (continuous_sub_right x₀))
    exact h
  obtain ⟨hxrep, hYx, hTx⟩ := section2_fixed_shape_frame x₀ x Q
  have hYr : ‖(Q (x - x₀)).fst‖ < r := lt_of_le_of_lt hYx hxr
  have hTr : |(Q (x - x₀)).snd| < r := lt_of_le_of_lt hTx hxr
  have hxW : x ∉ (W : Set (EuclideanSpace ℝ (Fin n))) := by
    have := hx.2
    rwa [W.isOpen.interior_eq] at this
  have hle : (Q (x - x₀)).snd ≤ f (Q (x - x₀)).fst := by
    refine le_of_not_gt fun hlt => ?_
    have hmem := (hchart _ _ hYr hTr).2 hlt
    rw [← hxrep] at hmem
    exact hxW hmem
  refine le_antisymm (le_of_not_gt fun hlt => ?_) hle
  have hfY : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) => f (Q (p - x₀)).fst) x :=
    ContinuousAt.comp (f := fun p : EuclideanSpace ℝ (Fin n) => (Q (p - x₀)).fst)
      (hfc.continuousAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hYr)))
      hYc.continuousAt
  have hev1 : ∀ᶠ p in 𝓝 x, ‖(Q (p - x₀)).fst‖ < r :=
    (continuous_norm.comp hYc).continuousAt.eventually_lt continuousAt_const hYr
  have hev2 : ∀ᶠ p in 𝓝 x, |(Q (p - x₀)).snd| < r :=
    (continuous_abs.comp hTc).continuousAt.eventually_lt continuousAt_const hTr
  have hev3 : ∀ᶠ p in 𝓝 x, (Q (p - x₀)).snd < f (Q (p - x₀)).fst :=
    hTc.continuousAt.eventually_lt hfY hlt
  obtain ⟨p, hpW, ⟨hp1, hp2⟩, hp3⟩ :=
    ((mem_closure_iff_frequently.1 hx.1).and_eventually ((hev1.and hev2).and hev3)).exists
  have hprep := (section2_fixed_shape_frame x₀ p Q).1
  rw [hprep] at hpW
  have := (hchart _ _ hp1 hp2).1 hpW
  linarith

/-- Recentring a chart of `W` at `x₀` (radius `r`, Hölder constant `C₀`) at a frontier point `x`
with `dist x x₀ < r / 2`: `g y = f (y' + y) - f y'` on `B(0, ρ)`, `ρ ≤ r / 2`, same frame `Q`. -/
theorem section2_fixed_shape_recentre {n : ℕ} (β : ℝ≥0)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hf0 : f 0 = 0)
    (hfC : ContDiffOn ℝ 1 f (Metric.ball 0 r)) {C₀ : ℝ≥0}
    (hH : HolderWith C₀ β
      (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r => fderiv ℝ f y))
    (hchart : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < r → |t| < r →
      (x₀ + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔ f y < t))
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    (hxx₀ : dist x x₀ < r / 2) (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r / 2) :
    ∃ g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      g 0 = 0 ∧ ContDiffOn ℝ 1 g (Metric.ball 0 ρ) ∧
      (Section3.section3SupNorm (Metric.ball 0 ρ) g +
        Section3.section3SupNorm (Metric.ball 0 ρ) (fderiv ℝ g) +
        Section3.section3HolderSeminorm β (Metric.ball 0 ρ) (fderiv ℝ g) ≤
          ENNReal.ofReal (2 * ((‖fderiv ℝ f 0‖ + C₀ * r ^ (β : ℝ)) * r) +
            (‖fderiv ℝ f 0‖ + C₀ * r ^ (β : ℝ)) + C₀)) ∧
      ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < ρ → |t| < ρ →
        (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔ g y < t) := by
  have hr : 0 < r := by linarith
  obtain ⟨hxrep, hYx, hTx⟩ := section2_fixed_shape_frame x₀ x Q
  have hgraph := section2_fixed_shape_on_graph W x₀ Q hfC.continuousOn hchart x hx (by linarith)
  set y' : EuclideanSpace ℝ (Fin (n - 1)) := (Q (x - x₀)).fst with hy'def
  set t' : ℝ := (Q (x - x₀)).snd with ht'def
  set K : ℝ := ‖fderiv ℝ f 0‖ + C₀ * r ^ (β : ℝ) with hKdef
  have hK0 : 0 ≤ K :=
    add_nonneg (norm_nonneg _) (mul_nonneg (NNReal.coe_nonneg C₀) (Real.rpow_nonneg hr.le _))
  have h2Kr : 0 ≤ 2 * (K * r) := mul_nonneg zero_le_two (mul_nonneg hK0 hr.le)
  have hpt := section2_fixed_shape_chart_pointwise β hf0 hfC hH
  have hy'r : ‖y'‖ < r / 2 := lt_of_le_of_lt hYx hxx₀
  have ht'r : |t'| < r / 2 := lt_of_le_of_lt hTx hxx₀
  have hmaps : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) ρ,
      y' + y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r := by
    intro y hy
    rw [mem_ball_zero_iff] at hy ⊢
    linarith [norm_add_le y' y]
  have hy'ball : y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r :=
    mem_ball_zero_iff.2 (by linarith)
  refine ⟨fun y => f (y' + y) - f y', by simp, ?_, ?_, ?_⟩
  · refine ContDiffOn.sub ?_ contDiffOn_const
    exact hfC.comp (contDiff_const.add contDiff_id).contDiffOn (fun y hy => hmaps y hy)
  · have hder : ∀ y, fderiv ℝ (fun y => f (y' + y) - f y') y = fderiv ℝ f (y' + y) := by
      intro y
      rw [fderiv_sub_const, fderiv_comp_add_left]
    have h1 : Section3.section3SupNorm (Metric.ball 0 ρ) (fun y => f (y' + y) - f y') ≤
        ENNReal.ofReal (2 * (K * r)) := by
      refine (section3SupNorm_le_iff _ _ _ h2Kr).2 fun y hy => ?_
      rw [Real.norm_eq_abs]
      have ha := (hpt _ (hmaps y hy)).2
      have hb := (hpt _ hy'ball).2
      calc |f (y' + y) - f y'| ≤ |f (y' + y)| + |f y'| := abs_sub _ _
        _ ≤ 2 * (K * r) := by linarith
    have h2 : Section3.section3SupNorm (Metric.ball 0 ρ) (fderiv ℝ (fun y => f (y' + y) - f y')) ≤
        ENNReal.ofReal K := by
      refine (section3SupNorm_le_iff _ _ _ hK0).2 fun y hy => ?_
      rw [hder]
      exact (hpt _ (hmaps y hy)).1
    have h3 : Section3.section3HolderSeminorm β (Metric.ball 0 ρ)
        (fderiv ℝ (fun y => f (y' + y) - f y')) ≤ (C₀ : ℝ≥0∞) := by
      unfold Section3.section3HolderSeminorm
      refine HolderWith.eHolderNorm_le ?_
      intro y₁ y₂
      simp only [hder]
      have := hH ⟨y' + y₁, hmaps y₁ y₁.2⟩ ⟨y' + y₂, hmaps y₂ y₂.2⟩
      simpa [Subtype.edist_eq, edist_add_left] using this
    calc _ ≤ ENNReal.ofReal (2 * (K * r)) + ENNReal.ofReal K + (C₀ : ℝ≥0∞) := by gcongr
      _ = ENNReal.ofReal (2 * (K * r) + K + C₀) := by
        rw [ENNReal.ofReal_add (add_nonneg h2Kr hK0) (NNReal.coe_nonneg C₀),
          ENNReal.ofReal_add h2Kr hK0, ENNReal.ofReal_coe_nnreal]
  · intro y t hy ht
    have hsum : x + Q.symm (WithLp.toLp 2 (y, t)) =
        x₀ + Q.symm (WithLp.toLp 2 (y' + y, t' + t)) := by
      have hadd : WithLp.toLp 2 (y' + y, t' + t) =
          WithLp.toLp 2 (y', t') + WithLp.toLp 2 ((y, t) : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := rfl
      rw [hadd, map_add, ← add_assoc, ← hxrep]
    rw [hsum, hchart (y' + y) (t' + t) (mem_ball_zero_iff.1 (hmaps y (mem_ball_zero_iff.2 hy)))
      (by linarith [abs_add_le t' t]), ← hgraph]
    show f (y' + y) < f y' + t ↔ f (y' + y) - f y' < t
    constructor <;> intro h <;> linarith

end PaperFormalization.Internal

end
