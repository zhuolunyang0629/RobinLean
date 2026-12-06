module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.Section5H10
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperFormalization.Internal.Section5ReducedDecayInterfaces
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5UHThinGeneralAux
public import PaperFormalization.Internal.Section5ReducedLinearAux
public import PaperFormalization.Internal.Section5MainCritArith
public import PaperFormalization.Internal.Section5MainCritSphere
public import PaperFormalization.Internal.Section5MainCritReduced
public import PaperFormalization.Internal.Section6ReducedStatement
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-! # Critical case for Theorem 1.4: the pointed reduced critical split on `ball 0 R` (`n = 2`)

Adapted from `section5_crit_reduced`, with the pointed Proposition 6.2 in place of Proposition 5.1
and no oddness. `γ = 1` (the μ-divided `μγ`). `vb` solves with `(F, G₁ + G₂)`; Dirichlet existence gives `v₂ ∈ H¹₀` with
`(0, G₂)`; `v₁ = vb − v₂` solves with `(F, G₁)`. Proposition 6.2 (i) for `v₁` at `(2τ, τ/2)` (`p = 1 + τ`,
`a = 1`, gap `δ = τ`), Proposition 6.2 (ii) for `v₂` at `(1, 1/2)` (`p = 1 = a`), `|v₂| ≤ CZ·Yκ·R`
(`section5_zero_boundary_scaled_bound_statement`), pointed outer amplitudes by `section5_tg_outer_le`;
`b = v₁ + v₂` gives `‖b − b(0)‖_{S_ρ} ≤ ‖v₁ − v₁(0)‖_{S_ρ} + ‖v₂ − v₂(0)‖_{S_ρ}`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section5

/-- Pointed splitting on a sphere: `b = v₁ + v₂` on the ball. -/
theorem section6_crit2_pointed_split {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (b v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hb : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R, b t = v₁ t + v₂ t) :
    eLpNorm (fun t => b t - b 0) 2 (section5SphereProbability d hd ρ hρ) ≤
      eLpNorm (fun t => v₁ t - v₁ 0) 2 (section5SphereProbability d hd ρ hρ) +
        eLpNorm (fun t => v₂ t - v₂ 0) 2 (section5SphereProbability d hd ρ hρ) := by
  have hb0 := hb 0 (mem_ball_self (hρ.trans hρR))
  have hae2 : (fun t => b t - b 0) =ᵐ[section5SphereProbability d hd ρ hρ]
      (fun t => (v₁ t - v₁ 0) + (v₂ t - v₂ 0)) := by
    filter_upwards [section5_sphere_ae_mem_ball d hd hρ hρR] with t ht
    rw [hb t ht, hb0]
    ring
  rw [eLpNorm_congr_ae hae2]
  exact eLpNorm_add_le (f := fun t => v₁ t - v₁ 0) (g := fun t => v₂ t - v₂ 0) one_le_two

/-- `ofReal (2 Z) = 2 ofReal Z`-form of the outer amplitude. -/
theorem section6_crit2_two_mul {a : ℝ≥0∞} {Z : ℝ} (h : a ≤ ENNReal.ofReal (2 * Z)) :
    a ≤ 2 * ENNReal.ofReal Z := by
  rwa [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat] at h

/-- The pointed reduced critical split (`n = 2`). -/
theorem section6_crit2_reduced (hP62 : section6_reduced_decay_2d_gap_controlled_statement)
    (hZB : section5_zero_boundary_scaled_bound_statement)
    (hDIR : reduced_dirichlet_exists_statement)
    (n : ℕ) (hn : 2 ≤ n) (hn₂ : n = 2) (hd : 1 ≤ n - 1) (R : ℝ) (hR : 0 < R) (τ : ℝ) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) :
    ∃ CT1 CT2 CZ : ℝ, 0 < CT1 ∧ 0 < CT2 ∧ 0 < CZ ∧
    ∀ (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ), γ = 1 →
    ∀ (vb : ↥(Sobolev.h1_subspace (⟨Metric.ball 0 R, Metric.isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))))))
      (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
      (G₁ G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (X Y κ K : ℝ),
    0 ≤ X → 0 ≤ Y → 0 ≤ κ → 0 ≤ K →
    section5_is_reduced_solution ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ ε 1 γ hε zero_lt_one hγ vb F
      (fun t => G₁ t + G₂ t) →
    MemLp G₂ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)) →
    section5WeightedNorm ε hε (2 * τ) (τ / 2) (Metric.ball 0 R) F ≤ ENNReal.ofReal X →
    section5WeightedNorm ε hε (2 * τ - 1) (τ / 2) (Metric.ball 0 R) G₁ ≤ ENNReal.ofReal X →
    section5WeightedNorm ε hε (1 - 1) (1 / 2) (Metric.ball 0 R) G₂ ≤ ENNReal.ofReal (Y * κ) →
    ∀ (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    ContinuousOn b (Metric.ball 0 R) →
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, |b t| ≤ K) →
    (vb.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 R)] b →
    ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R / 2 →
      eLpNorm (fun t => b t - b 0) 2 (section5SphereProbability (n - 1) hd ρ hρ) ≤
        ENNReal.ofReal ((CT1 * (2 * X + 2 * K) + CT1 * (2 * (CZ * Y * R)) * κ) * ρ +
          CT2 * (Y + 2 * (CZ * Y * R)) * κ * (ρ * Real.log (R / ρ))) := by
  have hT1x := hP62 n hn₂ hd R hR (2 * τ) (τ / 2) τ (by positivity) (by positivity)
    (by linarith) hτ
  obtain ⟨CT1, hCT1, hT1⟩ := hT1x
  have hT2x := hP62 n hn₂ hd R hR 1 (1 / 2) 1 one_pos (by norm_num) (by norm_num) one_pos
  obtain ⟨CT2, hCT2, hT2⟩ := hT2x
  have hZx := hZB n hn 1 (1 / 2) one_pos (by norm_num) (by norm_num)
  obtain ⟨CZ, hCZ, hZ⟩ := hZx
  refine ⟨CT1, CT2, CZ, hCT1, hCT2, hCZ, ?_⟩
  intro ε γ hε hγ hγ1 vb F G₁ G₂ X Y κ K hX hY hκ hK hsol hG2m hwF hwG1 hwG2 b hbc hbK hvbb ρ hρ
    hρR
  have hρR' : ρ < R := by linarith
  have hα : min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2)
      1 = 1 := by
    rw [section5_crit_alpha_eq_one (by exact_mod_cast hn) hγ1, min_self]
  -- v₂ from DIR, its L^∞ bound and Proposition 6.2 (ii)
  have hDx := hDIR (n - 1) R ε γ hR hε hγ G₂ hG2m
  obtain ⟨v₂, hv₂0, hv₂sol⟩ := hDx
  have hwF0 : section5WeightedNorm ε hε 1 (1 / 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)
      (fun _ : EuclideanSpace ℝ (Fin (n - 1)) => (0 : EuclideanSpace ℝ (Fin (n - 1)))) = 0 := by
    simp [section5WeightedNorm]
  have hwG2' : section5WeightedNorm ε hε (1 - 1) (1 / 2) (Metric.ball 0 R) G₂ < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt hwG2 ENNReal.ofReal_lt_top
  have hZy := hZ ε γ R hε hγ hR (fun _ => 0) G₂ v₂ hv₂0 hv₂sol (by rw [hwF0]; exact ENNReal.zero_lt_top)
    hwG2'
  have hL₂0 : 0 ≤ CZ * Y * R * κ := by positivity
  have hL2 : eLpNorm (v₂.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) ∞
      (volume.restrict (Metric.ball 0 R)) ≤ ENNReal.ofReal (CZ * Y * R * κ) := by
    refine hZy.trans ?_
    rw [hwF0, zero_add, show (1 : ℝ) + 1 - 2 * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have e : CZ * Y * R * κ = CZ * (Y * κ) * R := by ring
    rw [e, ENNReal.ofReal_mul (mul_nonneg hCZ.le (mul_nonneg hY hκ)), ENNReal.ofReal_mul hCZ.le]
    gcongr
  have hP2x := hT2 ε γ hε hγ (fun _ => 0) G₂ v₂ hv₂sol (by rw [hwF0]; exact ENNReal.zero_lt_top)
    hwG2'
  obtain ⟨w₂, hw₂c, hw₂ae, hw₂mem, hw₂lim, hw₂dec⟩ := hP2x
  have hw₂K := section5_crit_abs_le_of_ae hL₂0 w₂ _ hw₂c hw₂ae hL2
  -- v₁ = vb − v₂ and Proposition 6.2 (i)
  have hsol1 := section5_crit_diff_solution _ ε γ hε hγ vb v₂ F G₁ G₂ hsol hv₂sol
  have hP1x := hT1 ε γ hε hγ F G₁ ((1 : ℝ) • vb + (-1 : ℝ) • v₂) hsol1
    (lt_of_le_of_lt hwF ENNReal.ofReal_lt_top) (lt_of_le_of_lt hwG1 ENNReal.ofReal_lt_top)
  obtain ⟨w₁, hw₁c, hw₁ae, hw₁mem, hw₁lim, hw₁dec⟩ := hP1x
  have hfst := section5_reduced_linear_first_coordinate (n - 1)
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ vb v₂ 1 (-1)
  have hbsum : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, b t = w₁ t + w₂ t := by
    have hae : b =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)]
        (fun t => w₁ t + w₂ t) := by
      filter_upwards [hvbb, hw₁ae, hw₂ae, hfst] with t h1 h2 h3 h4
      rw [h2, h4, h3, ← h1]
      ring
    exact fun t ht => Measure.eqOn_open_of_ae_eq hae isOpen_ball hbc (hw₁c.add hw₂c) ht
  have hw₁K : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |w₁ t| ≤ K + CZ * Y * R * κ := by
    intro t ht
    have e : w₁ t = b t - w₂ t := by rw [hbsum t ht]; ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add (hbK t ht) (hw₂K t ht))
  have h0R : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Metric.ball 0 R := mem_ball_self hR
  have hA₁ := section6_crit2_two_mul (section5_tg_outer_le hd hR (c := w₁ 0) (hw₁K 0 h0R) w₁ hw₁c
    hw₁K hw₁mem hw₁lim)
  have hA₂ := section6_crit2_two_mul (section5_tg_outer_le hd hR (c := w₂ 0) (hw₂K 0 h0R) w₂ hw₂c
    hw₂K hw₂mem hw₂lim)
  -- the decay clauses at `ρ`
  have hd1 := hw₁dec ρ hρ hρR
  obtain ⟨hd1i, -⟩ := hd1
  have hd2 := hw₂dec ρ hρ hρR
  obtain ⟨-, hd2ii⟩ := hd2
  have hp1 : (1 + 2 * τ - 2 * (τ / 2) : ℝ) ≠
      min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2) 1 := by
    rw [hα]; intro h; linarith
  have hδ1 : τ ≤ |1 + 2 * τ - 2 * (τ / 2) -
      min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2) 1| := by
    rw [hα, show (1 + 2 * τ - 2 * (τ / 2) - 1 : ℝ) = τ by ring, abs_of_pos hτ]
  have hp2 : (1 + 1 - 2 * (1 / 2) : ℝ) =
      min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2) 1 := by
    rw [hα]; norm_num
  have hW1 := hd1i hp1 hδ1
  have hW2 := hd2ii hp2
  have hmin1 : min (min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 +
      4 * ((n : ℝ) - 2 + 2 / γ))) / 2) 1) (1 + 2 * τ - 2 * (τ / 2)) = 1 := by
    rw [hα]; exact min_eq_left (by linarith)
  have hmin2 : min (min ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 +
      4 * ((n : ℝ) - 2 + 2 / γ))) / 2) 1) (1 + 1 - 2 * (1 / 2)) = 1 := by
    rw [hα]; norm_num
  rw [hmin1, Real.rpow_one] at hW1
  rw [hmin2, Real.rpow_one] at hW2
  -- combine
  have hM1 := section5_crit_enn_sum hX hX (by positivity) hwF hwG1 hA₁
  have hM2 := section5_crit_enn_sum le_rfl (by positivity) hL₂0 (le_of_eq (hwF0.trans
    ENNReal.ofReal_zero.symm)) hwG2 hA₂
  have hW1' := hW1.trans (section5_crit_enn_mul hCT1.le (by positivity) hM1)
  have hW2' := hW2.trans (section5_crit_enn_mul hCT2.le (by positivity) hM2)
  have hsplit := section6_crit2_pointed_split hd hρ hρR' b w₁ w₂ hbsum
  have hlog : 0 ≤ ρ * Real.log (R / ρ) :=
    mul_nonneg hρ.le (Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith))
  refine hsplit.trans ((add_le_add hW1' hW2').trans
    ((le_of_eq (ENNReal.ofReal_add ?_ ?_).symm).trans ?_))
  · positivity
  · exact mul_nonneg (by positivity) hlog
  · exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The two-part pointed sphere bound gives the clamped critical profile on `(0, R/4)`. -/
theorem section6_crit2_decay_profile {d : ℕ} (hd : 1 ≤ d) {R A₁ A₂ B κ c₀ : ℝ}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (hdec : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R / 2 / 2 →
      eLpNorm (fun t => b t - c₀) 2 (section5SphereProbability d hd ρ hρ) ≤
        ENNReal.ofReal ((A₁ + A₂ * κ) * ρ + B * κ * (ρ * Real.log (R / 2 / ρ)))) :
    ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R / 4 →
      eLpNorm (fun t => b t - c₀) 2 (section5SphereProbability d hd ρ hρ) ≤
        ENNReal.ofReal (max 0 ((A₁ + A₂ + B) * ρ * (1 + κ * Real.log (R / ρ)))) := by
  intro ρ hρ hρR
  refine (hdec ρ hρ (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (section5_crit_profile_le hρ hρR hA₁ hA₂ hB hκ).trans (le_max_right _ _)

end PaperFormalization.Internal

end
