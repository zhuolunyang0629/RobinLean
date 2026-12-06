module

public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import PaperFormalization.Internal.OrthonormalEpigraph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Collar shapes: the case `β > 1`

A derivative that is `β`-Hölder with `β > 1` is constant, so the charts are flat; for `n ≥ 2` a point of
the frontier of maximal norm then has frontier points of larger norm nearby, so a bounded open set with
`C¹,β` boundary has empty frontier. -/

set_option autoImplicit false

public section

open Set Filter Asymptotics
open scoped NNReal Topology

namespace PaperFormalization.Internal

/-- A Hölder estimate with exponent `β > 1` forces a zero derivative. -/
theorem section2_collar_hasFDerivAt_zero_of_holder {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {s : Set X} (hs : IsOpen s) {C β : ℝ} (hβ : 1 < β)
    (hg : ∀ a ∈ s, ∀ b ∈ s, ‖g a - g b‖ ≤ C * ‖a - b‖ ^ β) {a : X} (ha : a ∈ s) :
    HasFDerivAt g (0 : X →L[ℝ] Y) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ h in 𝓝 (0 : X), a + h ∈ s := by
    have ht : Tendsto (fun h : X => a + h) (𝓝 0) (𝓝 (a + 0)) :=
      (continuous_const.add continuous_id).tendsto (0 : X)
    rw [add_zero] at ht
    exact ht (hs.mem_nhds ha)
  have h2 : ∀ᶠ h in 𝓝 (0 : X), C * ‖h‖ ^ (β - 1) < c := by
    have hcont : Continuous (fun h : X => C * ‖h‖ ^ (β - 1)) :=
      continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr (by linarith)))
    have ht := hcont.tendsto (0 : X)
    rw [norm_zero, Real.zero_rpow (by linarith), mul_zero] at ht
    exact ht (gt_mem_nhds hc)
  filter_upwards [h1, h2] with h hh1 hh2
  simp only [_root_.zero_apply, sub_zero]
  rcases eq_or_ne h 0 with rfl | hne
  · simp
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
  have hb := hg (a + h) hh1 a ha
  rw [add_sub_cancel_left] at hb
  have he : ‖h‖ ^ β = ‖h‖ ^ (β - 1) * ‖h‖ := by
    rw [Real.rpow_sub_one hpos.ne', div_mul_cancel₀ _ hpos.ne']
  calc ‖g (a + h) - g a‖ ≤ C * ‖h‖ ^ β := hb
    _ = C * ‖h‖ ^ (β - 1) * ‖h‖ := by rw [he, mul_assoc]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh2.le (norm_nonneg _)

/-- A `C¹` profile whose derivative is `β`-Hölder with `β > 1` is linear on its ball. -/
theorem section2_collar_linear_of_holder {d : ℕ} {β : ℝ≥0} (hβ : 1 < β) {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf0 : f 0 = 0)
    (hf : ContDiffOn ℝ 1 f (Metric.ball 0 r))
    (hfH : MemHolder β (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r => fderiv ℝ f y)) :
    ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, f y = fderiv ℝ f 0 y := by
  obtain ⟨C, hC⟩ := hfH
  have hg : ∀ a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ∀ b ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ (C : ℝ) * ‖a - b‖ ^ (β : ℝ) := by
    intro a ha b hb
    have hd := hC.dist_le ⟨a, ha⟩ ⟨b, hb⟩
    rwa [dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at hd
  have hD : ∀ a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      HasFDerivAt (fderiv ℝ f) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] _) a := fun a ha =>
    section2_collar_hasFDerivAt_zero_of_holder Metric.isOpen_ball (by exact_mod_cast hβ) hg ha
  have hconst : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      fderiv ℝ f y = fderiv ℝ f 0 := fun y hy =>
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball 0 r).isPreconnected
      (fun a ha => (hD a ha).differentiableAt.differentiableWithinAt)
      (fun a ha => (hD a ha).fderiv) hy (Metric.mem_ball_self hr)
  have hfd : DifferentiableOn ℝ f (Metric.ball 0 r) := hf.differentiableOn (by norm_num)
  have heq := Metric.isOpen_ball.eqOn_of_fderiv_eq (convex_ball 0 r).isPreconnected hfd
    (fderiv ℝ f 0).differentiable.differentiableOn
    (fun y hy => by rw [hconst y hy, ContinuousLinearMap.fderiv]) (Metric.mem_ball_self hr)
    (by simp [hf0])
  intro y hy
  exact heq hy

/-- For `β > 1` and `n ≥ 2` a bounded open set with `C¹,β` boundary has empty frontier. -/
theorem section2_collar_frontier_eq_empty_of_one_lt {n : ℕ} (hn : 2 ≤ n) {β : ℝ≥0}
    (hβ : 1 < β) {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hBb : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin n))))
    (hB : Section2.section2_has_c1beta_boundary β B) :
    frontier (B : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
  by_contra hne
  have hcpt : IsCompact (frontier (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    hBb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨x, hx, hmax⟩ := hcpt.exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr hne)
    continuous_norm.continuousOn
  obtain ⟨r, hr, Q, f, hf0, hf, hfH, hchart⟩ := hB x hx
  have hlin := section2_collar_linear_of_holder hβ hr hf0 hf hfH
  set L := fderiv ℝ f 0 with hL_def
  set a : EuclideanSpace ℝ (Fin (n - 1)) := (Q x).fst with ha_def
  set b : ℝ := (Q x).snd with hb_def
  obtain ⟨w, hw0, hwl⟩ : ∃ w : EuclideanSpace ℝ (Fin (n - 1)), w ≠ 0 ∧
      0 ≤ inner ℝ a w + b * L w := by
    set w₀ : EuclideanSpace ℝ (Fin (n - 1)) :=
      EuclideanSpace.single (⟨0, by omega⟩ : Fin (n - 1)) (1 : ℝ) with hw₀_def
    have hw₀ : w₀ ≠ 0 := EuclideanSpace.orthonormal_single.ne_zero _
    by_cases h : 0 ≤ inner ℝ a w₀ + b * L w₀
    · exact ⟨w₀, hw₀, h⟩
    · refine ⟨-w₀, neg_ne_zero.mpr hw₀, ?_⟩
      rw [inner_neg_right, map_neg]
      linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hden : 0 < 2 * (‖w‖ + |L w|) := by positivity
  set τ := r / (2 * (‖w‖ + |L w|)) with hτ_def
  have hτ : 0 < τ := div_pos hr hden
  have hτw : τ * (‖w‖ + |L w|) = r / 2 := by
    rw [hτ_def]
    field_simp
  set y : EuclideanSpace ℝ (Fin (n - 1)) := τ • w with hy_def
  have hLw := abs_nonneg (L w)
  have hy : ‖y‖ < r := by
    rw [hy_def, norm_smul, Real.norm_of_nonneg hτ.le]
    nlinarith
  have hLy : |L y| < r := by
    rw [hy_def, map_smul, smul_eq_mul, abs_mul, abs_of_pos hτ]
    nlinarith
  have hfy : f y = L y := hlin y (mem_ball_zero_iff.mpr hy)
  have hpt : x + Q.symm (WithLp.toLp 2 (y, L y)) ∈ frontier (B : Set (EuclideanSpace ℝ (Fin n))) :=
    (mem_frontier_iff_eq_of_orthonormal_local_strict_epigraph x Q hf.continuousOn hchart hy
      hLy).mpr hfy
  have hle : ‖x + Q.symm (WithLp.toLp 2 (y, L y))‖ ≤ ‖x‖ := isMaxOn_iff.mp hmax _ hpt
  have hQp : Q (x + Q.symm (WithLp.toLp 2 (y, L y))) = WithLp.toLp 2 (a + y, b + L y) := by
    rw [map_add, Q.apply_symm_apply]
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [a, b]
  have hsq1 : ‖x + Q.symm (WithLp.toLp 2 (y, L y))‖ ^ 2 = ‖a + y‖ ^ 2 + (b + L y) ^ 2 := by
    rw [← Q.norm_map, hQp, WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hsq0 : ‖x‖ ^ 2 = ‖a‖ ^ 2 + b ^ 2 := by
    rw [← Q.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp [a, b]
  rw [norm_add_sq_real a y] at hsq1
  have hl : 0 ≤ inner ℝ a y + b * L y := by
    rw [hy_def, inner_smul_right, map_smul, smul_eq_mul]
    nlinarith
  have hy2 : 0 < ‖y‖ ^ 2 := by
    have : y ≠ 0 := smul_ne_zero hτ.ne' hw0
    have := norm_pos_iff.mpr this
    positivity
  have hlt : ‖x‖ ^ 2 < ‖x + Q.symm (WithLp.toLp 2 (y, L y))‖ ^ 2 := by
    nlinarith [sq_nonneg (L y)]
  nlinarith [norm_nonneg x, norm_nonneg (x + Q.symm (WithLp.toLp 2 (y, L y)))]

end PaperFormalization.Internal

end
