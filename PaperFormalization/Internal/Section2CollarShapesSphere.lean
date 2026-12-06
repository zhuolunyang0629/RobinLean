module

public import PaperFormalization.Internal.Section2CollarShapesLocal
import PaperFormalization.Internal.Section2PhaseGeometryLemmas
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

/-! # Collar shapes: charts on the bounding sphere

Near a point of the sphere `‖x‖ = R`, the ball `B(0,R)` is the strict epigraph of the cap profile
`R - √(R² - ‖y‖²)`, whose derivative is `β`-Hölder for `β ≤ 1` (and trivially when `n ≤ 1`). -/

set_option autoImplicit false

public section

open Set
open scoped NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

/-- The lower spherical cap profile `R - √(R² - ‖y‖²)`. -/
noncomputable def section2CollarCap {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  R - Real.sqrt (R ^ 2 - ‖y‖ ^ 2)

theorem section2_collar_cap_contDiffOn {d : ℕ} {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ 2 (section2CollarCap (d := d) R) (Metric.ball 0 R) := by
  apply contDiffOn_const.sub
  refine (contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).sqrt ?_
  intro y hy
  rw [mem_ball_zero_iff] at hy
  have h0 : 0 ≤ ‖y‖ := norm_nonneg y
  nlinarith

/-- The derivative of the cap profile is `β`-Hölder on every smaller ball when `β ≤ 1`. -/
theorem section2_collar_cap_holder {d : ℕ} {R r : ℝ} (hR : 0 < R) (hrR : r < R)
    {β : ℝ≥0} (hβ : β ≤ 1) :
    MemHolder β (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r =>
      fderiv ℝ (section2CollarCap (d := d) R) y) := by
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ (section2CollarCap (d := d) R) y)
      (Metric.ball 0 R) :=
    (section2_collar_cap_contDiffOn hR).fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have h2 : ContDiffOn ℝ 1 (fun y => fderiv ℝ (section2CollarCap (d := d) R) y)
      (Metric.closedBall 0 r) := h1.mono (Metric.closedBall_subset_ball hrR)
  obtain ⟨K, hK⟩ := (h2.locallyLipschitzOn (convex_closedBall 0 r)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 r)
  have hK' := lipschitzOnWith_iff_restrict.mp (hK.mono (s := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
    Metric.ball_subset_closedBall)
  have hD : ∀ a b : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      edist a b ≤ ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ≥0∞) := by
    intro a b
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have ha := mem_ball_zero_iff.mp a.2
    have hb := mem_ball_zero_iff.mp b.2
    have : dist a b ≤ ‖(a : EuclideanSpace ℝ (Fin d))‖ + ‖(b : EuclideanSpace ℝ (Fin d))‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact norm_sub_le _ _
    linarith
  exact ⟨_, (holderWith_one.mpr hK').of_le hD hβ⟩



/-- Charts of a set agreeing with the ball `B(0,R)` near a point of its bounding sphere. -/
theorem section2_collar_sphere_chart {n : ℕ} {β : ℝ≥0} (hβ : β ≤ 1 ∨ n ≤ 1) {R : ℝ}
    (hR : 0 < R) {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ = R)
    (Q₀ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ} (hs : 0 < s)
    (hK : ∀ w, dist w z < s → (w ∈ K ↔ ‖w‖ < R)) :
    section2CollarChartAt β K z := by
  unfold section2CollarChartAt
  set r := min (R / 2) (s / 2) with hr_def
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hrR : r ≤ R / 2 := min_le_left _ _
  have hrs : r ≤ s / 2 := min_le_right _ _
  set v : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := WithLp.toLp 2 (0, -R) with hv_def
  have hvn : ‖v‖ = R := by
    have h2 : ‖v‖ ^ 2 = R ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [v]
    exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp h2
  have hv : ‖Q₀ z‖ = ‖v‖ := by rw [Q₀.norm_map, hz, hvn]
  set Q := Q₀.trans (Submodule.reflection (ℝ ∙ (Q₀ z - v))ᗮ) with hQ_def
  have hQz : Q z = v := Submodule.reflection_sub hv
  refine ⟨r, hr, Q, section2CollarCap R, ?_,
    ((section2_collar_cap_contDiffOn hR).of_le (by norm_num)).mono
      (Metric.ball_subset_ball (by linarith)), ?_, ?_⟩
  · simp [section2CollarCap, Real.sqrt_sq hR.le]
  · rcases hβ with hβ | hn
    · exact section2_collar_cap_holder hR (by linarith) hβ
    · refine ⟨0, fun a b => ?_⟩
      have h0 : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), y = 0 := by
        intro y
        ext i
        exact absurd i.2 (by omega)
      have hab : a = b := Subtype.ext (by rw [h0 a, h0 b])
      rw [hab, edist_self]
      exact zero_le
  · intro y t hy ht
    have hd := phase_cylinder_dist z Q y t
    rw [hK _ (by linarith)]
    have hQp : Q (z + Q.symm (WithLp.toLp 2 (y, t))) = WithLp.toLp 2 (y, t - R) := by
      rw [map_add, Q.apply_symm_apply, hQz]
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · simp [v]
      · simp [v]; ring
    rw [← Q.norm_map, hQp]
    have hsq : ‖WithLp.toLp 2 (y, t - R)‖ ^ 2 = ‖y‖ ^ 2 + (t - R) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp
    have hyR : ‖y‖ < R / 2 := by linarith
    have htR := abs_lt.mp ht
    have hRt : 0 ≤ R - t := by linarith
    have hy0 := norm_nonneg y
    have hN0 := norm_nonneg (WithLp.toLp 2 (y, t - R))
    rw [section2CollarCap]
    constructor
    · intro h
      have h2 : ‖WithLp.toLp 2 (y, t - R)‖ ^ 2 < R ^ 2 := by nlinarith
      have h3 : R - t < Real.sqrt (R ^ 2 - ‖y‖ ^ 2) := by
        rw [Real.lt_sqrt hRt]
        nlinarith
      linarith
    · intro h
      have h3 : R - t < Real.sqrt (R ^ 2 - ‖y‖ ^ 2) := by linarith
      rw [Real.lt_sqrt hRt] at h3
      have h2 : ‖WithLp.toLp 2 (y, t - R)‖ ^ 2 < R ^ 2 := by nlinarith
      nlinarith

end PaperFormalization.Internal

end
