module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # V05b flux absorption: vertical rays, the plane isometry and the divergence datum

Helpers for `gt836_absorb_flux`: the insertion `(t, y) ↦ y + t e_j` of a vertical ray, the deletion
of the normal coordinate, the one-dimensional FTC on a ray starting on the plane, the isometric copy
of `ℝ^m` carrying `μHE[m]` on the plane, and integrability of the datum `-q(Px) ∂_jψ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- A point inserted at height `t` is the plane point plus `t e_j`. -/
theorem gt836V05b_insert_eq_add {m : ℕ} (j : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    (WithLp.toLp 2 (Fin.insertNth j t y) : EuclideanSpace ℝ (Fin (m + 1))) =
      WithLp.toLp 2 (Fin.insertNth j 0 y) + t • PiLp.single 2 j (1 : ℝ) := by
  ext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · simp
  · simp [Fin.succAbove_ne j k]

/-- Deleting the normal coordinate of an inserted point gives the plane point. -/
theorem gt836V05b_proj_insert {m : ℕ} (j : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    (WithLp.toLp 2 (fun i => if i = j then 0 else
        (WithLp.toLp 2 (Fin.insertNth j t y) : EuclideanSpace ℝ (Fin (m + 1))) i) :
        EuclideanSpace ℝ (Fin (m + 1))) = WithLp.toLp 2 (Fin.insertNth j 0 y) := by
  ext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
  · simp
  · simp [Fin.succAbove_ne j k]

/-- Deleting the normal coordinate does not increase the norm. -/
theorem gt836V05b_norm_proj_le {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 (fun i => if i = j then 0 else x i) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i = j
  · simp [h]
    positivity
  · simp [h]

/-- Deleting the normal coordinate is continuous. -/
theorem gt836V05b_continuous_proj {n : ℕ} (j : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 (fun i => if i = j then 0 else x i) : EuclideanSpace ℝ (Fin n))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : i = j
  · simp only [h, ite_true]
    exact continuous_const
  · simp only [h, ite_false]
    exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

/-- One-dimensional FTC on a vertical ray starting on the plane. -/
theorem gt836V05b_ray_ftc {m : ℕ} (j : Fin (m + 1)) {r : ℝ} (hr : 0 < r)
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψB : tsupport ψ ⊆ Metric.ball 0 r)
    (a : EuclideanSpace ℝ (Fin (m + 1))) (ha : a j = 0) :
    ∫ t in Ioi (0 : ℝ), fderiv ℝ ψ (a + t • PiLp.single 2 j (1 : ℝ)) (PiLp.single 2 j (1 : ℝ)) =
      -ψ a := by
  set e : EuclideanSpace ℝ (Fin (m + 1)) := PiLp.single 2 j (1 : ℝ) with he
  have hcoord : ∀ t : ℝ, (a + t • e) j = t := by
    intro t
    simp [e, ha]
  have hout : ∀ t : ℝ, r ≤ |t| → a + t • e ∉ tsupport ψ := by
    intro t ht hmem
    have h1 := hψB hmem
    rw [Metric.mem_ball, dist_zero_right] at h1
    have h2 := PiLp.norm_apply_le (a + t • e) j
    rw [hcoord, Real.norm_eq_abs] at h2
    linarith
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => ψ (a + t • e)) (fderiv ℝ ψ (a + t • e) e) t := by
    intro t
    have hin : HasDerivAt (fun t : ℝ => a + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add a
    exact (hψ.differentiable one_ne_zero (a + t • e)).hasFDerivAt.comp_hasDerivAt t hin
  have hcont' : Continuous (fun t : ℝ => fderiv ℝ ψ (a + t • e) e) := by
    have h := hψ.continuous_fderiv one_ne_zero
    fun_prop
  have hsupp : HasCompactSupport (fun t : ℝ => fderiv ℝ ψ (a + t • e) e) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r)) ?_
    intro t ht
    have hrt : r ≤ |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    simp [fderiv_of_notMem_tsupport ℝ (hout t hrt)]
  have hint : IntegrableOn (fun t : ℝ => fderiv ℝ ψ (a + t • e) e) (Ioi 0) :=
    (hcont'.integrable_of_hasCompactSupport hsupp).integrableOn
  have htend : Tendsto (fun t : ℝ => ψ (a + t • e)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop r] with t ht
    symm
    apply image_eq_zero_of_notMem_tsupport
    apply hout
    rw [abs_of_pos (by linarith)]
    exact ht
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv 0).continuousAt.continuousWithinAt
    (fun t _ => hderiv t) hint htend]
  simp


/-- The plane carrying `μHE[m]` is an isometric copy of `ℝ^m`. -/
theorem gt836V05b_isometry_insert {m : ℕ} (j : Fin (m + 1)) :
    Isometry (fun z : EuclideanSpace ℝ (Fin m) =>
      (WithLp.toLp 2 (Fin.insertNth j 0 (WithLp.ofLp z)) : EuclideanSpace ℝ (Fin (m + 1)))) := by
  refine Isometry.of_dist_eq fun z z' => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succAbove _ j]
  simp

/-- The divergence datum `-q(Px) ∂_jψ` is integrable on the upper half ball. -/
theorem gt836V05b_datum_integrableOn {n : ℕ} (j : Fin n) {r : ℝ}
    {q ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : ContinuousOn q (closure {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j = 0}))
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => -q (WithLp.toLp 2 (fun i => if i = j then 0 else x i)) *
          fderiv ℝ ψ x (PiLp.single 2 j (1 : ℝ)))
      (volume.restrict {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j}) := by
  have hcj : Continuous fun x : EuclideanSpace ℝ (Fin n) => x j :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  have hWm : MeasurableSet {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j} :=
    Metric.isOpen_ball.measurableSet.inter (isOpen_lt continuous_const hcj).measurableSet
  have hTc : IsCompact (closure {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j = 0}) :=
    (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => Metric.ball_subset_closedBall hx.1) Metric.isClosed_closedBall)
  obtain ⟨Cq, hCq⟩ := hTc.exists_bound_of_continuousOn hq
  have hdcont : Continuous fun x => fderiv ℝ ψ x (PiLp.single 2 j (1 : ℝ)) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨Cd, hCd⟩ :=
    (hψc.fderiv_apply (𝕜 := ℝ) (PiLp.single 2 j (1 : ℝ))).exists_bound_of_continuous hdcont
  have hPW : ∀ x ∈ {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j},
      (WithLp.toLp 2 (fun i => if i = j then 0 else x i) : EuclideanSpace ℝ (Fin n)) ∈
        {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j = 0} := by
    intro x hx
    refine ⟨?_, by simp⟩
    have h1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := hx.1
    rw [mem_ball_zero_iff] at h1 ⊢
    exact (gt836V05b_norm_proj_le j x).trans_lt h1
  have hGcont := (hq.comp (gt836V05b_continuous_proj j).continuousOn
      (fun x hx => subset_closure (hPW x hx))).neg.mul hdcont.continuousOn
  have hWfin : volume {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j} < ⊤ :=
    (measure_mono (show {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j} ⊆
      Metric.ball 0 r from fun x hx => hx.1)).trans_lt measure_ball_lt_top
  refine ⟨hGcont.aestronglyMeasurable hWm,
    HasFiniteIntegral.restrict_of_bounded (Cq * Cd) hWfin ?_⟩
  filter_upwards [ae_restrict_mem hWm] with x hx
  have h1 := hCq _ (subset_closure (hPW x hx))
  rw [norm_mul, norm_neg]
  exact mul_le_mul h1 (hCd x) (norm_nonneg _) ((norm_nonneg _).trans h1)

end PaperFormalization.Internal

end
