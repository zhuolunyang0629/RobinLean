module

public import PaperFormalization.Internal.Section7LinearGreenDensity
public import PaperFormalization.Internal.Section7LinearGreenSmooth
public import PaperFormalization.Internal.LipschitzBoundaryMeasure
import Mathlib.Tactic.Linarith

/-! # Section 7, Lemma 7.3 (generic `H¹` part): Green identities on a unit ball phase

For a bounded Lipschitz domain `W` containing `B_1(c)` with `∂B_1(c) ⊆ ∂W` and `c_j = 0`:
`∫_{B_1(c)} ∂_j f = ∫_{∂B_1(c)} Tr f · x_j dH^{n-1}` for every `f ∈ H¹(W)` (density from the smooth identity). -/

set_option autoImplicit false

public section

open MeasureTheory Set Metric
open scoped ContDiff

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- Indicator weights against a restricted measure. -/
theorem section7_linear_indicator_restrict {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T F : Set X} (hT : MeasurableSet T) (hTF : T ⊆ F) (m ψ : X → ℝ) :
    ∫ x, T.indicator m x * ψ x ∂μ.restrict F = ∫ x, m x * ψ x ∂μ.restrict T := by
  have e : (fun x => T.indicator m x * ψ x) = T.indicator (fun x => m x * ψ x) := by
    funext x
    by_cases hx : x ∈ T
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, zero_mul]
  rw [e, integral_indicator hT, Measure.restrict_restrict hT, inter_eq_left.2 hTF]

/-- The coordinate weight on a unit sphere centred on `{x_j = 0}` is bounded by `1`. -/
theorem section7_linear_sphere_coord_bound {n : ℕ} (j : Fin n) {c : EuclideanSpace ℝ (Fin n)}
    (hc : c j = 0) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(sphere c 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x‖ ≤ 1 := by
  by_cases hx : x ∈ sphere c 1
  · rw [indicator_of_mem hx]
    have h1 := PiLp.norm_apply_le (x - c) j
    rw [mem_sphere, dist_eq_norm] at hx
    rw [hx, PiLp.sub_apply, hc, sub_zero] at h1
    exact h1
  · rw [indicator_of_notMem hx, norm_zero]
    exact zero_le_one

/-- **Green identity (ball phase).** Green identity in `H¹` on a unit ball inside a phase. -/
theorem section7_linear_green_ball_h1 {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) {c : EuclideanSpace ℝ (Fin n)} (hc : c j = 0)
    (hBW : ball c 1 ⊆ (W : Set (EuclideanSpace ℝ (Fin n))))
    (hSW : sphere c 1 ⊆ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) (f : ↥(h1_subspace W)) :
    ∫ x in ball c 1, (f.val.snd x) j =
      ∫ x, (Section2.boundary_trace n hn W hb hl f : EuclideanSpace ℝ (Fin n) → ℝ) x * x j
        ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere c 1) := by
  haveI : IsFiniteMeasure ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) :=
    isFiniteMeasure_restrict.mpr
      (euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hb hl).ne
  have hj : Continuous fun x : EuclideanSpace ℝ (Fin n) => x j := PiLp.continuous_apply 2 _ j
  have hg : MemLp ((sphere c 1).indicator fun y : EuclideanSpace ℝ (Fin n) => y j) 2
      ((Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) :=
    MemLp.of_bound (hj.aestronglyMeasurable.indicator isClosed_sphere.measurableSet) 1
      (Filter.Eventually.of_forall (section7_linear_sphere_coord_bound j hc))
  have hmain := section7_linear_green_density hn hb hl (EuclideanSpace.single j (1 : ℝ))
    measurableSet_ball hBW hg (fun φ hφ _ => by
      rw [section7_linear_green_smooth_ball hn j hc (hφ.of_le (by simp)),
        section7_linear_indicator_restrict isClosed_sphere.measurableSet hSW]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [mul_comm]) f
  rw [section7_linear_indicator_restrict isClosed_sphere.measurableSet hSW] at hmain
  have e1 : ∫ x in ball c 1, (f.val.snd x) j = ∫ x in ball c 1,
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) (f.val.snd x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [e1, hmain]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [mul_comm]

/-- The outer coordinate weight `x_j / 5` on `∂B_5(0)` is bounded by `1`. -/
theorem section7_linear_sphere5_coord_bound {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(sphere (0 : EuclideanSpace ℝ (Fin n)) 5).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j / 5) x‖ ≤ 1 := by
  by_cases hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 5
  · rw [indicator_of_mem hx]
    have h1 := PiLp.norm_apply_le x j
    rw [mem_sphere_zero_iff_norm] at hx
    rw [hx] at h1
    rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
    rw [div_le_one (by norm_num)]
    exact h1
  · rw [indicator_of_notMem hx, norm_zero]
    exact zero_le_one

/-- The matrix boundary weight is in `L²(σ_W)`. -/
theorem section7_linear_matrix_weight_memLp {n : ℕ} (j : Fin n) {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))) (hl : Geometry.has_lipschitz_boundary W)
    (c : Fin 2 → EuclideanSpace ℝ (Fin n)) (hc : ∀ i, c i j = 0) :
    MemLp (fun x => (sphere (0 : EuclideanSpace ℝ (Fin n)) 5).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j / 5) x -
      ((sphere (c 0) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x +
        (sphere (c 1) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x)) 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := by
  haveI : IsFiniteMeasure ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := isFiniteMeasure_restrict.mpr
      (euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hb hl).ne
  have hj : Continuous fun x : EuclideanSpace ℝ (Fin n) => x j := PiLp.continuous_apply 2 _ j
  have hA : MemLp ((sphere (0 : EuclideanSpace ℝ (Fin n)) 5).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j / 5)) 2
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := MemLp.of_bound
    ((hj.div_const 5).aestronglyMeasurable.indicator isClosed_sphere.measurableSet) 1
    (Filter.Eventually.of_forall (section7_linear_sphere5_coord_bound j))
  have hB : ∀ i, MemLp ((sphere (c i) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j)) 2
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := fun i => MemLp.of_bound
    (hj.aestronglyMeasurable.indicator isClosed_sphere.measurableSet) 1
    (Filter.Eventually.of_forall (section7_linear_sphere_coord_bound j (hc i)))
  exact hA.sub ((hB 0).add (hB 1))

/-- Splitting the matrix boundary weight into the three spheres. -/
theorem section7_linear_matrix_split {n : ℕ} (j : Fin n) {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))) (hl : Geometry.has_lipschitz_boundary W)
    (c : Fin 2 → EuclideanSpace ℝ (Fin n)) (hc : ∀ i, c i j = 0)
    (hS0 : sphere (0 : EuclideanSpace ℝ (Fin n)) 5 ⊆ frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    (hS : ∀ i, sphere (c i) 1 ⊆ frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : MemLp ψ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))))) :
    ∫ x, (fun x => (sphere (0 : EuclideanSpace ℝ (Fin n)) 5).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j / 5) x -
      ((sphere (c 0) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x +
        (sphere (c 1) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x)) x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) =
      (∫ x, ψ x * (x j / 5) ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere 0 5)) -
        ∑ i : Fin 2, ∫ x, ψ x * x j ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere (c i) 1) := by
  haveI : IsFiniteMeasure ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := isFiniteMeasure_restrict.mpr
      (euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hb hl).ne
  have hj : Continuous fun x : EuclideanSpace ℝ (Fin n) => x j := PiLp.continuous_apply 2 _ j
  have hA : MemLp ((sphere (0 : EuclideanSpace ℝ (Fin n)) 5).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j / 5)) 2
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := MemLp.of_bound
    ((hj.div_const 5).aestronglyMeasurable.indicator isClosed_sphere.measurableSet) 1
    (Filter.Eventually.of_forall (section7_linear_sphere5_coord_bound j))
  have hB : ∀ i, MemLp ((sphere (c i) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j)) 2
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := fun i => MemLp.of_bound
    (hj.aestronglyMeasurable.indicator isClosed_sphere.measurableSet) 1
    (Filter.Eventually.of_forall (section7_linear_sphere_coord_bound j (hc i)))
  have iA : Integrable (fun x => (sphere (0 : EuclideanSpace ℝ (Fin n)) 5).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j / 5) x * ψ x)
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := hA.integrable_mul hψ
  have iB : ∀ i, Integrable (fun x => (sphere (c i) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x * ψ x)
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := fun i => (hB i).integrable_mul hψ
  have iB01 : Integrable (fun x => (sphere (c 0) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x * ψ x +
      (sphere (c 1) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x * ψ x)
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := (iB 0).add (iB 1)
  have hfun : ∀ x, (fun x => (sphere (0 : EuclideanSpace ℝ (Fin n)) 5).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j / 5) x -
      ((sphere (c 0) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x +
        (sphere (c 1) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x)) x * ψ x =
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 5).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j / 5) x * ψ x -
        ((sphere (c 0) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x * ψ x +
          (sphere (c 1) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x * ψ x) := fun x => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hfun), integral_sub iA iB01,
    integral_add (iB 0) (iB 1),
    section7_linear_indicator_restrict isClosed_sphere.measurableSet hS0,
    section7_linear_indicator_restrict isClosed_sphere.measurableSet (hS 0),
    section7_linear_indicator_restrict isClosed_sphere.measurableSet (hS 1)]
  simp only [Fin.sum_univ_two, mul_comm]

/-- The smooth matrix identity against the matrix boundary weight. -/
theorem section7_linear_matrix_smooth {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))) (hl : Geometry.has_lipschitz_boundary W)
    (c : Fin 2 → EuclideanSpace ℝ (Fin n)) (hc : ∀ i, c i j = 0)
    (hsub : ∀ i, closedBall (c i) 1 ⊆ ball 0 5)
    (hdisj : Disjoint (closedBall (c 0) 1) (closedBall (c 1) 1))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = ball 0 5 \ closure (ball (c 0) 1 ∪ ball (c 1) 1))
    (hS0 : sphere (0 : EuclideanSpace ℝ (Fin n)) 5 ⊆ frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    (hS : ∀ i, sphere (c i) 1 ⊆ frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) =
      ∫ x, (fun x => (sphere (0 : EuclideanSpace ℝ (Fin n)) 5).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j / 5) x -
      ((sphere (c 0) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x +
        (sphere (c 1) 1).indicator (fun y : EuclideanSpace ℝ (Fin n) => y j) x)) x * φ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) := by
  haveI : IsFiniteMeasure ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := isFiniteMeasure_restrict.mpr
      (euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hb hl).ne
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hGi : IntegrableOn (fun x => fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) (ball 0 5) :=
    (((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 5)).mono_set ball_subset_closedBall
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφL : MemLp φ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) :=
    MemLp.of_bound hφ.continuous.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  rw [section7_linear_matrix_split j hb hl c hc hS0 hS φ hφL, hW,
    section7_linear_matrix_integral hn measurableSet_ball c hsub hdisj hGi,
    section7_linear_ball_green n hn j 0 5 (by norm_num) φ hφ1]
  simp only [Fin.sum_univ_two]
  rw [section7_linear_green_smooth_ball hn j (hc 0) hφ1,
    section7_linear_green_smooth_ball hn j (hc 1) hφ1]
  simp only [WithLp.ofLp_zero, Pi.zero_apply, PiLp.zero_apply, sub_zero]

/-- **Green identity (exterior phase).** Green identity in `H¹` on `B_5(0) \ closure (B_1(c 0) ∪ B_1(c 1))`. -/
theorem section7_linear_green_matrix_h1 {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (c : Fin 2 → EuclideanSpace ℝ (Fin n)) (hc : ∀ i, c i j = 0)
    (hsub : ∀ i, closedBall (c i) 1 ⊆ ball 0 5)
    (hdisj : Disjoint (closedBall (c 0) 1) (closedBall (c 1) 1))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = ball 0 5 \ closure (ball (c 0) 1 ∪ ball (c 1) 1))
    (hS0 : sphere (0 : EuclideanSpace ℝ (Fin n)) 5 ⊆ frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    (hS : ∀ i, sphere (c i) 1 ⊆ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) (f : ↥(h1_subspace W)) :
    ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), (f.val.snd x) j =
      (∫ x, (Section2.boundary_trace n hn W hb hl f : EuclideanSpace ℝ (Fin n) → ℝ) x * (x j / 5)
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere 0 5)) -
      ∑ i : Fin 2, ∫ x, (Section2.boundary_trace n hn W hb hl f : EuclideanSpace ℝ (Fin n) → ℝ) x * x j
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere (c i) 1) := by
  have hmain := section7_linear_green_density hn hb hl (EuclideanSpace.single j (1 : ℝ))
    W.isOpen.measurableSet subset_rfl (section7_linear_matrix_weight_memLp j hb hl c hc)
    (section7_linear_matrix_smooth hn j hb hl c hc hsub hdisj hW hS0 hS) f
  rw [section7_linear_matrix_split j hb hl c hc hS0 hS _ (Lp.memLp _)] at hmain
  have e1 : ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), (f.val.snd x) j = ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))),
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) (f.val.snd x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  exact e1.trans hmain

end PaperFormalization.Internal

end
