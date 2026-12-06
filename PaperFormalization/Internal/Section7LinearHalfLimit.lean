module

public import PaperFormalization.Internal.Section7LinearHalf

/-! # Section 7, Lemma 7.3: the cutoff limit

`∫_W 1_{x_j>0} (K + K') = 0`, where `K` and `K'` are the weak-gradient integrands of `f` against `φ` in
direction `v` and against `φ ∘ R` in direction `R v`. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

theorem section7_linear_half_limit {n : ℕ} (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (W : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfg : has_weak_gradient_on W f G) (v : EuclideanSpace ℝ (Fin n)) (φ : TestFunction W ℝ ⊤) :
    ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), {y : EuclideanSpace ℝ (Fin n) | 0 < y j}.indicator
      (fun y => (φ y * inner ℝ v (G y) + fderiv ℝ φ y v * f y) +
        (section7LinearReflTest j hWR φ y * inner ℝ (gt836ReflectionIsometry j v) (G y) +
          fderiv ℝ (section7LinearReflTest j hWR φ) y (gt836ReflectionIsometry j v) * f y)) x = 0 := by
  let R := gt836ReflectionIsometry j
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))
  let φR := section7LinearReflTest j hWR φ
  let P : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y j}
  let K := fun y => (φ y * inner ℝ v (G y) + fderiv ℝ φ y v * f y) +
    (φR y * inner ℝ (R v) (G y) + fderiv ℝ φR y (R v) * f y)
  change ∫ x, P.indicator K x ∂μ = 0
  have hφ1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff.of_le (by simp)
  obtain ⟨hKi1, -⟩ := gt836Reflection_weak_test hfg v φ
  obtain ⟨hKi2, -⟩ := gt836Reflection_weak_test hfg (R v) φR
  have hKi : Integrable K μ := hKi1.add hKi2
  obtain ⟨C, hC, hb⟩ := gt836Reflection_transition_deriv_bound
  obtain ⟨L, hL⟩ := gt836Reflection_test_lipschitz hφ1 φ.hasCompactSupport
  let M : ℝ := 4 * C * (L : ℝ) * |v j|
  have hM : 0 ≤ M := by positivity
  let Kc : Set (EuclideanSpace ℝ (Fin n)) := tsupport φ ∪ R ⁻¹' tsupport φ
  have hKc : IsCompact Kc := φ.hasCompactSupport.isCompact.union
    ((R.toHomeomorph.isCompact_preimage).2 φ.hasCompactSupport.isCompact)
  have hKcW : Kc ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) :=
    union_subset φ.tsupport_subset (fun x hx => (hWR x).1 (φ.tsupport_subset hx))
  have hfKc : Integrable (Kc.indicator f) μ :=
    ((hfg.1.integrableOn_compact_subset hKcW hKc).integrable_indicator
      hKc.isClosed.measurableSet).restrict
  let E := fun (m : ℕ) x => gt836ReflectionCutoffSlope j m x * v j * (φ x - φR x) * f x
  let H := fun (m : ℕ) x => gt836ReflectionCutoff j m x * K x + E m x
  have hzero (m : ℕ) : ∫ x, H m x ∂μ = 0 := by
    have hh := gt836Reflection_weak_test hfg v (section7LinearCutTest j m φ)
    have hhR := gt836Reflection_weak_test hfg (R v) (section7LinearCutTest j m φR)
    have hsum := congrArg₂ (· + ·) hh.2 hhR.2
    rw [← integral_add hh.1 hhR.1, add_zero] at hsum
    refine Eq.trans ?_ hsum
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hRv : R v j = -v j := by
      simp only [R, gt836ReflectionIsometry_apply, ite_true]
    simp only [H, E, K, section7_linear_cut_fderiv, hRv]
    change gt836ReflectionCutoff j m x * _ + _ =
      (gt836ReflectionCutoff j m x * φ x * _ + _) + (gt836ReflectionCutoff j m x * φR x * _ + _)
    ring
  have hHm (m : ℕ) : AEStronglyMeasurable (H m) μ := by
    have hα : Continuous (gt836ReflectionCutoffSlope j m) := by
      have hc : Continuous (deriv Real.smoothTransition) :=
        (contDiff_one_iff_deriv.mp (Real.smoothTransition.contDiff : ContDiff ℝ 1 _)).2
      exact (hc.comp (by fun_prop)).mul_const _
    exact ((gt836ReflectionCutoff_contDiff j m).continuous.aestronglyMeasurable.mul
      hKi.aestronglyMeasurable).add
        (((hα.mul_const (v j)).mul (φ.continuous.sub φR.continuous)).aestronglyMeasurable.mul
          hfg.1.aestronglyMeasurable)
  have hdom : Integrable (fun x => ‖K x‖ + M * ‖Kc.indicator f x‖) μ :=
    hKi.norm.add (hfKc.norm.const_mul M)
  have hbound (m : ℕ) : ∀ᵐ x ∂μ, ‖H m x‖ ≤ ‖K x‖ + M * ‖Kc.indicator f x‖ := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : 0 < x j
    · have hχ := gt836ReflectionCutoff_range j m x
      have hE : ‖E m x‖ ≤ M * ‖Kc.indicator f x‖ := by
        by_cases hxK : x ∈ Kc
        · rw [indicator_of_mem hxK]
          have hb' := gt836ReflectionCutoffSlope_bound j C hC hb hL m hx
          calc ‖E m x‖ = ‖gt836ReflectionCutoffSlope j m x * (φ x - φ (R x))‖ * |v j| * ‖f x‖ := by
                simp only [E, norm_mul, Real.norm_eq_abs]
                change |_| * |v j| * |φ x - φ (R x)| * |f x| = _
                ring
            _ ≤ (4 * C * (L : ℝ)) * |v j| * ‖f x‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' (abs_nonneg _))
                  (norm_nonneg _)
        · have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (Or.inl h))
          have h2 : φR x = 0 := image_eq_zero_of_notMem_tsupport (f := φ) (x := R x)
            (fun h => hxK (Or.inr h))
          simp only [E, h1, h2, sub_self, mul_zero, zero_mul, norm_zero]
          positivity
      exact (norm_add_le _ _).trans (add_le_add
        (by rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hχ.1]
            exact mul_le_of_le_one_left (norm_nonneg _) hχ.2) hE)
    · obtain ⟨h1, h2⟩ := section7_linear_cutoff_nonpos j m (le_of_not_gt hx)
      simp only [H, E, h1, h2, zero_mul, zero_add, norm_zero]
      positivity
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun m => H m x) atTop (𝓝 (P.indicator K x)) := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : 0 < x j
    · rw [indicator_of_mem (show x ∈ P from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [gt836ReflectionCutoff_eventually_one j hx] with m hm
      simp only [H, E, hm.1, hm.2, zero_mul, one_mul, add_zero]
    · rw [indicator_of_notMem (show x ∉ P from hx)]
      apply tendsto_const_nhds.congr
      intro m
      obtain ⟨h1, h2⟩ := section7_linear_cutoff_nonpos j m (le_of_not_gt hx)
      simp only [H, E, h1, h2, zero_mul, zero_add]
  have ht := tendsto_integral_of_dominated_convergence (fun x => ‖K x‖ + M * ‖Kc.indicator f x‖)
    hHm hdom hbound hlim
  exact tendsto_nhds_unique ht (by simpa only [hzero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

end PaperFormalization.Internal

end
