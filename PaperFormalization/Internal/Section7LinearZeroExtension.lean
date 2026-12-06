module

public import PaperFormalization.Internal.Section7LinearHalfLimit

/-! # Section 7, Lemma 7.3: zero extension across `{x_j = 0}`

`section7_linear_zero_extension: section7_linear_zero_extension_statement`. The reflected half of the
cutoff limit is the negative of the lower-half integral (change of variables and oddness of `f` and of its
weak gradient), the plane `{x_j = 0}` is null, and the full weak-gradient identity closes the argument. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- The half-space identity `∫_W 1_{x_j>0} (φ ⟪v, G⟫ + ∂_v φ f) = 0` for odd `f`. -/
theorem section7_linear_half_identity {n : ℕ} (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (W : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfg : has_weak_gradient_on W f G)
    (hodd : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      f (gt836ReflectionIsometry j x) = -f x)
    (hGodd : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      G (gt836ReflectionIsometry j x) = -gt836ReflectionIsometry j (G x))
    (v : EuclideanSpace ℝ (Fin n)) (φ : TestFunction W ℝ ⊤) :
    ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), {y : EuclideanSpace ℝ (Fin n) | 0 < y j}.indicator
      (fun y => φ y * inner ℝ v (G y) + fderiv ℝ φ y v * f y) x = 0 := by
  let R := gt836ReflectionIsometry j
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))
  let φR := section7LinearReflTest j hWR φ
  let P : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y j}
  let Q : Set (EuclideanSpace ℝ (Fin n)) := {y | y j < 0}
  have hPm : MeasurableSet P := measurableSet_lt measurable_const (by fun_prop)
  have hQm : MeasurableSet Q := measurableSet_lt (by fun_prop) measurable_const
  let K := fun y => φ y * inner ℝ v (G y) + fderiv ℝ φ y v * f y
  let K' := fun y => φR y * inner ℝ (R v) (G y) + fderiv ℝ φR y (R v) * f y
  change ∫ x, P.indicator K x ∂μ = 0
  have hφ1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff.of_le (by simp)
  obtain ⟨hKi, hK0⟩ := gt836Reflection_weak_test hfg v φ
  obtain ⟨hK'i, -⟩ := gt836Reflection_weak_test hfg (R v) φR
  change Integrable K μ at hKi
  change Integrable K' μ at hK'i
  change ∫ x, K x ∂μ = 0 at hK0
  have hA := section7_linear_half_limit j hWR hfg v φ
  change ∫ x, P.indicator (fun y => K y + K' y) x ∂μ = 0 at hA
  rw [indicator_add P K K', integral_add (hKi.indicator hPm) (hK'i.indicator hPm)] at hA
  have hmp := section7_linear_refl_measurePreserving j W.isOpen.measurableSet hWR
  have hcv : ∫ x, P.indicator K' (R x) ∂μ = ∫ x, P.indicator K' x ∂μ :=
    hmp.integral_comp R.toHomeomorph.measurableEmbedding _
  have hpt : ∀ᵐ x ∂μ, P.indicator K' (R x) = -(Q.indicator K x) := by
    filter_upwards [hodd, hGodd] with x hf hG
    change f (R x) = -f x at hf
    change G (R x) = -R (G x) at hG
    have hPQ : R x ∈ P ↔ x ∈ Q := by
      simp only [P, Q, R, mem_setOf_eq, gt836ReflectionIsometry_apply, ite_true, neg_pos]
    by_cases hxQ : x ∈ Q
    · rw [indicator_of_mem (hPQ.2 hxQ), indicator_of_mem hxQ]
      have hd : fderiv ℝ φR (R x) (R v) = fderiv ℝ φ x v := by
        have h := gt836Reflection_fderiv_comp_direction j hφ1 (R x) (R v)
        simp only [R, gt836ReflectionIsometry_involution] at h
        exact h
      have hv : φR (R x) = φ x := by
        change φ (R (R x)) = φ x
        simp only [R, gt836ReflectionIsometry_involution]
      simp only [K, K', hd, hv, hf, hG, inner_neg_right, LinearIsometryEquiv.inner_map_map]
      ring
    · rw [indicator_of_notMem (fun h => hxQ (hPQ.1 h)), indicator_of_notMem hxQ, neg_zero]
  have hB : ∫ x, P.indicator K' x ∂μ = -∫ x, Q.indicator K x ∂μ := by
    rw [← hcv, integral_congr_ae hpt, integral_neg]
  have hnull : ∀ᵐ x ∂μ, x j ≠ 0 := by
    have h0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        x ∉ {x : EuclideanSpace ℝ (Fin n) | x j = 0} :=
      measure_eq_zero_iff_ae_notMem.1 (gt836Reflection_plane_null j)
    exact ae_restrict_of_ae (h0.mono fun x hx => hx)
  have hsplit : ∀ᵐ x ∂μ, K x = P.indicator K x + Q.indicator K x := by
    filter_upwards [hnull] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [indicator_of_notMem (show x ∉ P from not_lt.2 h.le),
        indicator_of_mem (show x ∈ Q from h), zero_add]
    · rw [indicator_of_mem (show x ∈ P from h),
        indicator_of_notMem (show x ∉ Q from not_lt.2 h.le), add_zero]
  have hC : ∫ x, K x ∂μ = ∫ x, P.indicator K x ∂μ + ∫ x, Q.indicator K x ∂μ := by
    rw [integral_congr_ae hsplit, integral_add (hKi.indicator hPm) (hKi.indicator hQm)]
  linarith

/-- Zero extension across `{x_j = 0}` of an a.e. odd function. -/
theorem section7_linear_zero_extension : section7_linear_zero_extension_statement := by
  intro n j W hWR f G hfg hodd
  have hGodd := section7_linear_odd_gradient j hWR hfg hodd
  let P : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x j}
  have hPm : MeasurableSet P := measurableSet_lt measurable_const (by fun_prop)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun v φ => ?_⟩
  · obtain ⟨t, ht, hi⟩ := hfg.1 x hx
    exact ⟨t, ht, hi.indicator hPm⟩
  · obtain ⟨t, ht, hi⟩ := hfg.2.1 x hx
    exact ⟨t, ht, hi.indicator hPm⟩
  · have hid := section7_linear_half_identity j hWR hfg hodd hGodd v φ
    let Dφ : TestFunction W ℝ ⊤ := TestFunction.lineDerivCLM ℝ v φ
    have hDφ (x : EuclideanSpace ℝ (Fin n)) : Dφ x = fderiv ℝ φ x v := by
      rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le φ le_top]
    obtain ⟨hl, hr⟩ := integrable_test_products_of_has_weak_gradient_on hfg v φ
    change Integrable (fun x => Dφ x * f x) volume at hr
    have hzero : ∀ x ∉ (W : Set (EuclideanSpace ℝ (Fin n))),
        P.indicator (fun y => φ y * inner ℝ v (G y) + fderiv ℝ φ y v * f y) x = 0 := by
      intro x hx
      have h1 : φ x = 0 := φ.zero_on_compl hx
      have h2 : fderiv ℝ φ x v = 0 := by rw [← hDφ]; exact Dφ.zero_on_compl hx
      exact indicator_apply_eq_zero.2 fun _ => by simp only [h1, h2, zero_mul, add_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at hid
    have e : P.indicator (fun y => φ y * inner ℝ v (G y) + fderiv ℝ φ y v * f y) =
        fun x => P.indicator (fun y => φ y * inner ℝ v (G y)) x +
          P.indicator (fun y => Dφ y * f y) x := by
      simp only [hDφ]
      exact indicator_add P _ _
    rw [e, integral_add (hl.indicator hPm) (hr.indicator hPm)] at hid
    have e1 : (fun x => φ x * inner ℝ v (P.indicator G x)) =
        P.indicator (fun y => φ y * inner ℝ v (G y)) := by
      funext x
      by_cases hx : x ∈ P
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx, inner_zero_right, mul_zero]
    have e2 : (fun x => Dφ x * P.indicator f x) = P.indicator (fun y => Dφ y * f y) := by
      funext x
      by_cases hx : x ∈ P
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx, mul_zero]
    change ∫ x, φ x * inner ℝ v (P.indicator G x) = -∫ x, Dφ x * P.indicator f x
    rw [e1, e2]
    linarith

end PaperFormalization.Internal

end
