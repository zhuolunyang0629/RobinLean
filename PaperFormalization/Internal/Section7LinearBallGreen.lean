module

public import PaperFormalization.Internal.Section7LinearNodeStatements
public import PaperFormalization.Internal.Section7LinearHemisphere
public import PaperFormalization.Internal.Section7LinearBallFubini
public import PaperFormalization.Internal.Section5SphereMass
import Mathlib.Tactic.Linarith

/-! # Section 7, Lemma 7.3: Gauss–Green on a ball

`section7_linear_ball_green: section7_linear_ball_green_statement`: the sphere splits into the two open
hemispheres (graphs) and the null equator; both sides equal `∫_{|y|<r} F(c + K(y, g)) - F(c + K(y, -g)) dy`. -/

set_option autoImplicit false

public section

open MeasureTheory Set Metric

namespace PaperFormalization.Internal

/-- Spheres have finite Hausdorff measure. -/
theorem section7_linear_sphere_finite {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) (sphere c r) ≠ ⊤ := by
  have h0 := (section5_sphere_mass n (by omega) r hr).2.1
  have hmp := (IsometryEquiv.addRight (-c)).measurePreserving_euclideanHausdorffMeasure (n - 1)
  have hpre : (IsometryEquiv.addRight (-c)) ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin n)) r = sphere c r := by
    ext x
    simp only [mem_preimage, IsometryEquiv.addRight_apply, mem_sphere, dist_eq_norm,
      sub_eq_add_neg, neg_zero, add_zero]
  rw [← hpre, hmp.measure_preimage isClosed_sphere.measurableSet.nullMeasurableSet]
  exact h0.ne

/-- Gauss–Green on a ball for a constant field and the Euclidean Hausdorff measure. -/
theorem section7_linear_ball_green : section7_linear_ball_green_statement := by
  intro n hn j c r hr F hF
  obtain ⟨K, hK⟩ := section7_linear_frame hn j
  rw [section7_linear_ball_volume hK c hr hF]
  let H : Measure (EuclideanSpace ℝ (Fin n)) := Measure.euclideanHausdorffMeasure (n - 1)
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x => F x * ((x j - c j) / r)
  have hj : Continuous fun x : EuclideanSpace ℝ (Fin n) => x j := PiLp.continuous_apply 2 _ j
  have hcont : Continuous h := hF.continuous.mul ((hj.sub continuous_const).div_const r)
  let Sp : Set (EuclideanSpace ℝ (Fin n)) := sphere c r ∩ {x | 0 < (1 : ℝ) * (x j - c j)}
  let Sm : Set (EuclideanSpace ℝ (Fin n)) := sphere c r ∩ {x | 0 < (-1 : ℝ) * (x j - c j)}
  have hmeas : ∀ s : ℝ, MeasurableSet (sphere c r ∩ {x : EuclideanSpace ℝ (Fin n) | 0 < s * (x j - c j)}) :=
    fun s => isClosed_sphere.measurableSet.inter
      (isOpen_lt continuous_const (continuous_const.mul (hj.sub continuous_const))).measurableSet
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hcont.continuousOn
  have hfin := section7_linear_sphere_finite hn c hr
  have hint : ∀ s : ℝ, IntegrableOn h (sphere c r ∩ {x : EuclideanSpace ℝ (Fin n) | 0 < s * (x j - c j)}) H :=
    fun s => Measure.integrableOn_of_bounded (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
      hcont.aestronglyMeasurable
      ((ae_restrict_mem (hmeas s)).mono fun x hx => hM x hx.1)
  have hae : sphere c r =ᵐ[H] Sp ∪ Sm := by
    refine (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (fun x hx => ?_) (section7_linear_sphere_equator_null hn j c r)
      refine ⟨hx.1, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact hx.2 (Or.inr ⟨hx.1, by simp only [mem_setOf_eq]; linarith⟩)
      · exact hx.2 (Or.inl ⟨hx.1, by simp only [mem_setOf_eq]; linarith⟩)
    · rw [diff_eq_empty.2 (union_subset inter_subset_left inter_subset_left), measure_empty]
  have hdisj : Disjoint Sp Sm := by
    refine disjoint_left.2 fun x hx1 hx2 => ?_
    have a := hx1.2
    have b := hx2.2
    simp only [mem_setOf_eq] at a b
    linarith
  have hsplit : ∫ x, h x ∂H.restrict (sphere c r) = (∫ x in Sp, h x ∂H) + ∫ x in Sm, h x ∂H := by
    rw [setIntegral_congr_set hae]
    exact setIntegral_union hdisj (hmeas (-1)) (hint 1) (hint (-1))
  change ∫ x, h x ∂H.restrict (sphere c r) = _ at *
  rw [hsplit]
  rw [section7_linear_hemi_integral hK c hr (Or.inl rfl) F,
    section7_linear_hemi_integral hK c hr (Or.inr rfl) F]
  have hc1 : Continuous fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
      F (c + K (WithLp.toLp 2 (t, Real.sqrt (r ^ 2 - ‖t‖ ^ 2)))) := by
    fun_prop
  have hc2 : Continuous fun t : EuclideanSpace ℝ (Fin (n - 1)) =>
      F (c + K (WithLp.toLp 2 (t, -Real.sqrt (r ^ 2 - ‖t‖ ^ 2)))) := by
    fun_prop
  have hi1 := (hc1.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin (n - 1))) r)).mono_set ball_subset_closedBall
  have hi2 := (hc2.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin (n - 1))) r)).mono_set ball_subset_closedBall
  simp only [one_mul, neg_one_mul]
  rw [integral_sub hi1 hi2]
  ring

end PaperFormalization.Internal

end
