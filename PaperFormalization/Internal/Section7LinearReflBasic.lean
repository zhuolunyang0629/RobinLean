module

public import PaperFormalization.Internal.GT836ReflectionGeometry
public import PaperFormalization.Internal.Section2RegRigidCalculusWeakGradient
public import PaperFormalization.Internal.WeakGradientLinear
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Section 7, Lemma 7.3: reflection helpers

Invariance of axis balls and of `Ω \ closure (D 0 ∪ D 1)` under the coordinate reflection
`R = gt836ReflectionIsometry j`, measure preservation on invariant sets, and oddness of the weak gradient of
an a.e. odd function. -/

set_option autoImplicit false

public section

open MeasureTheory Filter

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- A ball centred on the `e_m` axis is invariant under the reflection in a different coordinate. -/
theorem section7_linear_refl_mem_ball_axis {n : ℕ} {j m : Fin n} (hjm : j ≠ m) (c r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gt836ReflectionIsometry j x ∈ Metric.ball (c • EuclideanSpace.single m (1 : ℝ)) r ↔
      x ∈ Metric.ball (c • EuclideanSpace.single m (1 : ℝ)) r := by
  have hfix : gt836ReflectionIsometry j (c • EuclideanSpace.single m (1 : ℝ)) =
      c • EuclideanSpace.single m (1 : ℝ) := by
    ext i
    simp only [gt836ReflectionIsometry_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp [hjm]
    · simp [hij]
  have hd := (gt836ReflectionIsometry j).dist_map x (c • EuclideanSpace.single m (1 : ℝ))
  rw [hfix] at hd
  simp only [Metric.mem_ball, hd]

/-- Reflection invariance of `Ω \ closure (D 0 ∪ D 1)` from that of `Ω` and of each `D i`. -/
theorem section7_linear_refl_mem_sdiff {n : ℕ} (j : Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : ∀ x, gt836ReflectionIsometry j x ∈ Ω ↔ x ∈ Ω)
    (hD : ∀ i x, gt836ReflectionIsometry j x ∈ D i ↔ x ∈ D i) (x : EuclideanSpace ℝ (Fin n)) :
    gt836ReflectionIsometry j x ∈ Ω \ closure (D 0 ∪ D 1) ↔ x ∈ Ω \ closure (D 0 ∪ D 1) := by
  have hpre : (gt836ReflectionIsometry j) ⁻¹' (D 0 ∪ D 1) = D 0 ∪ D 1 := by
    ext y
    simp only [Set.mem_preimage, Set.mem_union, hD]
  have h : (gt836ReflectionIsometry j) ⁻¹' closure (D 0 ∪ D 1) =
      closure ((gt836ReflectionIsometry j) ⁻¹' (D 0 ∪ D 1)) :=
    (gt836ReflectionIsometry j).toHomeomorph.preimage_closure _
  rw [hpre] at h
  have hx : gt836ReflectionIsometry j x ∈ closure (D 0 ∪ D 1) ↔ x ∈ closure (D 0 ∪ D 1) := by
    rw [← Set.mem_preimage, h]
  simp only [Set.mem_sdiff, hΩ, hx]

/-- The reflection preserves Lebesgue measure restricted to an invariant measurable set. -/
theorem section7_linear_refl_measurePreserving {n : ℕ} (j : Fin n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hR : ∀ x, gt836ReflectionIsometry j x ∈ S ↔ x ∈ S) :
    MeasurePreserving (gt836ReflectionIsometry j) (volume.restrict S) (volume.restrict S) := by
  have hpre : (gt836ReflectionIsometry j) ⁻¹' S = S := by
    ext y
    simp only [Set.mem_preimage, hR]
  have h := (gt836ReflectionIsometry_measurePreserving j).restrict_preimage hS
  rwa [hpre] at h

/-- Frontiers of invariant sets are invariant. -/
theorem section7_linear_refl_mem_frontier {n : ℕ} (j : Fin n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ x, gt836ReflectionIsometry j x ∈ S ↔ x ∈ S) (x : EuclideanSpace ℝ (Fin n)) :
    gt836ReflectionIsometry j x ∈ frontier S ↔ x ∈ frontier S := by
  have hpre : (gt836ReflectionIsometry j) ⁻¹' S = S := by
    ext y
    exact hS y
  have h : (gt836ReflectionIsometry j) ⁻¹' frontier S =
      frontier ((gt836ReflectionIsometry j) ⁻¹' S) :=
    (gt836ReflectionIsometry j).toHomeomorph.preimage_frontier _
  rw [hpre] at h
  rw [← Set.mem_preimage, h]

/-- `R` preserves the Hausdorff measure restricted to the frontier of an invariant set. -/
theorem section7_linear_refl_hausdorff_mp {n : ℕ} (j : Fin n) (m : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : ∀ x, gt836ReflectionIsometry j x ∈ S ↔ x ∈ S) :
    MeasurePreserving (gt836ReflectionIsometry j)
      ((Measure.euclideanHausdorffMeasure m : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier S))
      ((Measure.euclideanHausdorffMeasure m : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier S)) := by
  have hpre : (gt836ReflectionIsometry j) ⁻¹' frontier S = frontier S := by
    ext y
    exact section7_linear_refl_mem_frontier j hS y
  have hH := (gt836ReflectionIsometry j).toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure m
  have hpre' : ((gt836ReflectionIsometry j).toIsometryEquiv) ⁻¹' frontier S = frontier S := hpre
  have h := hH.restrict_preimage (isClosed_frontier (s := S)).measurableSet
  rw [hpre'] at h
  exact h

/-- An invariant set is its own image under `x ↦ R x + 0` (the form used by the rigid-motion lemmas). -/
theorem section7_linear_refl_image {n : ℕ} (j : Fin n) {W : Set (EuclideanSpace ℝ (Fin n))}
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ W ↔ x ∈ W) :
    W = (fun x => gt836ReflectionIsometry j x + 0) '' W := by
  ext y
  constructor
  · intro hy
    refine ⟨gt836ReflectionIsometry j y, (hWR y).2 hy, ?_⟩
    simp only [add_zero, gt836ReflectionIsometry_involution]
  · rintro ⟨x, hx, rfl⟩
    simpa only [add_zero] using (hWR x).2 hx

/-- The weak gradient of an a.e. odd function on an invariant open set is a.e. odd-covariant. -/
theorem section7_linear_odd_gradient {n : ℕ} (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (W : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfg : has_weak_gradient_on W f G)
    (hodd : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      f (gt836ReflectionIsometry j x) = -f x) :
    ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      G (gt836ReflectionIsometry j x) = -gt836ReflectionIsometry j (G x) := by
  set R := gt836ReflectionIsometry j with hRdef
  have hW' := section7_linear_refl_image j hWR
  have h1 := (section2_rigid_weak_gradient n R 0 W W hW' f G).mp hfg
  simp only [add_zero] at h1
  have h2 : has_weak_gradient_on W (fun x => -1 * f x) (fun x => R.symm (G (R x))) :=
    (has_weak_gradient_on_congr_ae (hodd.mono fun x hx => hx.trans (neg_one_mul _).symm)
      (ae_eq_refl _)).mp h1
  have h3 := has_weak_gradient_on_smul (-1) hfg
  have h4 := ae_eq_of_has_weak_gradient_on h2 h3
  filter_upwards [h4] with x hx
  have e : G (R x) = R (R.symm (G (R x))) := (R.apply_symm_apply _).symm
  rw [e, hx, neg_one_smul, map_neg]

end PaperFormalization.Internal

end
