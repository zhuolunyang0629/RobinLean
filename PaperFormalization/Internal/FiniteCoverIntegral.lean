module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Integral bounds from finite covers

A nonnegative integrable function on each patch of a finite cover has its
integral over the covered set bounded by the sum of the patch integrals.
The patches may overlap. Local bounds with a common factor therefore combine
by summing their coefficients.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped BigOperators

namespace PaperFormalization.Internal

/-- Local integral bounds on a finite, possibly overlapping cover give a bound
on the integral over the covered set with the sum of the local coefficients. -/
theorem setIntegral_le_sum_mul_of_subset_biUnion
    {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (I : Finset ι) (P : ι → Set α)
    {A : Set α} {f : α → ℝ} {C : ι → ℝ} {B : ℝ}
    (hcover : A ⊆ ⋃ i ∈ I, P i)
    (hint : ∀ i ∈ I, IntegrableOn f (P i) μ)
    (hnonneg : ∀ i ∈ I, 0 ≤ᵐ[μ.restrict (P i)] f)
    (hlocal : ∀ i ∈ I, (∫ z in P i, f z ∂μ) ≤ C i * B) :
    (∫ z in A, f z ∂μ) ≤ (∑ i ∈ I, C i) * B := by
  classical
  have hmeasure : μ.restrict A ≤ ∑ i ∈ I, μ.restrict (P i) := by
    refine (Measure.restrict_mono_set μ hcover).trans ?_
    exact (Measure.restrict_biUnion_le (μ := μ) (s := P) I.countable_toSet).trans_eq
      (Measure.sum_coe_finset I (fun i ↦ μ.restrict (P i)))
  have hint_sum : Integrable f (∑ i ∈ I, μ.restrict (P i)) :=
    integrable_finsetSum_measure.mpr hint
  have hnonneg_sum : 0 ≤ᵐ[∑ i ∈ I, μ.restrict (P i)] f :=
    ae_finsetSum_measure_iff.mpr hnonneg
  calc
    (∫ z in A, f z ∂μ) ≤ ∫ z, f z ∂(∑ i ∈ I, μ.restrict (P i)) :=
      integral_mono_measure hmeasure hnonneg_sum hint_sum
    _ = ∑ i ∈ I, ∫ z in P i, f z ∂μ := integral_finsetSum_measure hint
    _ ≤ ∑ i ∈ I, C i * B := Finset.sum_le_sum hlocal
    _ = (∑ i ∈ I, C i) * B := (Finset.sum_mul I C B).symm

end PaperFormalization.Internal

end
