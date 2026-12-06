module

public import PaperFormalization.Internal.H1SmoothDensity
public import PaperFormalization.Internal.Section2AdequacyHelpers
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperFormalization.Internal.CompactSmoothCutoff
import Mathlib.Tactic.FinCases

/-! # Section 7, Lemma 7.3 (generic part): smooth functions as `H¹` elements

A smooth compactly supported ambient function `F` defines an element of `H¹(W)` whose value, weak gradient and
boundary trace are `F`, `∇F` and `F` (a.e.). Used for the comparison function `v₊ = x₁`, `v₋ = x₁/(1+kᵢγ)`. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- A smooth compactly supported function as an `H¹(W)` element with its trace. -/
theorem section7_linear_h1_of_smooth {n : ℕ} (hn : 2 ≤ n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    ∃ v : ↥(h1_subspace W),
      (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] F ∧
      (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
        (W : Set (EuclideanSpace ℝ (Fin n)))] gradient F ∧
      (Section2.boundary_trace n hn W hb hl v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (W : Set (EuclideanSpace ℝ (Fin n))))] F := by
  obtain ⟨e, he, -, -⟩ := exists_denseRange_linearMap_testFunction_h1_subspace hb hl
  let φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ :=
    ⟨F, hF, hFc, fun _ _ => trivial⟩
  exact ⟨e φ, (he φ).1, (he φ).2,
    Section2Adequacy.boundary_trace_has_characterization n hn W hb hl F hF hFc (e φ) (he φ).1⟩

/-- A linear function `a x_j` as an `H¹(W)` element: value `a x_j`, gradient `a e_j`, trace `a x_j`. -/
theorem section7_linear_h1_linear {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (a : ℝ) :
    ∃ v : ↥(h1_subspace W),
      (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (fun x => a * x j) ∧
      (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        (fun _ => a • EuclideanSpace.single j (1 : ℝ)) ∧
      (Section2.boundary_trace n hn W hb hl v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (W : Set (EuclideanSpace ℝ (Fin n))))] (fun x => a * x j) := by
  obtain ⟨θ, hθ, hθc, -, hθ1, -, -⟩ := exists_contDiff_compact_cutoff_of_isCompact
    (U := (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))) hb.isCompact_closure (subset_univ _)
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x => a * x j * θ x
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff : ContDiff ℝ ∞ _)).mul hθ
  have hFc : HasCompactSupport F := hθc.mul_left
  obtain ⟨v, h1, h2, h3⟩ := section7_linear_h1_of_smooth hn hb hl hF hFc
  have hloc : ∀ x ∈ closure (W : Set (EuclideanSpace ℝ (Fin n))), F =ᶠ[𝓝 x] (fun y => a * y j) := fun x hx =>
    (hθ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by
      simp only [F]
      rw [hy, mul_one]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n), HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) => a * y j)
      (a • EuclideanSpace.single j (1 : ℝ)) x := fun x => by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => a * y j) (a • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul a
    convert hlin using 1
    ext y
    simp [InnerProductSpace.toDual_apply_apply, inner_smul_left, EuclideanSpace.inner_single_left]
  have hWm : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))), x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) :=
    ae_restrict_mem W.isOpen.measurableSet
  have hfr : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n)))), x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  refine ⟨v, ?_, ?_, ?_⟩
  · filter_upwards [h1, hWm] with x hx hxW
    rw [hx]
    exact (hloc x (subset_closure hxW)).self_of_nhds
  · filter_upwards [h2, hWm] with x hx hxW
    rw [hx]
    exact ((hgrad x).congr_of_eventuallyEq (hloc x (subset_closure hxW))).gradient
  · filter_upwards [h3, hfr] with x hx hxF
    rw [hx]
    exact (hloc x (frontier_subset_closure hxF)).self_of_nhds

/-- Gradient of a linear coordinate function. -/
theorem section7_linear_hasGradientAt_coord {n : ℕ} (j : Fin n) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) => a * y j) (a • EuclideanSpace.single j (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => a * y j) (a • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul a
  convert hlin using 1
  ext y
  simp [InnerProductSpace.toDual_apply_apply, inner_smul_left, EuclideanSpace.inner_single_left]

/-- Two cutoffs with disjoint supports: the combination is locally linear near each piece. -/
theorem section7_linear_two_cutoff_local {n : ℕ} (j : Fin n) (K : Fin 2 → Set (EuclideanSpace ℝ (Fin n)))
    (θ₀ θ₁ : EuclideanSpace ℝ (Fin n) → ℝ) (hθ₀1 : θ₀ =ᶠ[𝓝ˢ (K 0)] (fun _ => (1 : ℝ)))
    (hθ₁1 : θ₁ =ᶠ[𝓝ˢ (K 1)] (fun _ => (1 : ℝ)))
    (hθ₀s : ∀ x ∈ K 1, x ∉ tsupport θ₀) (hθ₁s : ∀ x ∈ K 0, x ∉ tsupport θ₁) (a : Fin 2 → ℝ) :
    ∀ (i : Fin 2), ∀ x ∈ K i, (fun y : EuclideanSpace ℝ (Fin n) => a 0 * y j * θ₀ y + a 1 * y j * θ₁ y) =ᶠ[𝓝 x]
      (fun y => a i * y j) := by
  intro i
  fin_cases i
  · intro x hx
    filter_upwards [hθ₀1.filter_mono (nhds_le_nhdsSet hx),
      notMem_tsupport_iff_eventuallyEq.1 (hθ₁s x hx)] with y e1 e2
    simp only [e1, e2, Pi.zero_apply, mul_one, mul_zero, add_zero]
    rfl
  · intro x hx
    filter_upwards [hθ₁1.filter_mono (nhds_le_nhdsSet hx),
      notMem_tsupport_iff_eventuallyEq.1 (hθ₀s x hx)] with y e1 e2
    simp only [e1, e2, Pi.zero_apply, mul_one, mul_zero, zero_add]
    rfl

/-- Transfer of local linearity to the `H¹` element of a smooth function. -/
theorem section7_linear_local_linear_ae {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) {F : EuclideanSpace ℝ (Fin n) → ℝ} (S : Set (EuclideanSpace ℝ (Fin n))) (a : ℝ)
    (hloc : ∀ x ∈ S, F =ᶠ[𝓝 x] (fun y => a * y j)) (v : ↥(h1_subspace W))
    (h1 : (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] F)
    (h2 : (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] gradient F)
    (h3 : (Section2.boundary_trace n hn W hb hl v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))] F) :
    (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))), x ∈ S → v.val.fst x = a * x j) ∧
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))), x ∈ S →
        v.val.snd x = a • EuclideanSpace.single j (1 : ℝ)) ∧
      (∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))), x ∈ S →
        (Section2.boundary_trace n hn W hb hl v : EuclideanSpace ℝ (Fin n) → ℝ) x = a * x j) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with x hx hxS
    rw [hx]
    exact (hloc x hxS).self_of_nhds
  · filter_upwards [h2] with x hx hxS
    rw [hx]
    exact ((section7_linear_hasGradientAt_coord j a x).congr_of_eventuallyEq (hloc x hxS)).gradient
  · filter_upwards [h3] with x hx hxS
    rw [hx]
    exact (hloc x hxS).self_of_nhds

end PaperFormalization.Internal

end
