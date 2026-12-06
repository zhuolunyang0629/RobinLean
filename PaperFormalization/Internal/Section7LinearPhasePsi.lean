module

public import PaperFormalization.Internal.Section7LinearPosAux
public import PaperFormalization.Internal.Section7LinearHalfTrace
public import PaperFormalization.Internal.ShiftedPositivePart

/-! # Section 7, Lemma 7.3: the test function of one phase

For an odd `w ∈ H¹(W)` on a reflection-invariant bounded Lipschitz `W` whose frontier meets `{x_j = 0}` in an
`H^{n-1}`-null set, `ψ = (1_{x_j > 0} w)⁺ ∈ H¹(W)`, with
`⟪∇w, ∇ψ⟫ = |∇ψ|²` a.e. and `Tr ψ = (1_{x_j > 0} Tr w)⁺`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- The test function `ψ = (1_{x_j > 0} w)⁺` of one phase. -/
theorem section7_linear_phase_psi {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (W : Set (EuclideanSpace ℝ (Fin n))))
    (hnull : (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | x j = 0}) = 0)
    (w : ↥(h1_subspace W))
    (hodd : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) (gt836ReflectionIsometry j x) = -w.val.fst x) :
    ∃ ψ : ↥(h1_subspace W),
      (ψ.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set
          (EuclideanSpace ℝ (Fin n)))]
        (fun x => max ({x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator
          (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x - 0) 0) ∧
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
        inner ℝ (w.val.snd x) (ψ.val.snd x) = ‖ψ.val.snd x‖ ^ 2) ∧
      (Section2.boundary_trace n hn W hb hl ψ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
        (fun x => max ({x : EuclideanSpace ℝ (Fin n) | 0 < x j}.indicator
          (Section2.boundary_trace n hn W hb hl w : EuclideanSpace ℝ (Fin n) → ℝ) x - 0) 0) := by
  have hz := section7_linear_half_element j hWR w hodd
  have hTz := section7_linear_half_trace n hn j W hb hl hnull w hz.choose hz.choose_spec.1
  have hψ := exists_h1_shifted_positive_part hn hb hl hz.choose 0
  refine ⟨hψ.choose, ?_, ?_, ?_⟩
  · filter_upwards [hψ.choose_spec.1, hz.choose_spec.1] with x h1 h2
    rw [h1, h2]
  · exact section7_linear_pair_ae _ hz.choose_spec.1 hz.choose_spec.2 hψ.choose_spec.2.1
  · filter_upwards [hψ.choose_spec.2.2, hTz] with x h1 h2
    rw [h1, h2]

end PaperFormalization.Internal

end
