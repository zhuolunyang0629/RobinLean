module

public import PaperFormalization.Internal.GT836InteriorEstimate
public import PaperFormalization.Internal.H1Restriction
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Local conormal estimate: interior patches from the interior estimate -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2

/-- Interior patch for the local conormal estimate (interior estimate at radius `ρ`): a ball `B(c, 2ρ)` inside `W ∩ B(a, r)` carries no
boundary flux, so the conormal identity restricts to the weakly harmonic identity there and the interior estimate gives a
`C¹` representative on `B(c, ρ)` with `section2C1BetaNorm ≤ C ‖u‖_{L∞(W ∩ B(a,r))}`; `C` depends only
on `(n, β, ρ)`. -/
theorem gt836_v10_interior (hGT : GT836V12.gt836_variable_statement) (n : ℕ) (hn : 2 ≤ n)
    (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (u : ↥(Sobolev.h1_subspace W)) (q : EuclideanSpace ℝ (Fin n) → ℝ)
      (a c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      Metric.ball c (2 * ρ) ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r →
      (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball a r →
        (∫ x, inner ℝ (u.val.snd x) (gradient ψ x)
            ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) =
          ∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
            Measure (EuclideanSpace ℝ (Fin n))).restrict
              (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : ∀ x ∈ Metric.ball c ρ, DifferentiableAt ℝ v x),
        ContDiffOn ℝ 1 v (Metric.ball c ρ) ∧
        v =ᵐ[volume.restrict (Metric.ball c ρ)] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        section2C1BetaNorm β (Metric.ball c ρ) ⟨v, hv⟩ ≤
          ENNReal.ofReal C * eLpNorm u.val.fst ∞
            (volume.restrict ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball a r)) := by
  obtain ⟨C, hC, hV12⟩ := gt836_interior_c1beta hGT n hn β hβ0 hβ1 ρ hρ
  refine ⟨C, hC, ?_⟩
  intro W u q a c r hsub hid
  have hBW : Metric.ball c (2 * ρ) ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) :=
    hsub.trans Set.inter_subset_left
  have hBle : (⟨Metric.ball c (2 * ρ), Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ≤ W := hBW
  have hmeas : volume.restrict (Metric.ball c (2 * ρ)) ≤
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))) := Measure.restrict_mono hBW le_rfl
  have htest : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball c (2 * ρ) →
      (∫ x, inner ℝ (u.val.snd x) (gradient ψ x) ∂volume.restrict (Metric.ball c (2 * ρ))) = 0 := by
    intro ψ hψ hψc hψs
    have h := hid ψ hψ hψc (hψs.trans (hsub.trans Set.inter_subset_right))
    have hR : (∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      have hxW : x ∉ (W : Set (EuclideanSpace ℝ (Fin n))) := by
        intro h'
        have hxx : x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ∩
            frontier (W : Set (EuclideanSpace ℝ (Fin n))) := ⟨h', hx⟩
        rw [W.isOpen.inter_frontier_eq] at hxx
        exact hxx
      have hxt : x ∉ tsupport ψ := fun h' => hxW (hBW (hψs h'))
      rw [image_eq_zero_of_notMem_tsupport hxt, mul_zero]
    have hL : (∫ x, inner ℝ (u.val.snd x) (gradient ψ x)
          ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) =
        ∫ x, inner ℝ (u.val.snd x) (gradient ψ x) ∂volume.restrict (Metric.ball c (2 * ρ)) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero W.isOpen.measurableSet hBW
      intro x hx
      have hxt : x ∉ tsupport ψ := fun h' => hx.2 (hψs h')
      simp [gradient, fderiv_of_notMem_tsupport ℝ hxt]
    rw [← hL, h, hR]
  obtain ⟨v, hv, hvC, hvae, hvb⟩ := hV12 c (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ)
    (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (has_weak_gradient_on_mono u.property hBle)
    ((Lp.memLp _).mono_measure hmeas) ((Lp.memLp _).mono_measure hmeas) htest
  refine ⟨v, hv, hvC, hvae, hvb.trans ?_⟩
  exact mul_le_mul' le_rfl (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))

end PaperFormalization.Internal

end
