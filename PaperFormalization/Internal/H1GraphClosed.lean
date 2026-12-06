module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import PaperFormalization.Internal.H1TestPairing
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Closedness of the literal L² weak-gradient graph

The graph is the intersection of the zero sets of its continuous test
pairings. No H¹ carrier or gradient-selection operation is defined here.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- The literal weak-gradient relation is closed in the sum-of-squares
product of scalar and vector L² spaces on any Euclidean open domain. -/
theorem isClosed_l2_weak_gradient_graph
    {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed {p : WithLp 2
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
       Lp (EuclideanSpace ℝ (Fin d)) 2
         (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) |
      has_weak_gradient_on Ω (p.fst : EuclideanSpace ℝ (Fin d) → ℝ)
        (p.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  let P := WithLp 2 (Lp ℝ 2 μ × Lp (EuclideanSpace ℝ (Fin d)) 2 μ)
  have hrestrict (ψ : TestFunction Ω ℝ ⊤)
      (F : EuclideanSpace ℝ (Fin d) → ℝ) :
      (∫ x, ψ x * F x ∂μ) = ∫ x, ψ x * F x ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [ψ.zero_on_compl hx, Pi.zero_apply, zero_mul]
  have hiff (p : P) :
      has_weak_gradient_on Ω (p.fst : EuclideanSpace ℝ (Fin d) → ℝ)
        (p.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ↔
      ∀ (v : EuclideanSpace ℝ (Fin d)) (φ : TestFunction Ω ℝ ⊤),
        (∫ x, φ x * inner ℝ v (p.snd x) ∂μ) +
        (∫ x, (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x * p.fst x
          ∂μ) = 0 := by
    constructor
    · intro hp v φ
      rw [hrestrict, hrestrict]
      exact eq_neg_iff_add_eq_zero.mp (hp.2.2 v φ)
    · intro hp
      refine ⟨?_, ?_, ?_⟩
      · exact locallyIntegrableOn_of_locallyIntegrable_restrict
          ((Lp.memLp p.fst).locallyIntegrable (show (1 : ENNReal) ≤ 2 from one_le_two))
      · exact locallyIntegrableOn_of_locallyIntegrable_restrict
          ((Lp.memLp p.snd).locallyIntegrable (show (1 : ENNReal) ≤ 2 from one_le_two))
      · intro v φ
        have heq := hp v φ
        rw [hrestrict, hrestrict] at heq
        exact eq_neg_iff_add_eq_zero.mpr heq
  have hset :
      {p : P | has_weak_gradient_on Ω (p.fst : EuclideanSpace ℝ (Fin d) → ℝ)
        (p.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} =
      ⋂ (v : EuclideanSpace ℝ (Fin d)) (φ : TestFunction Ω ℝ ⊤),
        {p : P | (∫ x, φ x * inner ℝ v (p.snd x) ∂μ) +
          (∫ x, (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x * p.fst x
            ∂μ) = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact hiff p
  change IsClosed {p : P |
    has_weak_gradient_on Ω (p.fst : EuclideanSpace ℝ (Fin d) → ℝ)
      (p.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
  rw [hset]
  apply isClosed_iInter
  intro v
  apply isClosed_iInter
  intro φ
  exact isClosed_eq (continuous_weak_gradient_test_pairing Ω v φ) continuous_const

end PaperFormalization.Internal
