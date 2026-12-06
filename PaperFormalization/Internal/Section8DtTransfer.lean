module

public import PaperFormalization.Internal.Section8StatementsTop
import PaperFormalization.Internal.Section5UHGlobalLocalTest
import Mathlib.Tactic.Ring

/-!
# Section 8: the datum trick

A local solution with face coefficients `Γᵢ(t)` is a constant-`γ` local solution with the
solution-dependent datum `T u + (γ/Γᵢ)(gᵢ − T u)`: pointwise on each face the two integrands
differ by the constant factor `γ`.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5 PaperFormalization.Section8
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- On the face graph the gap trace at the chart point is the trace at `x`. -/
theorem section8_faceTrace_of_mem_graph (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (i : Fin 2) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ section3Graph a Q ε R h i) :
    s8FaceTrace n hn W hb hl a Q ε h u i (Q (x - a)).fst =
      Section2.boundary_trace n hn W hb hl u x := by
  unfold s8FaceTrace
  congr 1
  rw [← hx.2]
  have : WithLp.toLp 2 ((Q (x - a)).fst, (Q (x - a)).snd) = Q (x - a) := rfl
  rw [this, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]

/-- Scaling an integrand by a nonzero constant. -/
theorem section8_scale_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) (γ : ℝ)
    (hγ : γ ≠ 0) (A B : α → ℝ) (hae : ∀ᵐ x ∂μ, A x = γ * B x) (hB : Integrable B μ) :
    Integrable A μ ∧ γ⁻¹ * ∫ x, A x ∂μ = ∫ x, B x ∂μ := by
  refine ⟨(hB.const_mul γ).congr (hae.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae hae, integral_const_mul, inv_mul_cancel_left₀ hγ]

/-- Termwise equal face sums preserve the vanishing identity. -/
theorem section8_sum_zero (B : ℝ) (F G : Fin 2 → ℝ) (h : ∀ i, F i = G i)
    (h0 : B + ∑ i, G i = 0) : B + ∑ i, F i = 0 := by
  rw [Finset.sum_congr rfl fun i _ => h i]
  exact h0

/-- The pointwise algebra of the datum trick. -/
theorem section8_datum_algebra (X G c γ ψ : ℝ) :
    (X - (X + γ / c * (G - X))) * ψ = γ * (c⁻¹ * ((X - G) * ψ)) := by
  ring

theorem section8_datum_transfer : A52.s8_datum_transfer_statement := by
  intro n hn W hb hl a Q ε R γ hγ Γ h g u hh hsol
  unfold s8LocalSol at hsol
  unfold Section3.section3_is_local_robin_solution
  dsimp only at hsol ⊢
  intro ψ hψ hψR
  obtain ⟨h1, h2, h3⟩ := hsol ψ hψ hψR
  have hmeas : ∀ i : Fin 2, MeasurableSet (section3Graph a Q ε R h i ∩
      frontier (W : Set (EuclideanSpace ℝ (Fin n)))) := fun i =>
    (section5UH_graph_measurableSet a Q ε R h hh i).inter isClosed_frontier.measurableSet
  have hae : ∀ i : Fin 2, ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩
        frontier (W : Set (EuclideanSpace ℝ (Fin n)))),
      (Section2.boundary_trace n hn W hb hl u x -
        (s8FaceTrace n hn W hb hl a Q ε h u i (Q (x - a)).fst +
          γ / Γ i (Q (x - a)).fst * (g i (Q (x - a)).fst -
            s8FaceTrace n hn W hb hl a Q ε h u i (Q (x - a)).fst))) * ψ x =
      γ * ((Γ i (Q (x - a)).fst)⁻¹ * ((Section2.boundary_trace n hn W hb hl u x -
        g i (Q (x - a)).fst) * ψ x)) := by
    intro i
    filter_upwards [ae_restrict_mem (hmeas i)] with x hx
    rw [section8_faceTrace_of_mem_graph n hn W hb hl a Q ε R h u i x hx.1]
    exact section8_datum_algebra _ _ _ _ _
  refine ⟨h1, fun i => ?_, ?_⟩
  · exact (section8_scale_integral _ γ hγ.ne' _ _ (hae i) (h2 i)).1
  · exact section8_sum_zero _ _ _
      (fun i => (section8_scale_integral _ γ hγ.ne' _ _ (hae i) (h2 i)).2) h3

end PaperFormalization.Internal

end
