module

public import PaperFormalization.Internal.Section5UHGlobalLocalLimit
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Section 8: weighted limit passage and weight integrability

The variable-weight limit is the constant-weight limit (`γ := 1`) with face coefficient
`wt i x * F i x`.
-/

set_option autoImplicit false

public section

open Set Metric Filter PaperFormalization.Section3
open scoped Topology NNReal ContDiff

namespace PaperFormalization.Internal

section Limit

open MeasureTheory

/-- A bounded continuous weight times an integrable function on a measurable set. -/
theorem section8Loc_weight_integrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    {μ : Measure E} {S : Set E} (hS : MeasurableSet S)
    {wt f : E → ℝ} (hcont : ContinuousOn wt S) {C : ℝ} (hC : ∀ x ∈ S, ‖wt x‖ ≤ C)
    (hf : Integrable f (μ.restrict S)) : Integrable (fun x => wt x * f x) (μ.restrict S) := by
  refine hf.bdd_mul (c := C) (hcont.aestronglyMeasurable hS) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  exact hC x hx

/-- Weighted limit passage in the cut-off local identities. -/
theorem section8Loc_limit {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {R : ℝ} (hR : 0 < R) {W : Set (EuclideanSpace ℝ (Fin n))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) (hWR : ∀ x ∈ W, ‖(Q (x - a)).fst‖ < R)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hwall : ∀ x, ‖(Q (x - a)).fst‖ = R → ψ x = 0)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG : Integrable G (volume.restrict W)) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (Γ : Fin 2 → Set (EuclideanSpace ℝ (Fin n))) (hΓm : ∀ i, MeasurableSet (Γ i))
    (hΓR : ∀ i, ∀ x ∈ Γ i, ‖(Q (x - a)).fst‖ < R)
    (wt F : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ i, Integrable (fun x => wt i x * (F i x * ψ x)) (μ.restrict (Γ i)))
    (hstep : ∀ m : ℕ, (∫ x in W,
        fderiv ℝ (fun y => section5UHWallCutoff a Q R m y * ψ y) x (G x)) +
      ∑ i : Fin 2, ∫ x in Γ i, wt i x * (F i x * (section5UHWallCutoff a Q R m x * ψ x)) ∂μ = 0) :
    (∫ x in W, fderiv ℝ ψ x (G x)) + ∑ i : Fin 2, ∫ x in Γ i, wt i x * (F i x * ψ x) ∂μ = 0 := by
  have hlim := section5UH_cutoff_identity_limit a Q hR hWm hWb hWR hψ hwall hG 1 μ Γ hΓm hΓR
    (fun i x => wt i x * F i x)
    (fun i => (hf i).congr (Eventually.of_forall fun x => by beta_reduce; ring))
    (fun m => by
      refine Eq.trans ?_ (hstep m)
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inv_one, one_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; ring))
  refine Eq.trans ?_ hlim
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inv_one, one_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; ring)

/-- Termwise equal face sums preserve the vanishing identity. -/
theorem section8Loc_sum_zero (B : ℝ) (F G : Fin 2 → ℝ) (h : ∀ i, F i = G i)
    (h0 : B + ∑ i, G i = 0) : B + ∑ i, F i = 0 := by
  rw [Finset.sum_congr rfl fun i _ => h i]
  exact h0

end Limit

end PaperFormalization.Internal

end
