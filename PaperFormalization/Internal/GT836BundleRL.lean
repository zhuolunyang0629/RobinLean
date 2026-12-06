module

public import PaperFormalization.Internal.GT836BundleRLTrace
public import PaperFormalization.Internal.GT836BundleStatements
public import PaperFormalization.Internal.Section2PhaseBoundary

/-! # The matrix local identity

From the Robin weak form tested with `v ∈ H¹(U)` vanishing outside `closedBall x₀ ρ'`: the outer trace
and the traces on the other inclusion boundaries vanish by trace locality, which leaves the single
inclusion term `i`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ContDiff

namespace PaperFormalization.Internal.GT836Bundle

theorem rl_frontier_off_ball {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (hball : Metric.ball x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Metric.ball x₀ ρ)ᶜ := by
  intro x hx hxb
  rw [Ω.isOpen.frontier_eq] at hx
  exact hx.2 (hball hxb)

theorem rl_sum_single (γ : ℝ) (J : Fin 2 → ℝ) (i : Fin 2) (h : ∀ l, l ≠ i → J l = 0) :
    (∑ l : Fin 2, γ⁻¹ * J l) = γ⁻¹ * J i := by
  rw [Finset.sum_eq_single i]
  · intro l _ hl
    rw [h l hl, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem rl_neg_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) (γ : ℝ) (f g : α → ℝ) :
    ∫ x, (-γ⁻¹ * f x) * g x ∂μ = -(γ⁻¹ * ∫ x, f x * g x ∂μ) := by
  rw [← integral_const_mul, ← integral_neg]
  congr 1
  ext x
  ring

theorem rl_close (A γ S J : ℝ) (h : A + S = 0) (hS : S = γ⁻¹ * J) : A = -(γ⁻¹ * J) := by
  linarith

theorem section2_matrix_local_identity : section2_matrix_local_identity_statement := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u hrob
  intro U V σ g Tplus Tminus up um i x₀ ρ ρ' hρ hball hdisj v hv
  have hfΩ := section2_frontier_outer_subset n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap
  have hfD := section2_frontier_inclusion_subset_outer n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  have tz := rl_trace_ae_zero hn U g.1.1 g.1.2 x₀ ρ ρ' hρ v hv
  have hmono : ∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ (Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set _) →
      ((Tplus v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict S] 0) := fun S hS =>
    tz.filter_mono (ae_mono (Measure.restrict_mono_set _ hS))
  have hΩtz : (Tplus v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] (fun _ => (0 : ℝ)) :=
    hmono _ fun x hx => ⟨rl_frontier_off_ball Ω x₀ ρ hball hx, hfΩ hx⟩
  have hDtz : ∀ l : Fin 2, l ≠ i → (Tplus v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ (D l)]
      (fun _ => (0 : ℝ)) := fun l hl =>
    hmono _ fun x hx => ⟨fun hxb => Set.disjoint_left.mp (hdisj l hl) hxb (frontier_subset_closure hx),
      hfD l hx⟩
  have hz : ∀ l : Fin 2, l ≠ i →
      (∫ x, (Tplus up x - Tminus um x) * Tplus v x ∂σ (D l)) = 0 := by
    intro l hl
    apply integral_eq_zero_of_ae
    filter_upwards [hDtz l hl] with x hx
    simp only [hx, mul_zero, Pi.zero_apply]
  have h2 := (show _ ∧ _ ∧ _ from hrob).2.1 v hΩtz
  rw [rl_neg_integral]
  exact rl_close _ γ _ _ h2 (rl_sum_single γ _ i hz)

end PaperFormalization.Internal.GT836Bundle
