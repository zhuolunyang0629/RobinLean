module

public import PaperFormalization.Frozen.Section8RobinVariable
public import PaperFormalization.Internal.Section5UHInclusionFlux
import PaperFormalization.Internal.Section5UHInclusionTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 8, the inclusion gradient estimate: the Neumann flux of `u₋` on one inclusion, variable bonding

The third clause of `Section8.is_robin_variable_solution`, tested with `χψ`, gives
`kᵢ ∫_{Dᵢ} ∇u₋·∇ψ = ∫_{∂Dᵢ} γᵢ⁻¹ (vPlus − vM) ψ`; copy of `section5_inclusion_flux` with `γ ↦ γᵢ(x)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators
open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

open Section2Adequacy

/-- Boundary terms of the inclusion clause for the cutoff test. -/
theorem section8_g3_boundary_terms {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (σ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) → Measure (EuclideanSpace ℝ (Fin n)))
    (hσ : ∀ W, σ W = μ.restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hDV : ∀ l, frontier (D l : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier (V : Set _))
    (i : Fin 2) (T₁ T₂ T Ψ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hT : T =ᵐ[σ V] Ψ)
    (hΨeq : ∀ x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))), Ψ =ᶠ[𝓝 x] ψ)
    (hΨout : ∀ l, l ≠ i → ∀ x ∈ closure (D l : Set (EuclideanSpace ℝ (Fin n))), x ∉ tsupport Ψ)
    (l : Fin 2) :
    ∫ x, (γ l x)⁻¹ * ((T₁ x - T₂ x) * T x) ∂σ (D l) =
      if l = i then ∫ x, (γ i x)⁻¹ * ((T₁ x - T₂ x) * ψ x) ∂σ (D i) else 0 := by
  rw [hσ] at hT
  rw [hσ, hσ]
  have hTl : T =ᵐ[μ.restrict (frontier (D l : Set (EuclideanSpace ℝ (Fin n))))] Ψ :=
    hT.filter_mono (ae_mono (Measure.restrict_mono_set _ (hDV l)))
  split_ifs with hl
  · subst l
    refine integral_congr_ae ?_
    filter_upwards [hTl, ae_restrict_mem isClosed_frontier.measurableSet] with x hx hxD
    exact congrArg (fun t => (γ i x)⁻¹ * ((T₁ x - T₂ x) * t))
      (hx.trans (hΨeq x (frontier_subset_closure hxD)).eq_of_nhds)
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [hTl, ae_restrict_mem isClosed_frontier.measurableSet] with x hx hxD
    refine (congrArg (fun t => (γ l x)⁻¹ * ((T₁ x - T₂ x) * t))
      (hx.trans (image_eq_zero_of_notMem_tsupport
        (hΨout l hl x (frontier_subset_closure hxD))))).trans ?_
    simp

theorem section8_g3_flux_core
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ) (k : Fin 2 → ℝ)
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
        Ω.isOpen.sdiff isClosed_closure⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
    let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    let g := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
    let Tplus := boundary_trace n hn U g.1.1 g.1.2
    let Tminus := boundary_trace n hn V g.2.1 g.2.2
    let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
    let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
    (∀ w : ↥(Sobolev.h1_subspace V),
      (∑ i : Fin 2,
        ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x) ∂volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))) -
        (∑ i : Fin 2,
          ∫ x, (γ i x)⁻¹ * ((Tplus up x - Tminus um x) * Tminus w x) ∂σ (D i)) = 0) →
    ∀ i, ∀ vPlus vM : EuclideanSpace ℝ (Fin n) → ℝ,
      (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ (D i)] vPlus →
      (Tminus um : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ (D i)] vM →
      ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      k i * ∫ x, inner ℝ (u.val.snd.snd x) (gradient ψ x) ∂volume.restrict
        (D i : Set (EuclideanSpace ℝ (Fin n))) =
        ∫ x, (γ i x)⁻¹ * ((vPlus x - vM x) * ψ x) ∂σ (D i) := by
  intro U V σ g Tplus Tminus up um
  have hTmEq : Tminus = boundary_trace n hn V g.2.1 g.2.2 := rfl
  clear_value Tplus Tminus up um
  intro hweak i vPlus vM hP hM ψ hψ hψc
  have hT := boundary_trace_has_characterization n hn V g.2.1 g.2.2
  rw [← hTmEq] at hT
  have hDV := section2_frontier_inclusion_subset_union n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have hcldis := section2_closure_inclusions_disjoint n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have hdis : ∀ l, l ≠ i →
      Disjoint (closure (D i : Set (EuclideanSpace ℝ (Fin n)))) (closure (D l : Set _)) := by
    intro l hl
    fin_cases i <;> fin_cases l
    · exact (hl rfl).elim
    · exact hcldis
    · exact hcldis.symm
    · exact (hl rfl).elim
  have hsub : ∀ j, (D j : Set (EuclideanSpace ℝ (Fin n))) ⊆ V := by
    intro j x hx
    fin_cases j
    · exact Or.inl hx
    · exact Or.inr hx
  have hK : IsCompact (closure (D i : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hΩ_bounded.subset (hD_inside i)).isCompact_closure
  obtain ⟨Ψ, hΨ, hΨc, hΨeq, hΨout⟩ := section5_inclusion_cutoff_test D i hK hdis ψ hψ
  obtain ⟨v, hv1, hv2⟩ := test_in_h1 V hΨ hΨc
  have hTv := hT Ψ hΨ hΨc v hv1
  have hw := hweak v
  have hbulk := section5_inclusion_bulk_terms D (V : Set (EuclideanSpace ℝ (Fin n))) hsub i
    (u.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) Ψ ψ k hv2 hΨeq hΨout
  have hbdry := section8_g3_boundary_terms
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) σ
    (fun _ => rfl) D V hDV i
    (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) (Tminus um : EuclideanSpace ℝ (Fin n) → ℝ)
    (Tminus v : EuclideanSpace ℝ (Fin n) → ℝ) Ψ ψ γ hTv hΨeq hΨout
  simp only [hbulk, hbdry, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hw
  have hB : (∫ x, (γ i x)⁻¹ * ((Tplus up x - Tminus um x) * ψ x) ∂σ (D i)) =
      ∫ x, (γ i x)⁻¹ * ((vPlus x - vM x) * ψ x) ∂σ (D i) := by
    refine integral_congr_ae ?_
    filter_upwards [hP, hM] with x h1 h2
    simp only [h1, h2]
  rw [hB] at hw
  linarith

theorem section8_g3_inclusion_flux
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < γ i x)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u)
    (vPlus vM : EuclideanSpace ℝ (Fin n) → ℝ)
    (hvPc : ∀ i, ContinuousOn vPlus (((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) ∪
        frontier (D i : Set (EuclideanSpace ℝ (Fin n)))))
    (hvPae : vPlus =ᵐ[volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))]
        (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (hvMc : ∀ i, ContinuousOn vM (closure (D i : Set (EuclideanSpace ℝ (Fin n)))))
    (hvMae : vM =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
      (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, inner ℝ (u.val.snd.snd x) (gradient ψ x) ∂volume.restrict
        (D i : Set (EuclideanSpace ℝ (Fin n))) =
      ∫ x, (k i * γ i x)⁻¹ * (vPlus x - vM x) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hP := section5_inclusion_trace_plus n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap u vPlus hvPc hvPae i
  have hM := section5_inclusion_trace_minus n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap u vM hvMc hvMae i
  have hcore := section8_g3_flux_core n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap γ k u hsol.2.2 i vPlus vM hP hM ψ hψ hψc
  have hki : k i ≠ 0 := (hk i).ne'
  have hrhs : (∫ x, (k i * γ i x)⁻¹ * (vPlus x - vM x) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (D i : Set (EuclideanSpace ℝ (Fin n))))) =
      (k i)⁻¹ * ∫ x, (γ i x)⁻¹ * ((vPlus x - vM x) * ψ x) ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [mul_inv]; ring)
  have hX := congrArg (fun t => (k i)⁻¹ * t) hcore
  simp only [inv_mul_cancel_left₀ hki] at hX
  rw [hrhs, hX]

end PaperFormalization.Internal

end
