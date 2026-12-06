module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Internal.Section2AdequacyHelpers
public import PaperFormalization.Internal.Section2PhaseBoundary
public import PaperFormalization.Frozen.PiecewiseH1Subspace
import PaperFormalization.Internal.CompactSmoothCutoff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Lemma 5.5, inclusion gradient assembly: the Neumann flux of `u₋` on one inclusion

The third clause of `is_robin_solution`, tested with `χψ` (χ = 1 near `closure Dᵢ`, supported away from
`closure Dⱼ`), gives `kᵢ ∫_{Dᵢ} ∇u₋·∇ψ = γ⁻¹ ∫_{∂Dᵢ} (vPlus − vM) ψ` once the two traces are identified with
`vPlus` and `vM` on `∂Dᵢ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators
open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

open Section2Adequacy

/-- A smooth compactly supported test equal to `ψ` near `closure Dᵢ` and vanishing near the other
closures. -/
theorem section5_inclusion_cutoff_test {n : ℕ}
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (i : Fin 2)
    (hK : IsCompact (closure (D i : Set (EuclideanSpace ℝ (Fin n)))))
    (hdis : ∀ l, l ≠ i →
      Disjoint (closure (D i : Set (EuclideanSpace ℝ (Fin n)))) (closure (D l : Set _)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ Ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
      (∀ x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))), Ψ =ᶠ[𝓝 x] ψ) ∧
      (∀ l, l ≠ i → ∀ x ∈ closure (D l : Set (EuclideanSpace ℝ (Fin n))), x ∉ tsupport Ψ) := by
  let O : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ l, ⋂ (_ : l ≠ i), (closure (D l : Set (EuclideanSpace ℝ (Fin n))))ᶜ
  have hO : IsOpen O :=
    isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl
  have hKO : closure (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ O := by
    intro x hx
    simp only [O, Set.mem_iInter, Set.mem_compl_iff]
    intro l hl hxl
    exact Set.disjoint_left.mp (hdis l hl) hx hxl
  obtain ⟨χ, hχ, hχc, hχs, hχone, -, -⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact hK (U := ⟨O, hO⟩) hKO
  refine ⟨fun x => χ x * ψ x, hχ.mul hψ, hχc.mul_right, ?_, ?_⟩
  · intro x hx
    filter_upwards [hχone.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]
  · intro l hl x hx hxs
    have hxO : x ∈ O := hχs (tsupport_mul_subset_left hxs)
    simp only [O, Set.mem_iInter, Set.mem_compl_iff] at hxO
    exact hxO l hl hx

/-- Bulk terms of the inclusion clause for the cutoff test. -/
theorem section5_inclusion_bulk_terms {n : ℕ}
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (V : Set (EuclideanSpace ℝ (Fin n))) (hsub : ∀ l, (D l : Set (EuclideanSpace ℝ (Fin n))) ⊆ V)
    (i : Fin 2) (a g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ψ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (k : Fin 2 → ℝ)
    (hg : g =ᵐ[volume.restrict V] gradient Ψ)
    (hΨeq : ∀ x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))), Ψ =ᶠ[𝓝 x] ψ)
    (hΨout : ∀ l, l ≠ i → ∀ x ∈ closure (D l : Set (EuclideanSpace ℝ (Fin n))), x ∉ tsupport Ψ)
    (l : Fin 2) :
    (∫ x, k l * inner ℝ (a x) (g x) ∂volume.restrict (D l : Set (EuclideanSpace ℝ (Fin n)))) =
      if l = i then k i * ∫ x, inner ℝ (a x) (gradient ψ x)
        ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))) else 0 := by
  have hgl := hg.filter_mono (ae_mono (Measure.restrict_mono_set volume (hsub l)))
  split_ifs with hl
  · subst l
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hgl, ae_restrict_mem (D i).isOpen.measurableSet] with x hx hxD
    exact congrArg (fun t => k i * inner ℝ (a x) t)
      (hx.trans (hΨeq x (subset_closure hxD)).gradient_eq)
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [hgl, ae_restrict_mem (D l).isOpen.measurableSet] with x hx hxD
    refine (congrArg (fun t => k l * inner ℝ (a x) t)
      (hx.trans (gradient_zero_of_not_mem_tsupport (hΨout l hl x (subset_closure hxD))))).trans ?_
    simp

/-- Boundary terms of the inclusion clause for the cutoff test. -/
theorem section5_inclusion_boundary_terms {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (σ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) → Measure (EuclideanSpace ℝ (Fin n)))
    (hσ : ∀ W, σ W = μ.restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hDV : ∀ l, frontier (D l : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier (V : Set _))
    (i : Fin 2) (T₁ T₂ T Ψ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (hT : T =ᵐ[σ V] Ψ)
    (hΨeq : ∀ x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))), Ψ =ᶠ[𝓝 x] ψ)
    (hΨout : ∀ l, l ≠ i → ∀ x ∈ closure (D l : Set (EuclideanSpace ℝ (Fin n))), x ∉ tsupport Ψ)
    (l : Fin 2) :
    γ⁻¹ * (∫ x, (T₁ x - T₂ x) * T x ∂σ (D l)) =
      if l = i then γ⁻¹ * ∫ x, (T₁ x - T₂ x) * ψ x ∂σ (D i) else 0 := by
  rw [hσ] at hT
  rw [hσ, hσ]
  have hTl : T =ᵐ[μ.restrict (frontier (D l : Set (EuclideanSpace ℝ (Fin n))))] Ψ :=
    hT.filter_mono (ae_mono (Measure.restrict_mono_set _ (hDV l)))
  split_ifs with hl
  · subst l
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hTl, ae_restrict_mem isClosed_frontier.measurableSet] with x hx hxD
    exact congrArg (fun t => (T₁ x - T₂ x) * t)
      (hx.trans (hΨeq x (frontier_subset_closure hxD)).eq_of_nhds)
  · rw [integral_eq_zero_of_ae, mul_zero]
    filter_upwards [hTl, ae_restrict_mem isClosed_frontier.measurableSet] with x hx hxD
    exact (congrArg (fun t => (T₁ x - T₂ x) * t)
      (hx.trans (image_eq_zero_of_notMem_tsupport
        (hΨout l hl x (frontier_subset_closure hxD))))).trans (mul_zero _)

theorem section5_inclusion_flux_core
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
    (γ : ℝ) (k : Fin 2 → ℝ)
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
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i)) = 0) →
    ∀ i, ∀ vPlus vM : EuclideanSpace ℝ (Fin n) → ℝ,
      (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ (D i)] vPlus →
      (Tminus um : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ (D i)] vM →
      ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      k i * ∫ x, inner ℝ (u.val.snd.snd x) (gradient ψ x) ∂volume.restrict
        (D i : Set (EuclideanSpace ℝ (Fin n))) =
        γ⁻¹ * ∫ x, (vPlus x - vM x) * ψ x ∂σ (D i) := by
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
  have hbdry := section5_inclusion_boundary_terms
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) σ
    (fun _ => rfl) D V hDV i
    (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) (Tminus um : EuclideanSpace ℝ (Fin n) → ℝ)
    (Tminus v : EuclideanSpace ℝ (Fin n) → ℝ) Ψ ψ γ hTv hΨeq hΨout
  simp only [hbulk, hbdry, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hw
  have hB : (∫ x, (Tplus up x - Tminus um x) * ψ x ∂σ (D i)) =
      ∫ x, (vPlus x - vM x) * ψ x ∂σ (D i) := by
    refine integral_congr_ae ?_
    filter_upwards [hP, hM] with x h1 h2
    simp only [h1, h2]
  rw [hB] at hw
  linarith

end PaperFormalization.Internal

end
