module

public import PaperFormalization.Internal.Section2RigidityRepresentative
public import PaperFormalization.Internal.Section2RigidityBoundary
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Internal.Section2PhaseGeometry

/-! # Piecewise rigidity from zero gradients, jumps, and outer trace -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section2

theorem section2_piecewise_rigidity_of_frontier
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
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hD_domain : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))))
    (hΩU : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)))
    (hDU : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)))
    (hDV : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))
    (hVfront : frontier ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) ⊆
      frontier (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ frontier (D 1 : Set (EuclideanSpace ℝ (Fin n))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) :
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
  let Tplus := boundary_trace n hn U g.1.1 g.1.2
  let Tminus := boundary_trace n hn V g.2.1 g.2.2
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  (u.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (U : Set _)] 0 →
  (u.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (V : Set _)] 0 →
  (∀ i, (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ (D i)] (Tminus um : EuclideanSpace ℝ (Fin n) → ℝ)) →
  (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] 0 →
  (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set _)] 0 ∧
    (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (V : Set _)] 0 := by
  intro U V σ g Tplus Tminus up um hgradplus hgradminus hjump houter
  obtain ⟨f, hfsmooth, hfcompact, huf, hTf, hffinite⟩ :=
    exists_smooth_trace_representative_of_gradient_zero n hn U g.1.1 g.1.2 up hgradplus
  obtain ⟨q, hqsmooth, hqcompact, huq, hTq, hqfinite⟩ :=
    exists_smooth_trace_representative_of_gradient_zero n hn V g.2.1 g.2.2 um hgradminus
  have heqD (i : Fin 2) : EqOn f q (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
    apply eqOn_frontier_of_ae_eq_of_has_lipschitz_boundary hn (hD_lipschitz i)
      hfsmooth.continuous hqsmooth.continuous
    have hTfD : (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ (D i)] f :=
      ae_restrict_of_ae_restrict_of_subset (hDU i) hTf
    have hTqD : (Tminus um : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ (D i)] q :=
      ae_restrict_of_ae_restrict_of_subset (hDV i) hTq
    exact hTfD.symm.trans ((hjump i).trans hTqD)
  have heqV : EqOn f q (frontier (V : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro x hx
    rcases hVfront hx with hx | hx
    · exact heqD 0 hx
    · exact heqD 1 hx
  have hzeroΩ : EqOn f 0 (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    apply eqOn_frontier_of_ae_eq_of_has_lipschitz_boundary hn hΩ_lipschitz
      hfsmooth.continuous continuous_zero
    have hTfΩ : (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ Ω] f :=
      ae_restrict_of_ae_restrict_of_subset hΩU hTf
    exact hTfΩ.symm.trans houter
  have hVU : frontier (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier (U : Set _) := by
    intro x hx
    rcases hVfront hx with hx | hx
    · exact hDU 0 hx
    · exact hDU 1 hx
  have hVΩ : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω := by
    intro x hx
    rcases hx with hx | hx
    · exact hD_inside 0 hx
    · exact hD_inside 1 hx
  have hnpos : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  let : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  have hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))) ≠ Set.univ := by
    intro hΩuniv
    exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n))
      (by simpa only [hΩuniv] using hΩ_bounded)
  have hΩnonempty : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    (hD_domain 0).nonempty.elim fun x hx => ⟨x, hD_inside 0 hx⟩
  have hfrontnonempty := nonempty_frontier_iff.mpr ⟨hΩnonempty, hΩne⟩
  obtain ⟨hfzero, hqzero⟩ := phase_representatives_eq_zero_of_finite_image
    hΩ_domain hfrontnonempty rfl hVΩ hVU hΩU hfsmooth.continuous hqsmooth.continuous
    hffinite hqfinite heqV hzeroΩ
  constructor
  · apply huf.trans
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    exact hfzero hx
  · apply huq.trans
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
    exact hqzero hx

end PaperFormalization.Internal

end
