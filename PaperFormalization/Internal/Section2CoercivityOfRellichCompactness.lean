module

public import PaperFormalization.Internal.Section2PiecewiseCoordinates
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Phase subsequences conditional on Rellich compactness -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology

namespace PaperFormalization.Internal

theorem section2_r20c_of_r15 (hR15 : ∀ (d : ℕ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
  let E := EuclideanSpace ℝ (Fin d)
  let μ := volume.restrict (W : Set E)
  let H := Sobolev.h1_subspace W
  Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
  ∀ u : ℕ → H, Bornology.IsBounded (Set.range u) →
    ∃ v : Lp ℝ 2 μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun j ↦ (u (s j)).val.fst) atTop (𝓝 v)) :
∀ (n : ℕ)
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
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1);
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩;
  ∀ u : ℕ → P, Bornology.IsBounded (Set.range u) →
    ∃ f : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))),
    ∃ g : Lp ℝ 2 (volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)),
    ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun j ↦ (u (s j)).val.fst.fst) atTop (𝓝 f) ∧
      Tendsto (fun j ↦ (u (s j)).val.snd.fst) atTop (𝓝 g) := by
  intro n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap P U u hu
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let uU : ℕ → ↥(Sobolev.h1_subspace U) := fun j => ⟨(u j).val.fst, (u j).property.1⟩
  let uV : ℕ → ↥(Sobolev.h1_subspace V) := fun j => ⟨(u j).val.snd, (u j).property.2⟩
  have hbU : Bornology.IsBounded (Set.range uU) := by
    rcases isBounded_iff_forall_norm_le.mp hu with ⟨C, hC⟩
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (WithLp.norm_fst_le _ (u j).val).trans (hC _ ⟨j, rfl⟩)
  have hbV : Bornology.IsBounded (Set.range uV) := by
    rcases isBounded_iff_forall_norm_le.mp hu with ⟨C, hC⟩
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (WithLp.norm_snd_le _ (u j).val).trans (hC _ ⟨j, rfl⟩)
  have hg := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  exact (hR15 n U hg.1.1 hg.1.2 uU hbU).elim fun f hf =>
    hf.elim fun s₁ hs₁ => by
      have hbVs : Bornology.IsBounded (Set.range (fun j => uV (s₁ j))) :=
        hbV.subset (by rintro _ ⟨j, rfl⟩; exact ⟨s₁ j, rfl⟩)
      exact (hR15 n V hg.2.1 hg.2.2 (fun j => uV (s₁ j)) hbVs).elim fun g hg =>
        hg.elim fun s₂ hs₂ =>
          ⟨f, g, s₁ ∘ s₂, hs₁.1.comp hs₂.1,
            hs₁.2.comp hs₂.1.tendsto_atTop, hs₂.2⟩

theorem section2_r20c'_of_r15 (hR15 : ∀ (d : ℕ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
  let E := EuclideanSpace ℝ (Fin d)
  let μ := volume.restrict (W : Set E)
  let H := Sobolev.h1_subspace W
  Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
  ∀ u : ℕ → H, Bornology.IsBounded (Set.range u) →
    ∃ v : Lp ℝ 2 μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun j ↦ (u (s j)).val.fst) atTop (𝓝 v)) :
∀ (n : ℕ)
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
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y),
  let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1);
  ∀ (Z : ClosedSubmodule ℝ P) (PZ : ↥Z →L[ℝ] WithLp 2 (Lp ℝ 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))) × Lp ℝ 2 (volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)))),
  (∀ z : ↥Z, (PZ z).fst = z.val.val.fst.fst ∧ (PZ z).snd = z.val.val.snd.fst) →
  ∀ x : ℕ → ↥Z, (∀ j, ‖x j‖ ≤ 1) →
    ∃ p : WithLp 2 (Lp ℝ 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))) × Lp ℝ 2 (volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))), ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun j ↦ PZ (x (s j))) atTop (𝓝 p) := by
  intro n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap P Z PZ hPZ x hx
  have hb : Bornology.IsBounded (Set.range (fun j => (x j).val)) := by
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨1, by rintro _ ⟨j, rfl⟩; exact hx j⟩
  exact (section2_r20c_of_r15 hR15 n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap (fun j => (x j).val) hb).elim fun f hf =>
    hf.elim fun g hg => hg.elim fun s hs => by
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ
        (Lp ℝ 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))))
        (Lp ℝ 2 (volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)))
      refine ⟨e.symm (f, g), s, hs.1, ?_⟩
      have ht := (e.symm.continuous.tendsto (f, g)).comp (hs.2.1.prodMk_nhds hs.2.2)
      have heq (j : ℕ) : PZ (x (s j)) =
          e.symm ((x (s j)).val.val.fst.fst, (x (s j)).val.val.snd.fst) := by
        apply WithLp.ofLp_injective
        exact Prod.ext (hPZ _).1 (hPZ _).2
      exact ht.congr' (Filter.Eventually.of_forall fun j => (heq j).symm)

end PaperFormalization.Internal

end
