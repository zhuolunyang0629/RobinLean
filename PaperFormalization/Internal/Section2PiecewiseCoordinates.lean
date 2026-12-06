module

public import PaperFormalization.Frozen.Section2Energy
import PaperFormalization.Internal.Section2PiecewiseCoordinatesLemmas
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Ring

/-! # Coordinates and energy control on the piecewise H¹ space -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PaperFormalization.Internal

theorem section2_piecewise_norm_sq_eq
    (n : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)
    ∀ u : P, ‖u‖ ^ 2 =
      ‖u.val.fst.fst‖ ^ 2 + ‖u.val.fst.snd‖ ^ 2 +
        ‖u.val.snd.fst‖ ^ 2 + ‖u.val.snd.snd‖ ^ 2 := by
  dsimp only
  intro u
  change ‖u.val‖ ^ 2 = _
  have hfst := WithLp.prod_norm_sq_eq_of_L2 u.val.fst
  have hsnd := WithLp.prod_norm_sq_eq_of_L2 u.val.snd
  calc
    ‖u.val‖ ^ 2 = ‖u.val.fst‖ ^ 2 + ‖u.val.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 u.val
    _ = (‖u.val.fst.fst‖ ^ 2 + ‖u.val.fst.snd‖ ^ 2) +
        (‖u.val.snd.fst‖ ^ 2 + ‖u.val.snd.snd‖ ^ 2) :=
      congrArg₂ (· + ·) hfst hsnd
    _ = ‖u.val.fst.fst‖ ^ 2 + ‖u.val.fst.snd‖ ^ 2 +
        ‖u.val.snd.fst‖ ^ 2 + ‖u.val.snd.snd‖ ^ 2 := by ring

theorem section2_exists_coordinate_maps_on_closed_submodule
    (n : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)
    ∀ Z : ClosedSubmodule ℝ P,
    ∃ PZ : ↥Z →L[ℝ] WithLp 2
      (Lp ℝ 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))) ×
        Lp ℝ 2 (volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))),
    ∃ GZ : ↥Z →L[ℝ] WithLp 2
      (Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
          closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))) ×
        Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))),
      (∀ z : ↥Z,
        (PZ z).fst = z.val.val.fst.fst ∧
        (PZ z).snd = z.val.val.snd.fst ∧
        (GZ z).fst = z.val.val.fst.snd ∧
        (GZ z).snd = z.val.val.snd.snd) ∧
      ∀ z : ↥Z, ‖z‖ ^ 2 = ‖PZ z‖ ^ 2 + ‖GZ z‖ ^ 2 := by
  dsimp only
  intro Z
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let ι : ↥Z →L[ℝ]
      WithLp 2 (WithLp 2
        (Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) ×
          Lp (EuclideanSpace ℝ (Fin n)) 2
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) ×
        WithLp 2
          (Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) ×
            Lp (EuclideanSpace ℝ (Fin n)) 2
              (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))))) :=
    ((Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)).subtypeL).comp Z.subtypeL
  let ιplus := (WithLp.fstL 2 ℝ _ _).comp ι
  let ιminus := (WithLp.sndL 2 ℝ _ _).comp ι
  let PZ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))))
      (Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))))).symm.toContinuousLinearMap.comp
      (((WithLp.fstL 2 ℝ _ _).comp ιplus).prod ((WithLp.fstL 2 ℝ _ _).comp ιminus))
  let GZ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))))
      (Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))))).symm.toContinuousLinearMap.comp
      (((WithLp.sndL 2 ℝ _ _).comp ιplus).prod ((WithLp.sndL 2 ℝ _ _).comp ιminus))
  have hcoords (z : ↥Z) :
      (PZ z).fst = z.val.val.fst.fst ∧
      (PZ z).snd = z.val.val.snd.fst ∧
      (GZ z).fst = z.val.val.fst.snd ∧
      (GZ z).snd = z.val.val.snd.snd := by
    -- Peel `toLp` with an explicit `Eq.trans` rather than a `simp` rfl-step: the
    -- rfl-step makes the kernel compare `WithLp.fst` terms at different `Lp`
    -- types, which costs about 18 s of kernel type checking.
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [PZ, GZ, ιplus, ιminus, ι, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
        WithLp.prodContinuousLinearEquiv_symm_apply]
    · refine (WithLp.toLp_fst _).trans ?_
      simp only [WithLp.fstL_apply, Submodule.coe_subtypeL, Submodule.subtype_apply]
      rfl
    · refine (WithLp.toLp_snd _).trans ?_
      simp only [WithLp.fstL_apply, WithLp.sndL_apply, Submodule.coe_subtypeL,
        Submodule.subtype_apply]
      rfl
    · refine (WithLp.toLp_fst _).trans ?_
      simp only [WithLp.fstL_apply, WithLp.sndL_apply, Submodule.coe_subtypeL,
        Submodule.subtype_apply]
      rfl
    · refine (WithLp.toLp_snd _).trans ?_
      simp only [WithLp.sndL_apply, Submodule.coe_subtypeL, Submodule.subtype_apply]
      rfl
  refine ⟨PZ, GZ, hcoords, ?_⟩
  intro z
  change ‖z.val‖ ^ 2 = _
  have hbase := section2_piecewise_norm_sq_eq n Ω D z.val
  have hP := WithLp.prod_norm_sq_eq_of_L2 (PZ z)
  have hG := WithLp.prod_norm_sq_eq_of_L2 (GZ z)
  exact (hcoords z).elim fun hp0 hrest =>
    hrest.elim fun hp1 hrest =>
      hrest.elim fun hg0 hg1 => by
        have hp0n : ‖(PZ z).fst‖ ^ 2 = ‖z.val.val.fst.fst‖ ^ 2 :=
          congrArg (fun x => ‖x‖ ^ 2) hp0
        have hp1n : ‖(PZ z).snd‖ ^ 2 = ‖z.val.val.snd.fst‖ ^ 2 :=
          congrArg (fun x => ‖x‖ ^ 2) hp1
        have hg0n : ‖(GZ z).fst‖ ^ 2 = ‖z.val.val.fst.snd‖ ^ 2 :=
          congrArg (fun x => ‖x‖ ^ 2) hg0
        have hg1n : ‖(GZ z).snd‖ ^ 2 = ‖z.val.val.snd.snd‖ ^ 2 :=
          congrArg (fun x => ‖x‖ ^ 2) hg1
        have hpPair : ‖(PZ z).fst‖ ^ 2 + ‖(PZ z).snd‖ ^ 2 =
            ‖z.val.val.fst.fst‖ ^ 2 + ‖z.val.val.snd.fst‖ ^ 2 :=
          congrArg₂ (· + ·) hp0n hp1n
        have hgPair : ‖(GZ z).fst‖ ^ 2 + ‖(GZ z).snd‖ ^ 2 =
            ‖z.val.val.fst.snd‖ ^ 2 + ‖z.val.val.snd.snd‖ ^ 2 :=
          congrArg₂ (· + ·) hg0n hg1n
        have hPairs := congrArg₂ (· + ·) hpPair hgPair
        have hgroup :
            ‖z.val.val.fst.fst‖ ^ 2 + ‖z.val.val.fst.snd‖ ^ 2 +
              ‖z.val.val.snd.fst‖ ^ 2 + ‖z.val.val.snd.snd‖ ^ 2 =
            (‖z.val.val.fst.fst‖ ^ 2 + ‖z.val.val.snd.fst‖ ^ 2) +
              (‖z.val.val.fst.snd‖ ^ 2 + ‖z.val.val.snd.snd‖ ^ 2) := by
          ring
        have hcomponents := hgroup.trans hPairs.symm
        have hPG : ‖PZ z‖ ^ 2 + ‖GZ z‖ ^ 2 =
            (‖(PZ z).fst‖ ^ 2 + ‖(PZ z).snd‖ ^ 2) +
              (‖(GZ z).fst‖ ^ 2 + ‖(GZ z).snd‖ ^ 2) :=
          congrArg₂ (· + ·) hP hG
        exact hbase.trans (hcomponents.trans hPG.symm)

theorem section2_gradient_norm_sq_le_energy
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
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i) :
    let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)
    let I := Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk
    ∀ u : P, ‖u.val.fst.snd‖ ^ 2 + ‖u.val.snd.snd‖ ^ 2 ≤
      max 1 (max (k 0)⁻¹ (k 1)⁻¹) * I u := by
  dsimp only
  intro u
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  let Tplus := Section2.boundary_trace n hn U g.1.1 g.1.2
  let Tminus := Section2.boundary_trace n hn V g.2.1 g.2.2
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  let exterior : ℝ :=
    ∫ x, ‖u.val.fst.snd x‖ ^ 2 ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))
  let S : Fin 2 → ℝ := fun i =>
    ∫ x, k i * ‖u.val.snd.snd x‖ ^ 2 ∂volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))
  let J : Fin 2 → ℝ := fun i =>
    ∫ x, |Tplus up x - Tminus um x| ^ 2 ∂σ (D i)
  have hEnergy : Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk u =
      exterior + (∑ i : Fin 2, S i) + ∑ i : Fin 2, γ⁻¹ * J i := by
    rfl
  have hDisjoint : Disjoint (D 0 : Set (EuclideanSpace ℝ (Fin n)))
      (D 1 : Set (EuclideanSpace ℝ (Fin n))) := by
    rcases hgap with ⟨ε, hε, hsep⟩
    apply Set.disjoint_left.mpr
    intro x hx0 hx1
    have hx : ε ≤ 0 := by simpa using hsep x hx0 x hx1
    exact (not_le_of_gt hε) hx
  let t : Fin 2 → ℝ := fun i =>
    ∫ x in (D i : Set (EuclideanSpace ℝ (Fin n))),
      ‖u.val.snd.snd x‖ ^ 2 ∂volume
  have hUnion : ‖u.val.snd.snd‖ ^ 2 = t 0 + t 1 := by
    simpa only [t] using
      (Section2PiecewiseCoordinates.norm_sq_lp_union_eq_set_integrals
        hDisjoint (D 1).isOpen.measurableSet
        u.val.snd.snd)
  have hExterior : ‖u.val.fst.snd‖ ^ 2 = exterior := by
    exact Section2PiecewiseCoordinates.norm_sq_lp_eq_integral u.val.fst.snd
  have hS (i : Fin 2) : S i = k i * t i := by
    simp only [S, t, integral_const_mul]
  have ht_nonneg (i : Fin 2) : 0 ≤ t i := by
    dsimp [t]
    exact integral_nonneg fun x => sq_nonneg _
  have hS_nonneg (i : Fin 2) : 0 ≤ S i := by
    dsimp [S]
    exact integral_nonneg fun x => mul_nonneg (le_of_lt (hk i)) (sq_nonneg _)
  have hExterior_nonneg : 0 ≤ exterior :=
    hExterior.symm ▸ sq_nonneg ‖u.val.fst.snd‖
  have hCoefficient (i : Fin 2) : t i ≤ (k i)⁻¹ * S i := by
    rw [hS i]
    calc
      t i = (k i)⁻¹ * (k i * t i) := by
        calc
          t i = 1 * t i := by ring
          _ = ((k i)⁻¹ * k i) * t i :=
            congrArg (fun a : ℝ => a * t i) (inv_mul_cancel₀ (ne_of_gt (hk i))).symm
          _ = (k i)⁻¹ * (k i * t i) := by ring
      _ ≤ (k i)⁻¹ * (k i * t i) := le_rfl
  have hEnergy_lower : exterior + S 0 + S 1 ≤
      Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
        hD_inside hclearance hgap γ hγ k hk u := by
    rw [hEnergy]
    have hJ : 0 ≤ ∑ i : Fin 2, γ⁻¹ * J i := by
      apply Finset.sum_nonneg
      intro i hi
      dsimp [J]
      exact mul_nonneg (inv_nonneg.mpr hγ.le)
        (integral_nonneg fun x => sq_nonneg _)
    simp only [Fin.sum_univ_two] at hJ ⊢
    nlinarith [hJ]
  change ‖u.val.fst.snd‖ ^ 2 + ‖u.val.snd.snd‖ ^ 2 ≤
    max 1 (max (k 0)⁻¹ (k 1)⁻¹) *
      Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
        hD_inside hclearance hgap γ hγ k hk u
  rw [hExterior, hUnion]
  simpa only [add_assoc] using
    Section2PiecewiseCoordinates.max_weighted_bulk_bound k exterior
      (S 0) (S 1) (t 0) (t 1)
      (Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
        hD_inside hclearance hgap γ hγ k hk u)
      hExterior_nonneg (hS_nonneg 0) (hS_nonneg 1)
      (hCoefficient 0) (hCoefficient 1) hEnergy_lower

end PaperFormalization.Internal

end
