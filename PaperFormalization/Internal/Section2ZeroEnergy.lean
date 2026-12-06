module

public import PaperFormalization.Frozen.Section2Energy
public import PaperFormalization.Frozen.Section2Admissible
public import PaperFormalization.Internal.Section2PhaseFacts
import Mathlib.Tactic.FinCases

/-! # Section 2 zero-energy rigidity

Adapts the literal zero-energy condition to the established piecewise rigidity theorem.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped BigOperators
open PaperFormalization.Section2

namespace PaperFormalization.Internal

theorem section2_zero_energy_rigidity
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
    let E := EuclideanSpace ℝ (Fin n)
    let P := Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)
    let σ := Measure.restrict (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
    let A := Section2.admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
    let I := Section2.energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk
    IsConnected (Ω : Set E) → (∀ i, IsConnected (D i : Set E)) →
    ∀ z : P, z ∈ A (0 : Lp ℝ 2 σ) → I z = 0 → z = 0 := by
  intro E P σ A I hΩc hDc z hz hI
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σphase := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
  let Tplus := boundary_trace n hn U g.1.1 g.1.2
  let Tminus := boundary_trace n hn V g.2.1 g.2.2
  let up : ↥(Sobolev.h1_subspace U) := ⟨z.val.fst, z.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨z.val.snd, z.property.2⟩
  let T0 : ℝ := ∫ x, ‖z.val.fst.snd x‖ ^ 2 ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))
  let S : Fin 2 → ℝ := fun i => ∫ x, k i * ‖z.val.snd.snd x‖ ^ 2 ∂volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))
  let J : Fin 2 → ℝ := fun i => ∫ x, |Tplus up x - Tminus um x| ^ 2 ∂σphase (D i)
  change I z = 0 at hI
  dsimp only [I, Section2.energy] at hI
  simp only [Fin.sum_univ_two] at hI
  have hT0_nonneg : 0 ≤ T0 := by
    dsimp only [T0]
    exact integral_nonneg (fun x => sq_nonneg ‖z.val.fst.snd x‖)
  have hS_nonneg (i : Fin 2) : 0 ≤ S i := by
    dsimp only [S]
    apply integral_nonneg
    intro x
    exact mul_nonneg (le_of_lt (hk i)) (sq_nonneg ‖z.val.snd.snd x‖)
  have hJ_nonneg (i : Fin 2) : 0 ≤ J i := by
    dsimp only [J]
    exact integral_nonneg (fun x => sq_nonneg |Tplus up x - Tminus um x|)
  have hγinv_nonneg : 0 ≤ γ⁻¹ := inv_nonneg.mpr (le_of_lt hγ)
  have hγJ_nonneg (i : Fin 2) : 0 ≤ γ⁻¹ * J i := mul_nonneg hγinv_nonneg (hJ_nonneg i)
  have hIform : T0 + (S 0 + S 1) + (γ⁻¹ * J 0 + γ⁻¹ * J 1) = 0 := by
    exact hI
  have hterms := section2_integrable_terms n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap k z
  dsimp only at hterms
  have hIt0 : Integrable (fun x => ‖z.val.fst.snd x‖ ^ 2) (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hterms (0 : ↥(Sobolev.h1_subspace U)) (0 : ↥(Sobolev.h1_subspace V)) 0).1
  have hIS (i : Fin 2) : Integrable (fun x => k i * ‖z.val.snd.snd x‖ ^ 2)
      (volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hterms (0 : ↥(Sobolev.h1_subspace U)) (0 : ↥(Sobolev.h1_subspace V)) i).2.1
  have hIJ (i : Fin 2) : Integrable (fun x => |Tplus up x - Tminus um x| ^ 2) (σphase (D i)) :=
    (hterms (0 : ↥(Sobolev.h1_subspace U)) (0 : ↥(Sobolev.h1_subspace V)) i).2.2.1
  have hbulk_sum_nonneg : 0 ≤ T0 + (S 0 + S 1) :=
    add_nonneg hT0_nonneg (add_nonneg (hS_nonneg 0) (hS_nonneg 1))
  have hJ_sum_nonneg : 0 ≤ γ⁻¹ * J 0 + γ⁻¹ * J 1 :=
    add_nonneg (hγJ_nonneg 0) (hγJ_nonneg 1)
  have henergy_split :=
    (add_eq_zero_iff_of_nonneg hbulk_sum_nonneg hJ_sum_nonneg).mp hIform
  have hbulk_split :=
    (add_eq_zero_iff_of_nonneg hT0_nonneg (add_nonneg (hS_nonneg 0) (hS_nonneg 1))).mp henergy_split.1
  have hS_split :=
    (add_eq_zero_iff_of_nonneg (hS_nonneg 0) (hS_nonneg 1)).mp hbulk_split.2
  have hJ_split :=
    (add_eq_zero_iff_of_nonneg (hγJ_nonneg 0) (hγJ_nonneg 1)).mp henergy_split.2
  have hT0_zero : T0 = 0 := hbulk_split.1
  have hS0_zero : S 0 = 0 := hS_split.1
  have hS1_zero : S 1 = 0 := hS_split.2
  have hJ0_weighted : γ⁻¹ * J 0 = 0 := hJ_split.1
  have hJ1_weighted : γ⁻¹ * J 1 = 0 := hJ_split.2
  have hγinv_ne : γ⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hγ)
  have hJ0_zero : J 0 = 0 := (mul_eq_zero.mp hJ0_weighted).resolve_left hγinv_ne
  have hJ1_zero : J 1 = 0 := (mul_eq_zero.mp hJ1_weighted).resolve_left hγinv_ne
  have hgradU_sq : (fun x => ‖z.val.fst.snd x‖ ^ 2) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖z.val.fst.snd x‖) hIt0).mp hT0_zero
  have hgradU : (z.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
    filter_upwards [hgradU_sq] with x hx
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
  have hgradDi (i : Fin 2) : (z.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
    have hsq : (fun x => ‖z.val.snd.snd x‖ ^ 2) =ᵐ[volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
      have hSi : S i = 0 := by
        fin_cases i
        · exact hS0_zero
        · exact hS1_zero
      have hweighted := (integral_eq_zero_iff_of_nonneg
        (fun x => mul_nonneg (le_of_lt (hk i)) (sq_nonneg ‖z.val.snd.snd x‖)) (hIS i)).mp (by simpa only [S] using hSi)
      filter_upwards [hweighted] with x hx
      rcases mul_eq_zero.mp hx with hk0 | hnorm
      · exact False.elim ((ne_of_gt (hk i)) hk0)
      · exact hnorm
    filter_upwards [hsq] with x hx
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
  have hgradV : (z.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
    change (z.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)] 0
    change (∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), z.val.snd.snd x = 0)
    rw [ae_restrict_union_iff]
    exact ⟨hgradDi 0, hgradDi 1⟩
  have hjump (i : Fin 2) : (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σphase (D i)] (Tminus um : EuclideanSpace ℝ (Fin n) → ℝ) := by
    have hJi : J i = 0 := by
      fin_cases i
      · exact hJ0_zero
      · exact hJ1_zero
    have hJae : (fun x => |Tplus up x - Tminus um x| ^ 2) =ᵐ[σphase (D i)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg |Tplus up x - Tminus um x|) (hIJ i)).mp (by simpa only [J] using hJi)
    filter_upwards [hJae] with x hx
    have habs : |Tplus up x - Tminus um x| = 0 := eq_zero_of_pow_eq_zero hx
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  have htrace : (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ] 0 := by
    change z ∈ A (0 : Lp ℝ 2 σ) at hz
    change (Tplus up : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ] ((0 : Lp ℝ 2 σ) : EuclideanSpace ℝ (Fin n) → ℝ) at hz
    exact hz.trans (Lp.coeFn_zero ℝ 2 σ)
  have hscalars := section2_piecewise_rigidity n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap hΩc hDc z hgradU hgradV hjump htrace
  have hscalarU : (z.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
      ((0 : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) : EuclideanSpace ℝ (Fin n) → ℝ) :=
    hscalars.1.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))).symm
  have hgradU' : (z.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
      ((0 : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    hgradU.trans (Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))).symm
  have hscalarV : (z.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
      ((0 : Lp ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))))) : EuclideanSpace ℝ (Fin n) → ℝ) :=
    hscalars.2.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))))).symm
  have hgradV' : (z.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
      ((0 : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))))) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    hgradV.trans (Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))))).symm
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact Lp.ext hscalarU
    · exact Lp.ext hgradU'
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact Lp.ext hscalarV
    · exact Lp.ext hgradV'

end PaperFormalization.Internal

end
