module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section8Smul
public import PaperFormalization.Internal.Section8LinfFinite
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith

/-! # Section 8: L∞ bound for the variable-bonding Robin problem (truncation / maximum principle) -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal
open PaperFormalization
open PaperFormalization.Internal
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- One-sided bound: a variable-bonding solution whose datum is `≤ c` a.e. is `≤ c` a.e. -/
theorem section8_linf_upper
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
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < γ i x)
    (hcont : ∀ i, ContinuousOn (γ i) (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))))
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (c : ℝ)
    (hb : ∀ᵐ x ∂((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))),
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ≤ c)
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u) :
    (∀ᵐ x ∂volume.restrict (((Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))), u.val.fst.fst x ≤ c) ∧
      (∀ᵐ x ∂volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), u.val.snd.fst x ≤ c) := by
  classical
  have hsol' := hsol
  dsimp only [Section8.is_robin_variable_solution] at hsol'
  rcases hsol' with ⟨htrace, houter, hinterior⟩
  refine section8_maximum_principle_finite n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap hΩ_domain hD_domain γ hγ hcont k hk c u ?_ houter hinterior
  filter_upwards [htrace, hb] with x hx1 hx2
  exact (le_of_eq hx1).trans hx2

theorem section8_linf : s8_linf_statement := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap hΩ_domain hD_domain
    γ hγ k hk φ u hcont hsol
  classical
  dsimp only
  let X := EuclideanSpace ℝ (Fin n)
  let Uopen : TopologicalSpace.Opens X :=
    ⟨(Ω : Set X) \ closure ((D 0 : Set X) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩
  let Vopen : TopologicalSpace.Opens X := D 0 ⊔ D 1
  let boundaryMeasure : Measure X :=
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure X).restrict (frontier (Ω : Set X))
  by_cases htop : eLpNorm φ ∞ boundaryMeasure = ∞
  · have htop' : eLpNorm φ ∞
        ((Measure.euclideanHausdorffMeasure (n - 1) : Measure X).restrict
          (frontier (Ω : Set X))) = ∞ := by
      simpa [boundaryMeasure] using htop
    simp only [htop']
    exact ⟨le_top, le_top⟩
  · let c : ℝ := (eLpNorm φ ∞ boundaryMeasure).toReal
    have hc : 0 ≤ c := ENNReal.toReal_nonneg
    have hnormeq : eLpNorm φ ∞ boundaryMeasure = eLpNormEssSup (φ : X → ℝ) boundaryMeasure :=
      eLpNorm_exponent_top (Lp.aestronglyMeasurable φ)
    have hc_norm : ENNReal.ofReal c = eLpNorm φ ∞ boundaryMeasure := by
      dsimp [c]
      exact ENNReal.ofReal_toReal htop
    have hess : eLpNormEssSup (φ : X → ℝ) boundaryMeasure ≠ ∞ := by
      rw [← hnormeq]
      exact htop
    have hφbound : ∀ᵐ x ∂boundaryMeasure, |(φ : X → ℝ) x| ≤ c := by
      filter_upwards [enorm_ae_le_eLpNormEssSup (φ : X → ℝ) boundaryMeasure] with x hx
      have hx' := (ENNReal.toReal_le_toReal enorm_ne_top hess).2 hx
      simpa [c, hnormeq] using hx'
    have hu_neg : (-u).val = (-1 : ℝ) • u.val :=
      (Submodule.coe_neg (Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)).toSubmodule u).trans
        (neg_one_smul ℝ _).symm
    have hneg := section8_robin_variable_smul_aux n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u (-u) (-1) hu_neg hsol
    have hbpos : ∀ᵐ x ∂boundaryMeasure, (φ : X → ℝ) x ≤ c :=
      hφbound.mono fun x hx => (abs_le.mp hx).2
    have hbneg : ∀ᵐ x ∂boundaryMeasure, (((-1 : ℝ) • φ : Lp ℝ 2 boundaryMeasure) : X → ℝ) x ≤ c := by
      filter_upwards [hφbound, Lp.coeFn_smul (-1 : ℝ) φ] with x hx hx2
      rw [hx2]
      have := (abs_le.mp hx).1
      change (-1 : ℝ) * (φ : X → ℝ) x ≤ c
      linarith
    have hUp := section8_linf_upper n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hgap hΩ_domain hD_domain γ hγ hcont k hk φ u c hbpos hsol
    have hUn := section8_linf_upper n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hgap hΩ_domain hD_domain γ hγ hcont k hk ((-1 : ℝ) • φ) (-u) c hbneg hneg
    have hscalarNegU : ((-u).val.fst.fst : X → ℝ) =ᵐ[volume.restrict (Uopen : Set X)]
        (-1 : ℝ) • (u.val.fst.fst : X → ℝ) := by
      have hproj : (-u).val.fst.fst = (-1 : ℝ) • u.val.fst.fst := by rw [hu_neg]; rfl
      rw [hproj]
      exact Lp.coeFn_smul _ _
    have hscalarNegV : ((-u).val.snd.fst : X → ℝ) =ᵐ[volume.restrict (Vopen : Set X)]
        (-1 : ℝ) • (u.val.snd.fst : X → ℝ) := by
      have hproj : (-u).val.snd.fst = (-1 : ℝ) • u.val.snd.fst := by rw [hu_neg]; rfl
      rw [hproj]
      exact Lp.coeFn_smul _ _
    have habsU : ∀ᵐ x ∂volume.restrict (Uopen : Set X), |u.val.fst.fst x| ≤ c := by
      filter_upwards [hUp.1, hUn.1, hscalarNegU] with x hu hneg hrep
      rw [hrep] at hneg
      change (-1 : ℝ) * u.val.fst.fst x ≤ c at hneg
      exact abs_le.mpr ⟨by linarith, hu⟩
    have habsV : ∀ᵐ x ∂volume.restrict (Vopen : Set X), |u.val.snd.fst x| ≤ c := by
      filter_upwards [hUp.2, hUn.2, hscalarNegV] with x hu hneg hrep
      rw [hrep] at hneg
      change (-1 : ℝ) * u.val.snd.fst x ≤ c at hneg
      exact abs_le.mpr ⟨by linarith, hu⟩
    have hLpBoundU : eLpNormEssSup (u.val.fst.fst : X → ℝ)
        (volume.restrict (Uopen : Set X)) ≤ ENNReal.ofReal c := by
      apply eLpNormEssSup_le_of_ae_bound
      simpa only [Real.norm_eq_abs] using habsU
    have hLpBoundV : eLpNormEssSup (u.val.snd.fst : X → ℝ)
        (volume.restrict (Vopen : Set X)) ≤ ENNReal.ofReal c := by
      apply eLpNormEssSup_le_of_ae_bound
      simpa only [Real.norm_eq_abs] using habsV
    constructor
    · calc
        eLpNorm (u.val.fst.fst) ∞ (volume.restrict (Uopen : Set X)) =
            eLpNormEssSup (u.val.fst.fst) (volume.restrict (Uopen : Set X)) :=
          eLpNorm_exponent_top (Lp.aestronglyMeasurable (u.val.fst.fst))
        _ ≤ ENNReal.ofReal c := hLpBoundU
        _ ≤ eLpNorm φ ∞ boundaryMeasure := by
          simpa [boundaryMeasure] using hc_norm.le
    · calc
        eLpNorm (u.val.snd.fst) ∞ (volume.restrict (Vopen : Set X)) =
            eLpNormEssSup (u.val.snd.fst) (volume.restrict (Vopen : Set X)) :=
          eLpNorm_exponent_top (Lp.aestronglyMeasurable (u.val.snd.fst))
        _ ≤ ENNReal.ofReal c := hLpBoundV
        _ ≤ eLpNorm φ ∞ boundaryMeasure := by
          simpa [boundaryMeasure] using hc_norm.le

end PaperFormalization.Internal

end
