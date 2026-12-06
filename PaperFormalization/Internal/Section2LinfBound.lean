module

public import PaperFormalization.Frozen.Section2RobinSolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Connected.Basic
import PaperFormalization.Frozen.Section2MaximumPrinciple
import PaperFormalization.Internal.Section2Adequacy
import PaperFormalization.Internal.Section2LinfBoundNegation
import Mathlib.Tactic.Linarith

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal
open PaperFormalization
open PaperFormalization.Section2
open PaperFormalization.Internal

namespace PaperFormalization.Internal

private theorem withLp_fst_fst_neg_bound {p : ℝ≥0∞} {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (x : WithLp p (WithLp p (A × B) × WithLp p (C × D))) :
    (-x).fst.fst = -x.fst.fst := by
  rw [WithLp.neg_fst, WithLp.neg_fst]

private theorem withLp_snd_fst_neg_bound {p : ℝ≥0∞} {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (x : WithLp p (WithLp p (A × B) × WithLp p (C × D))) :
    (-x).snd.fst = -x.snd.fst := by
  rw [WithLp.neg_snd, WithLp.neg_fst]

theorem section2_linf_bound_of_robin_solution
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
    (γ : ℝ) (hγ : 0 < γ)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hsol : is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u) :
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      (Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)
    let V : Set (EuclideanSpace ℝ (Fin n)) := (D 0 : Set _) ∪ D 1
    let σ : Measure (EuclideanSpace ℝ (Fin n)) :=
      (Measure.euclideanHausdorffMeasure (n - 1)).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
    eLpNorm u.val.fst.fst ∞ (volume.restrict U) ≤ eLpNorm φ ∞ σ ∧
      eLpNorm u.val.snd.fst ∞ (volume.restrict V) ≤ eLpNorm φ ∞ σ := by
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
    let f : X → ℝ := fun x => max (-c) (min c ((φ : X → ℝ) x))
    have hf_eq : f =ᵐ[boundaryMeasure] (φ : X → ℝ) := by
      filter_upwards [hφbound] with x hx
      have hlo : -c ≤ (φ : X → ℝ) x := (abs_le.mp hx).1
      have hhi : (φ : X → ℝ) x ≤ c := (abs_le.mp hx).2
      dsimp [f]
      rw [min_eq_right hhi, max_eq_right hlo]
    have hf_abs : ∀ x, |f x| ≤ c := by
      intro x
      have hlo : -c ≤ f x := by
        dsimp [f]
        exact le_max_left _ _
      have hhi : f x ≤ c := by
        dsimp [f]
        exact max_le (by linarith) (min_le_left _ _)
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hf_frontier : ∀ x ∈ frontier (Ω : Set X), f x ≤ c := by
      intro x hx
      exact (abs_le.mp (hf_abs x)).2
    have hsol' := hsol
    dsimp only [is_robin_solution] at hsol'
    rcases hsol' with ⟨htrace, houter, hinterior⟩
    have hclauses := section2_subsolution_clauses_of_solution_clauses
      n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
      γ k φ f hf_eq u htrace houter hinterior
    have hL1 := PaperFormalization.Section2.maximum_principle
      n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
      hΩ_domain hD_domain γ hγ k hk f u hclauses
    have hsSup_bound (g : X → ℝ)
        (hg : ∀ x ∈ frontier (Ω : Set X), g x ≤ c) :
        sSup ((fun x : X => (g x : EReal)) '' frontier (Ω : Set X)) ≤ (c : EReal) := by
      apply sSup_le
      intro y hy
      rcases (Set.mem_image (fun x : X => (g x : EReal)) _ _).1 hy with
        ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hg x hx)
    have hboundU : ∀ᵐ x ∂volume.restrict (Uopen : Set X), u.val.fst.fst x ≤ c := by
      filter_upwards [hL1.1] with x hx
      exact EReal.coe_le_coe_iff.mp (hx.trans (hsSup_bound f hf_frontier))
    have hboundV : ∀ᵐ x ∂volume.restrict (Vopen : Set X), u.val.snd.fst x ≤ c := by
      filter_upwards [hL1.2] with x hx
      exact EReal.coe_le_coe_iff.mp (hx.trans (hsSup_bound f hf_frontier))
    have hsolNeg := section2_linf_bound_solution_negation
      n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
      γ hγ k hk φ u hsol
    let fneg : X → ℝ := fun x => -f x
    have hfneg_eq : fneg =ᵐ[boundaryMeasure] ((-φ : Lp ℝ 2 boundaryMeasure) : X → ℝ) := by
      filter_upwards [hf_eq, Lp.coeFn_neg φ] with x hx hneg
      dsimp [fneg]
      rw [hx]
      exact (Set.mem_ofPred_eq.mp hneg).symm
    have hfneg_frontier : ∀ x ∈ frontier (Ω : Set X), fneg x ≤ c := by
      intro x hx
      have hlo : -c ≤ f x := (abs_le.mp (hf_abs x)).1
      dsimp [fneg]
      linarith
    have hsolNeg' := hsolNeg
    dsimp only [is_robin_solution] at hsolNeg'
    rcases hsolNeg' with ⟨htraceNeg, houterNeg, hinteriorNeg⟩
    have hclausesNeg := section2_subsolution_clauses_of_solution_clauses
      n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
      γ k (-φ) fneg hfneg_eq (-u) htraceNeg houterNeg hinteriorNeg
    have hL1Neg := PaperFormalization.Section2.maximum_principle
      n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
      hΩ_domain hD_domain γ hγ k hk fneg (-u) hclausesNeg
    have hboundNegU : ∀ᵐ x ∂volume.restrict (Uopen : Set X), (-u).val.fst.fst x ≤ c := by
      filter_upwards [hL1Neg.1] with x hx
      exact EReal.coe_le_coe_iff.mp (hx.trans (hsSup_bound fneg hfneg_frontier))
    have hboundNegV : ∀ᵐ x ∂volume.restrict (Vopen : Set X), (-u).val.snd.fst x ≤ c := by
      filter_upwards [hL1Neg.2] with x hx
      exact EReal.coe_le_coe_iff.mp (hx.trans (hsSup_bound fneg hfneg_frontier))
    have hscalarNegU : ((-u).val.fst.fst : X → ℝ) =ᵐ[volume.restrict (Uopen : Set X)]
        -(u.val.fst.fst : X → ℝ) := by
      have hu_neg : (-u).val = -(u.val) := by
        exact Submodule.coe_neg
          (Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)).toSubmodule u
      have hproj : (-u).val.fst.fst = -(u.val.fst.fst) :=
        (congrArg (fun z => z.fst.fst) hu_neg).trans
          (withLp_fst_fst_neg_bound u.val)
      rw [hproj]
      exact Lp.coeFn_neg _
    have hscalarNegV : ((-u).val.snd.fst : X → ℝ) =ᵐ[volume.restrict (Vopen : Set X)]
        -(u.val.snd.fst : X → ℝ) := by
      have hu_neg : (-u).val = -(u.val) := by
        exact Submodule.coe_neg
          (Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)).toSubmodule u
      have hproj : (-u).val.snd.fst = -(u.val.snd.fst) :=
        (congrArg (fun z => z.snd.fst) hu_neg).trans
          (withLp_snd_fst_neg_bound u.val)
      rw [hproj]
      exact Lp.coeFn_neg _
    have habsU : ∀ᵐ x ∂volume.restrict (Uopen : Set X), |u.val.fst.fst x| ≤ c := by
      filter_upwards [hboundU, hboundNegU, hscalarNegU] with x hu hneg hrep
      rw [hrep] at hneg
      change -(u.val.fst.fst x) ≤ c at hneg
      exact abs_le.mpr ⟨by linarith, hu⟩
    have habsV : ∀ᵐ x ∂volume.restrict (Vopen : Set X), |u.val.snd.fst x| ≤ c := by
      filter_upwards [hboundV, hboundNegV, hscalarNegV] with x hu hneg hrep
      rw [hrep] at hneg
      change -(u.val.snd.fst x) ≤ c at hneg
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
