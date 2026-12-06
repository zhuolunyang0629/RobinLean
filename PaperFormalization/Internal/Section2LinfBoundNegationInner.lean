module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Internal.Section2PhaseFacts
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PaperFormalization.Internal.Section2Integrability
import Mathlib.Tactic.Linarith

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal BigOperators
open PaperFormalization
open PaperFormalization.Section2
open PaperFormalization.Internal

namespace PaperFormalization.Internal

private theorem integral_neg_of_integrable_for_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : Integrable f μ) :
    (∫ x, -f x ∂μ) = -(∫ x, f x ∂μ) := by
  have hsum : (∫ x, f x ∂μ) + (∫ x, (-f) x ∂μ) = 0 := by
    calc
      _ = ∫ x, (f + -f) x ∂μ := (integral_add hf hf.neg).symm
      _ = 0 := by simp
  have hfun : (∫ x, -f x ∂μ) = ∫ x, (-f) x ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    rfl
  rw [hfun]
  linarith

private theorem withLp_fst_neg {p : ℝ≥0∞} {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (x : WithLp p (A × B)) :
    (-x).fst = -x.fst := WithLp.neg_fst x

private theorem withLp_snd_neg {p : ℝ≥0∞} {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (x : WithLp p (A × B)) :
    (-x).snd = -x.snd := WithLp.neg_snd x

private theorem withLp_fst_snd_neg {p : ℝ≥0∞} {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (x : WithLp p (WithLp p (A × B) × WithLp p (C × D))) :
    (-x).fst.snd = -x.fst.snd := by
  rw [WithLp.neg_fst, WithLp.neg_snd]

private theorem withLp_snd_snd_neg {p : ℝ≥0∞} {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (x : WithLp p (WithLp p (A × B) × WithLp p (C × D))) :
    (-x).snd.snd = -x.snd.snd := by
  rw [WithLp.neg_snd, WithLp.neg_snd]

variable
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
    (γ : ℝ) (hγ : 0 < γ)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))


theorem section2_linf_bound_solution_negation_inner_clause
    (hsol : is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
        closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
    let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap
    let Tplus := boundary_trace n hn U g.1.1 g.1.2
    let Tminus := boundary_trace n hn V g.2.1 g.2.2
    let upNeg : ↥(Sobolev.h1_subspace U) := ⟨(-u).val.fst, (-u).property.1⟩
    let umNeg : ↥(Sobolev.h1_subspace V) := ⟨(-u).val.snd, (-u).property.2⟩
    ∀ w : ↥(Sobolev.h1_subspace V),
      (∑ i : Fin 2,
        ∫ x, k i * inner ℝ ((-u).val.snd.snd x) (w.val.snd x)
          ∂volume.restrict ((D i) : Set (EuclideanSpace ℝ (Fin n)))) -
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus upNeg x - Tminus umNeg x) * Tminus w x ∂σ (D i)) = 0 := by
  classical
  dsimp only
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  let Tplus := boundary_trace n hn U g.1.1 g.1.2
  let Tminus := boundary_trace n hn V g.2.1 g.2.2
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  let upNeg : ↥(Sobolev.h1_subspace U) := ⟨(-u).val.fst, (-u).property.1⟩
  let umNeg : ↥(Sobolev.h1_subspace V) := ⟨(-u).val.snd, (-u).property.2⟩
  let hterms := section2_integrable_terms n hn Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap k u
  have hinterior := hsol.2.2
  have hu_neg : (-u).val = -(u.val) := by
    exact Submodule.coe_neg
      (Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)).toSubmodule u
  have hupNeg : upNeg = -up := by
    apply Subtype.ext
    change ((-u).val).fst = -(u.val.fst)
    exact (congrArg (fun z => z.fst) hu_neg).trans (withLp_fst_neg u.val)
  have humNeg : umNeg = -um := by
    apply Subtype.ext
    change ((-u).val).snd = -(u.val.snd)
    exact (congrArg (fun z => z.snd) hu_neg).trans (withLp_snd_neg u.val)
  have htracePlusU : (Tplus upNeg : (EuclideanSpace ℝ (Fin n)) → ℝ) =ᵐ[σ U] -(Tplus up : (EuclideanSpace ℝ (Fin n)) → ℝ) := by
    filter_upwards [Lp.coeFn_neg (Tplus up)] with x hx
    change Tplus upNeg x = -(Tplus up x)
    simpa only [hupNeg, map_neg, Pi.neg_apply] using hx
  have htraceMinusV : (Tminus umNeg : (EuclideanSpace ℝ (Fin n)) → ℝ) =ᵐ[σ V] -(Tminus um : (EuclideanSpace ℝ (Fin n)) → ℝ) := by
    filter_upwards [Lp.coeFn_neg (Tminus um)] with x hx
    change Tminus umNeg x = -(Tminus um x)
    simpa only [humNeg, map_neg, Pi.neg_apply] using hx
  have htransfer := section2_trace_ae_transfer n hn Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have htransferPlus := htransfer (Tplus upNeg : (EuclideanSpace ℝ (Fin n)) → ℝ) (fun x => -(Tplus up x))
  have htransferMinus := htransfer (Tminus umNeg : (EuclideanSpace ℝ (Fin n)) → ℝ) (fun x => -(Tminus um x))
  have htracePlusDi (i : Fin 2) := (htransferPlus.1 htracePlusU).2 i
  have htraceMinusDi (i : Fin 2) := htransferMinus.2 htraceMinusV i
  intro w
  have hgradRepV : (-u).val.snd.snd = -(u.val.snd.snd) := by
    exact (congrArg (fun z => z.snd.snd) hu_neg).trans (withLp_snd_snd_neg u.val)
  have hgradV : ((-u).val.snd.snd : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
      -(u.val.snd.snd : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [Lp.coeFn_neg (u.val.snd.snd)] with x hx
    change ((-u).val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
      -(u.val.snd.snd x)
    rw [hgradRepV]
    exact hx
  have hDiV (i : Fin 2) : (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    fin_cases i
    · change x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1
      exact Or.inl hx
    · change x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1
      exact Or.inr hx
  have hgradDi (i : Fin 2) : ((-u).val.snd.snd : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))) =ᵐ[
      volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))] -(u.val.snd.snd : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))) :=
    ae_restrict_of_ae_restrict_of_subset (hDiV i) hgradV
  have hbulkInt (i : Fin 2) :
      (∫ x, k i * inner ℝ ((-u).val.snd.snd x) (w.val.snd x) ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) =
      -(∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x) ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hAE : (fun x => k i * inner ℝ ((-u).val.snd.snd x) (w.val.snd x)) =ᵐ[
        volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x => -(k i * inner ℝ (u.val.snd.snd x) (w.val.snd x))) := by
      filter_upwards [hgradDi i] with x hx
      have hx' : ((-u).val.snd.snd x) = -(u.val.snd.snd x) := by
        simpa only [Pi.neg_apply] using hx
      calc
        k i * inner ℝ ((-u).val.snd.snd x) (w.val.snd x) =
            k i * inner ℝ (-(u.val.snd.snd x)) (w.val.snd x) := by rw [hx']
        _ = -(k i * inner ℝ (u.val.snd.snd x) (w.val.snd x)) := by
          calc
            _ = k i * -(inner ℝ (u.val.snd.snd x) (w.val.snd x)) :=
              congrArg (fun z : ℝ => k i * z) (inner_neg_left (u.val.snd.snd x) (w.val.snd x))
            _ = _ := by ring
    calc
      _ = ∫ x, -(k i * inner ℝ (u.val.snd.snd x) (w.val.snd x)) ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))) :=
        integral_congr_ae hAE
      _ = _ := integral_neg_of_integrable_for_bound _ _ (hterms 0 w i).2.2.2.2.2.1
  have hjumpInt (i : Fin 2) :
      (∫ x, (Tplus upNeg x - Tminus umNeg x) * Tminus w x ∂σ (D i)) =
      -(∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i)) := by
    have hAE : (fun x => (Tplus upNeg x - Tminus umNeg x) * Tminus w x) =ᵐ[σ (D i)]
        (fun x => -((Tplus up x - Tminus um x) * Tminus w x)) := by
      filter_upwards [htracePlusDi i, htraceMinusDi i] with x hx1 hx2
      have hx1' : Tplus upNeg x = -(Tplus up x) := by
        simpa only [Pi.neg_apply] using hx1
      have hx2' : Tminus umNeg x = -(Tminus um x) := by
        simpa only [Pi.neg_apply] using hx2
      have hdiff : Tplus upNeg x - Tminus umNeg x =
          -(Tplus up x - Tminus um x) := by
        calc
          Tplus upNeg x - Tminus umNeg x =
              -(Tplus up x) - (-(Tminus um x)) := congrArg₂ (fun a b : ℝ => a - b) hx1' hx2'
          _ = -(Tplus up x - Tminus um x) := by ring
      calc
        (Tplus upNeg x - Tminus umNeg x) * Tminus w x =
            (-(Tplus up x - Tminus um x)) * Tminus w x :=
              congrArg (fun z : ℝ => z * Tminus w x) hdiff
        _ = -((Tplus up x - Tminus um x) * Tminus w x) := by ring
    calc
      _ = ∫ x, -((Tplus up x - Tminus um x) * Tminus w x) ∂σ (D i) := integral_congr_ae hAE
      _ = _ := integral_neg_of_integrable_for_bound _ _ (hterms 0 w i).2.2.2.2.2.2
  have hbulkSum :
      (∑ i : Fin 2, ∫ x, k i * inner ℝ ((-u).val.snd.snd x) (w.val.snd x)
        ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) =
      -(∑ i : Fin 2, ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x)
        ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
    simp_rw [hbulkInt]
    simp only [Finset.sum_neg_distrib]
  have hjumpSum :
      (∑ i : Fin 2, γ⁻¹ *
        ∫ x, (Tplus upNeg x - Tminus umNeg x) * Tminus w x ∂σ (D i)) =
      -(∑ i : Fin 2, γ⁻¹ *
        ∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i)) := by
    simp_rw [hjumpInt]
    simp only [mul_neg, Finset.sum_neg_distrib]
  have hEq := hinterior w
  calc
    (∑ i : Fin 2, ∫ x, k i * inner ℝ ((-u).val.snd.snd x) (w.val.snd x)
      ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) -
      (∑ i : Fin 2, γ⁻¹ *
        ∫ x, (Tplus upNeg x - Tminus umNeg x) * Tminus w x ∂σ (D i)) =
      -((∑ i : Fin 2, ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x)
        ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) -
      (∑ i : Fin 2, γ⁻¹ *
        ∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i))) := by
          calc
            _ = (-(∑ i : Fin 2, ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x)
                  ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) -
                -(∑ i : Fin 2, γ⁻¹ *
                  ∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i))) :=
                  congrArg₂ (fun a b : ℝ => a - b) hbulkSum hjumpSum
            _ = _ := by ring
    _ = 0 := by rw [hEq]; simp
end PaperFormalization.Internal

end
