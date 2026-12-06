module

public import PaperFormalization.Internal.Section3NeumannFormIdentityStatement
public import PaperFormalization.Internal.Section3NeumannFormCoeff
public import PaperFormalization.Internal.Section3NeumannFormTest
public import PaperFormalization.Internal.Section3NeumannFormBulk
public import PaperFormalization.Internal.Section3NeumannFormPullback
public import PaperFormalization.Internal.Section3RobinC1Tests
public import PaperFormalization.Internal.Section3PatchGeometry
public import PaperFormalization.Internal.Section3LocalChartBijection
public import PaperFormalization.Internal.Section3LocalChartMaps
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Section 3 Neumann form: the face step (statement) and the proof of the identity from it
(the C¹-test Robin identity + test transfer + bulk change of variables). -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- The face step (staged). For `ψ = ζ ∘ Ψ⁻¹` (the test of `section3NF_test_transfer`), the two
Robin face terms equal `r^(n-2)` times the Neumann form minus its principal part (integrability of the
slab integrands is part of this step). -/
@[expose] def section3_neumann_form_faces_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0) (γ R c₁ c₂ ε : ℝ),
    0 < β → 0 < γ → 0 < R → 0 < c₁ → 0 < c₂ → 0 < ε →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section3_graph_geometry R c₁ c₂ h →
  ∀ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
    (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R →
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W)),
    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
    section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u →
  (∀ (i : Fin 2),
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        (∫ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
          ∫ t in Metric.ball 0 R,
            f (a + Q.symm (WithLp.toLp 2
              (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) *
            Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) ∧
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
        (∫⁻ x, f x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
          ∫⁻ t in Metric.ball 0 R,
            ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) *
              f (a + Q.symm (WithLp.toLp 2
                (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))))) →
  (let X := section4FlatteningMap ε (h 0) (h 1) a Q
      let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
      let DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y =>
        (ContinuousLinearMap.adjoint (fderiv ℝ X y)) (u.val.snd (X y))
      let v := fun (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) =>
        V (Q.symm (WithLp.toLp 2 (t, z)))
      let dv := fun (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) =>
        (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
      let tr := fun (i : Fin 2) (t : EuclideanSpace ℝ (Fin (n - 1))) =>
        Section2.boundary_trace n hn W hb hl u
          (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))
      ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R),
        ∀ w : ℝ → ℝ,
          w =ᵐ[volume.restrict (Set.Ioo (-ε) ε)] v t →
          ContinuousOn w (Set.Icc (-ε) ε) →
          (∀ z₁ ∈ Set.Icc (-ε) ε, ∀ z₂ ∈ Set.Icc (-ε) ε,
            w z₂ - w z₁ = ∫ z in z₁..z₂, dv t z) →
          w ε = tr 0 t ∧ w (-ε) = tr 1 t) →
  ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      Q.symm (WithLp.toLp 2 (ξ + r • (Q z).fst, (ε / r) * (Q z).snd))
    let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      section4FlatteningMap ε (h 0) (h 1) a Q (T z)
    let P : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r}
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u.val.fst (Ψ z)
    let Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) (u.val.snd (Ψ z))
    ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ →
      HasCompactSupport ζ → tsupport ζ ⊆ {z | ‖(Q z).fst‖ < 2} →
      ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, ψ x =
        if ‖(Q (x - a)).fst‖ < R then ζ (section3LocalChartInv ε h a Q ξ r x) else 0) →
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (Section2.boundary_trace n hn W hb hl u x -
          g i (Q (x - a)).fst) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
            Measure (EuclideanSpace ℝ (Fin n))).restrict
              (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) =
        r ^ (n - 2) * ((∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z) +
            w z • section3NFDrift γ h Q ξ r z - section3NFFlux γ h g Q ξ r z)) -
          (∫ z in P, (inner ℝ (-section3NFDrift γ h Q ξ r z) (Dw z) +
            section3NFZeroth γ h Q ξ r z * w z - section3NFSource γ h g Q ξ r z) * ζ z) -
          ∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z)))

/-- Assembly. The identity follows from the face step, the C¹-test Robin identity, the test transfer and the bulk
change of variables. -/
theorem section3_neumann_form_identity_of_faces
    (hfaces : section3_neumann_form_faces_statement) :
    section3_neumann_form_identity_statement := by
  intro n hn β γ R c₁ c₂ ε hβ hγ hR hc₁ hc₂ hε a Q h hg W hb hl hW g u hgH hsol hP3a hP3b
    ξ hξ r hlegal T Ψ P w Dw ζ hζ hζc hζs
  obtain ⟨ψ, hψ⟩ : ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ∀ x, ψ x =
      if ‖(Q (x - a)).fst‖ < R then ζ (section3LocalChartInv ε h a Q ξ r x) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hF : ∑ i : Fin 2, γ⁻¹ * ∫ x, (Section2.boundary_trace n hn W hb hl u x -
          g i (Q (x - a)).fst) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
            Measure (EuclideanSpace ℝ (Fin n))).restrict
              (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) =
        r ^ (n - 2) * ((∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z) +
            w z • section3NFDrift γ h Q ξ r z - section3NFFlux γ h g Q ξ r z)) -
          (∫ z in P, (inner ℝ (-section3NFDrift γ h Q ξ r z) (Dw z) +
            section3NFZeroth γ h Q ξ r z * w z - section3NFSource γ h g Q ξ r z) * ζ z) -
          ∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z))) :=
    hfaces n hn β γ R c₁ c₂ ε hβ hγ hR hc₁ hc₂ hε a Q h hg W hb hl hW g u hgH hsol
      hP3a hP3b ξ hξ hlegal ζ hζ hζc hζs ψ hψ
  obtain ⟨κ₁, κ₂, hκ₁, -, hD1⟩ := section3_patch_geometry (n - 1) R c₁ c₂ hR hc₁ hc₂
  obtain ⟨hr, -, -, -, hball, -, -, hthick⟩ := hD1 ε h ξ hε hg hξ hlegal
  have htwo : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2 :=
    fun t ht => (hthick t ht).2
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by exact_mod_cast le_top)
  obtain ⟨hψ1, hψc, hcollar, hψζ, hψ0⟩ :=
    section3NF_test_transfer hn hε hr hc₁ hc₂ hg a Q hlegal hball ζ hζ1 hζc hζs ψ hψ
  obtain ⟨-, -, hid⟩ := section3_robin_c1_tests n hn W hb hl a Q ε R γ h g u hsol ψ hψ1 hψc
    hcollar
  have hbij := section3LocalChartMap_bijOn hn hε hr hc₁ hg a Q (ρ := 2) hball
  have hbulk : (∫ x in section3GapSet Set.univ a Q ε R h ξ (2 * r),
      (fderiv ℝ ψ x) (u.val.snd x)) =
      r ^ (n - 2) * ∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z)) :=
    section3NF_bulk_change hn hε hr hR hc₁ hc₂ hκ₁ hg a Q hball htwo _ hbij ψ ζ
      (fun z _ => (hψ1.differentiable one_ne_zero) _) hψζ u.val.snd
  have hGW : section3GapSet Set.univ a Q ε R h ξ (2 * r) ⊆
      (W : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hW]; exact section3_neumann_form_gap_subset a Q ε R h ξ _
  have hWG : (∫ x, (fderiv ℝ ψ x) (u.val.snd x)
      ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x in section3GapSet Set.univ a Q ε R h ξ (2 * r), (fderiv ℝ ψ x) (u.val.snd x) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero W.isOpen.measurableSet hGW
      fun x hx => ?_
    have hxW : x ∈ section3GapSet Set.univ a Q ε R h 0 R := by rw [← hW]; exact hx.1
    have hx2 : 2 * r ≤ ‖(Q (x - a)).fst - ξ‖ := by
      by_contra hlt
      rw [not_le] at hlt
      apply hx.2
      simp only [section3GapSet, Set.mem_ofPred_eq, Set.mem_univ, true_and, sub_zero] at hxW ⊢
      exact ⟨hxW.1, hxW.2.1, hxW.2.2.1, hlt⟩
    rw [hψ0 x hx2]
    rfl
  have hr2 : 0 < r ^ (n - 2) := pow_pos hr _
  have e1 : (∫ x, (fderiv ℝ ψ x) (u.val.snd x)
      ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (Section2.boundary_trace n hn W hb hl u x -
          g i (Q (x - a)).fst) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
            Measure (EuclideanSpace ℝ (Fin n))).restrict
              (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) = 0 :=
    hid
  have key : r ^ (n - 2) *
      ((∫ z in P, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z) +
          w z • section3NFDrift γ h Q ξ r z - section3NFFlux γ h g Q ξ r z)) -
        ∫ z in P, (inner ℝ (-section3NFDrift γ h Q ξ r z) (Dw z) +
          section3NFZeroth γ h Q ξ r z * w z - section3NFSource γ h g Q ξ r z) * ζ z) = 0 := by
    linear_combination e1 - hWG - hbulk - hF
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hr2.ne')

end PaperFormalization.Internal
