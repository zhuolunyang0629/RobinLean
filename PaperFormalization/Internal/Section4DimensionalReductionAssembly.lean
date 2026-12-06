module

public import PaperFormalization.Internal.Section4DimensionalReductionAssemblyIntegrability
public import PaperFormalization.Internal.Section4DimensionalReductionAssemblyG1
public import PaperFormalization.Internal.GapDomainBoundary
public import PaperFormalization.Internal.Section4FibreWeakAverage
public import PaperFormalization.Internal.Section4BoundsPointwiseF

import all PaperFormalization.Internal.Section4BoundsGeometry
import all PaperFormalization.Internal.Section4BoundsPointwiseF

set_option autoImplicit false
public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators
open PaperFormalization
open PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- The complete frozen dimensional reduction proposition, conditional precisely on
its three outstanding integrability inputs for the canonical anchor data. -/
theorem section4_dimensional_reduction_of_integrability
    (h1 : section4_integrability_i_statement)
    (h2 : section4_integrability_ii_statement)
    (h3 : section4_integrability_iii_statement) :
  ∀ (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) (_hγ : 0 < γ)
    (M : Fin 2 → ℝ), (∀ i, 0 ≤ M i) →
  ∃ C : ℝ, 0 < C ∧
  ∀ (R : ℝ) (_hR : 0 < R) (σ : ℝ≥0), 0 < σ → σ < 1 →
  ∀ (ε : ℝ) (_hε : 0 < ε) (μ c₁ c₂ : ℝ), 0 < μ →
  ∀ (_hc₁ : 0 < c₁), 0 < c₂ →
  ∀ (h : Fin 2 → section4C2Graph (n - 1) R),
  ∀ (_hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val)), (∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  ∀ (a : EuclideanSpace ℝ (Fin n)) (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)),
  ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W),
  ∃ _hW : (W : Set (EuclideanSpace ℝ (Fin n))) = Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R,
  ∀ (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W)),
  Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ
    (fun i => (h i).val) g u →
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + (h 0).val t - (h 1).val t
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => a + Q.symm (WithLp.toLp 2
    ((Q y).fst, -ε / 2 + (h 1).val (Q y).fst + δ (Q y).fst * ((Q y).snd + ε) / (2 * ε)))
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
  ∃ Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)), (Y : Set (EuclideanSpace ℝ (Fin n))) = {y | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε} ∧
  ∃ DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
  MemLp V 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
  MemLp DV 2 (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧ Sobolev.has_weak_gradient_on Y V DV ∧
  ∃ B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))), (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) = Metric.ball 0 R ∧
  ∃ (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (Db : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))),
  MemLp b 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
  MemLp Db 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧ Sobolev.has_weak_gradient_on B b Db ∧
  let v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => V (Q.symm (WithLp.toLp 2 (t, z)))
  let d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
  let p : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst
  let c : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t z =>
    (-2 * ε) • gradient (h 1).val t -
      (z + ε) • (gradient (h 0).val t - gradient (h 1).val t)
  let e : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => (h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2
  let s : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
  let T := Section2.boundary_trace n hn W hb hl
  let tr : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => T u
    (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
  ∃ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1))) (G₁ G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  MemLp F 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
  MemLp G₁ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
  LocallyIntegrableOn G₂ (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) volume ∧
  (∀ᵐ t ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1)))),
    IntegrableOn (v t) (Set.Ioo (-ε) ε) ∧
    IntegrableOn (p t) (Set.Ioo (-ε) ε) ∧
    IntegrableOn (fun z => |d t z|) (Set.Ioo (-ε) ε) ∧
    IntegrableOn (fun z => d t z • c t z) (Set.Ioo (-ε) ε) ∧
    b t = (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, v t z) ∧
    Db t = (2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, p t z) ∧
    F t = -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) - e t • Db t ∧
    G₁ t = γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t) ∧
    G₂ t = -γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t ∧
    ENNReal.ofReal ‖F t‖ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |d t z|)) +
       ENNReal.ofReal |e t| * ENNReal.ofReal ‖Db t‖) ∧
    ENNReal.ofReal |G₁ t| ≤ ENNReal.ofReal C *
      (ENNReal.ofReal ε * eLpNorm (d t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
       ENNReal.ofReal (‖t‖ ^ 2 * |b t|))) ∧
  (∀ ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) →
    Integrable (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
    Integrable (fun t => (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
    (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t)
       ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) +
    (∫ t, (2 * γ⁻¹ * b t + G₁ t + G₂ t) * ψ t
       ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) = 0) := by
  intro n hn γ hγ M hM
  refine ⟨section4BoundsConstant γ M, (section4_bounds_constant_facts γ M hγ hM).1,
    fun R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hNorm a Q => ?_⟩
  exact (section3_gap_domain_exists n hn R c₁ c₂ ε hR hc₁ hε a Q
    (fun i => (h i).val) hgeom).elim fun W hWdata => by
      let hb := hWdata.2.1
      let hl := hWdata.2.2
      have hW := hWdata.1
      refine ⟨W, hb, hl, hW, fun g u hu => ?_⟩
      intro δ X V
      let Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
        ⟨section4FlatteningAnchorY Q ε R, section4FlatteningY_isOpen Q⟩
      let DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun y => ContinuousLinearMap.adjoint (fderiv ℝ X y) (u.val.snd (X y))
      have hflat := section4_anchor_pullback_h1 hn hε hR hc₁ hc₂ h hgeom a Q W Y hW rfl u
      have hVm : MemLp V 2 (volume.restrict
          {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := hflat.1
      have hDVm : MemLp DV 2 (volume.restrict
          {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := hflat.2.1
      let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
        ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      let b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t =>
        (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (Q.symm (WithLp.toLp 2 (t, z)))
      let Db : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) := fun t =>
        (2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst
      have havg := memLp_fibreAverages_of_memLp Q hR hε V DV hVm hDVm
      have hwavg := has_weak_gradient_fibreAverage_of_memLp Q hR hε V DV hVm hDVm Y rfl hflat.2.2
      refine ⟨Y, rfl, DV, hflat.1, hflat.2.1, hflat.2.2, B, rfl, b, Db,
        havg.1, havg.2, hwavg, ?_⟩
      intro v d p c e s T tr
      let F := fun t => -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) - e t • Db t
      let G₁ := fun t => γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t)
      let G₂ := fun t => -γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t
      have hi := h1 n hn γ hγ M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hNorm a Q
        W hb hl hW g u hu
      have hii := h2 n hn γ hγ M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hNorm a Q
        W hb hl hW g u hu
      have hiii := h3 n hn γ hγ M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hNorm a Q
        W hb hl hW g u hu
      have htr := section4_trace_fibre_bounds hn hε hR hc₁ hc₂ h hgeom a Q W Y hb hl hW rfl u b
        (Filter.Eventually.of_forall fun _ => rfl)
      have hjet : ∀ i, (h i).val 0 = 0 ∧
          HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) 0 :=
        fun i => ⟨(hgeom.1 i).1, (hgeom.1 i).2.1⟩
      have hG₁ : MemLp G₁ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) :=
        section4_assembly_memLp_g1 γ σ M hM h hNorm hjet tr b htr.1 havg.1
      have hfib := ae_integrable_fibres_of_memLp Q hR hε V DV hVm hDVm
      refine ⟨F, G₁, G₂, hii, hG₁, hiii, ?_, ?_⟩
      · filter_upwards [hfib, hi, htr.2, ae_restrict_mem Metric.isOpen_ball.measurableSet]
          with t ht hi httr htB
        refine ⟨ht.1, ht.2, hi.1, hi.2, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · exact section4_f_pointwise_bound_conditional γ ε μ hγ hε σ M hM h hNorm hjet htB
            d Db F hi.1 hi.2 rfl
        · exact section4_g1_pointwise_bound_conditional γ ε hγ hε σ M hM h hNorm hjet htB
            tr b (eLpNorm (d t) ∞ (volume.restrict (Set.Ioo (-ε) ε)))
            (httr 0) (httr 1) G₁ rfl
      · exact section4_reduced_equation n hn γ hγ M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂
          h hgeom hNorm a Q W hb hl hW g u hu

end PaperFormalization.Internal

end
