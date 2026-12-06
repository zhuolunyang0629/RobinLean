module

public import PaperFormalization.Internal.Section5AffineBridgeFaces
public import PaperFormalization.Internal.Section5AffineBridgeGap
public import PaperFormalization.Internal.Section5AffineBridgeH1
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Internal.GraphAreaFaceIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ingredients for the Robin relation after subtracting an affine function
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval
open PaperFormalization
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

section Robin

theorem section5AffineBridge_inner_chart {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (b : EuclideanSpace ℝ (Fin (n - 1))) (bn : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (Q.symm (WithLp.toLp 2 (b, bn))) v =
      inner ℝ b (Q v).fst + bn * (Q v).snd := by
  rw [← Q.inner_map_map (Q.symm (WithLp.toLp 2 (b, bn))) v, Q.apply_symm_apply]
  simp [WithLp.prod_inner_apply, mul_comm]

/-- The frozen local Robin predicate, unfolded, for an abstract name `T` of the chosen trace. -/
theorem section5AffineBridge_robin_unfold {n : ℕ} (hn : 2 ≤ n) {ε γ R : ℝ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (T : ↥(Sobolev.h1_subspace W) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))))
    (hT : T = Section2.boundary_trace n hn W hb hl)
    (h g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W)) :
    section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u ↔
      ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ →
        (∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0) →
        Integrable (fun x => (fderiv ℝ ψ x) (u.val.snd x))
          (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) ∧
        (∀ i : Fin 2, Integrable
          (fun x => (T u x - g i (Q (x - a)).fst) * ψ x)
          ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))))) ∧
        (∫ x, (fderiv ℝ ψ x) (u.val.snd x)
          ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
        ∑ i : Fin 2, γ⁻¹ * ∫ x, (T u x - g i (Q (x - a)).fst) *
          ψ x ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) = 0 := by
  subst hT
  exact Iff.rfl

/-- Pointwise face identity: trace of `u - ℓ` against the corrected datum. -/
theorem section5AffineBridge_face_ae {n : ℕ} {ε γ R c₁ c₂ : ℝ}
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (A bn : ℝ)
    (b : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin 2) (ψ tw tu : EuclideanSpace ℝ (Fin n) → ℝ)
    (htr : tw =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier W)] fun x => tu x - (A + inner ℝ (Q.symm (WithLp.toLp 2 (b, bn))) (x - a))) :
    ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R (fun i => (h i).val) i ∩ frontier W),
      (tw x - (g i (Q (x - a)).fst - A - inner ℝ b (Q (x - a)).fst -
        bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val (Q (x - a)).fst) -
        γ * section5AffineBridgeNormal b bn (fun i => (h i).val) i (Q (x - a)).fst)) * ψ x =
      (tu x - g i (Q (x - a)).fst) * ψ x +
        γ * (section5AffineBridgeNormal b bn (fun i => (h i).val) i (Q (x - a)).fst * ψ x) := by
  have h1 := ae_restrict_of_ae_restrict_of_subset
    (Set.inter_subset_right : section3Graph a Q ε R (fun i => (h i).val) i ∩ frontier W ⊆
      frontier W) htr
  have h2 := ae_restrict_mem
    (μ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))))
    ((section5AffineBridge_graph_measurable (ε := ε) h hgeom a Q i).inter
      (isClosed_frontier (s := W)).measurableSet)
  filter_upwards [h1, h2] with x hx1 hx2
  have hsnd : (Q (x - a)).snd =
      (if i = 0 then ε / 2 else -ε / 2) + (h i).val (Q (x - a)).fst := hx2.1.2
  rw [hx1, section5AffineBridge_inner_chart Q b bn (x - a), hsnd]
  ring

/-- Value of the normal-weighted face integral. -/
theorem section5AffineBridge_face_value {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (b : EuclideanSpace ℝ (Fin (n - 1))) (bn : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin 2) :
    ∫ x, section5AffineBridgeNormal b bn (fun i => (h i).val) i (Q (x - a)).fst * ψ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R (fun i => (h i).val) i ∩ frontier W) =
      ∫ t in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (if i = 0 then bn - fderiv ℝ (h i).val t b else fderiv ℝ (h i).val t b - bn) *
          ψ (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t))) := by
  rw [integral_section4_faceMeasure a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i]
  refine setIntegral_congr_fun measurableSet_ball fun t ht => ?_
  simp only [add_sub_cancel_left, Q.apply_symm_apply, WithLp.toLp_fst]
  rw [mul_right_comm, section5AffineBridge_normal_mul_sqrt]

theorem section5AffineBridge_final_algebra (γ : ℝ) (hγ : γ ≠ 0)
    (Iu Gc Fu0 Fu1 Fw0 Fw1 Y0 Y1 G0 G1 : ℝ)
    (hE : Iu + (γ⁻¹ * Fu0 + γ⁻¹ * Fu1) = 0) (hFw0 : Fw0 = Fu0 + γ * Y0)
    (hFw1 : Fw1 = Fu1 + γ * Y1) (hY0 : Y0 = G0) (hY1 : Y1 = G1) (hGc : Gc = G0 + G1) :
    (Iu - Gc) + (γ⁻¹ * Fw0 + γ⁻¹ * Fw1) = 0 := by
  have e0 : ∀ F Y : ℝ, γ⁻¹ * (F + γ * Y) = γ⁻¹ * F + Y := fun F Y => by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul]
  rw [hFw0, hFw1, e0, e0, hY0, hY1, hGc]
  linarith

theorem section5AffineBridge_snd_integrable {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (U V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n))
    (hI : Integrable (fun x => fderiv ℝ ψ x (U x)) (volume.restrict W))
    (hc : Integrable (fun x => fderiv ℝ ψ x c) (volume.restrict W))
    (hV : V =ᵐ[volume.restrict W] fun x => U x - c) :
    Integrable (fun x => fderiv ℝ ψ x (V x)) (volume.restrict W) ∧
      ∫ x, fderiv ℝ ψ x (V x) ∂volume.restrict W =
        (∫ x, fderiv ℝ ψ x (U x) ∂volume.restrict W) -
          ∫ x, fderiv ℝ ψ x c ∂volume.restrict W := by
  have hae : (fun x => fderiv ℝ ψ x (V x)) =ᵐ[volume.restrict W]
      fun x => fderiv ℝ ψ x (U x) - fderiv ℝ ψ x c := by
    filter_upwards [hV] with x hx
    simp [hx]
  exact ⟨(hI.sub hc).congr hae.symm, by rw [integral_congr_ae hae, integral_sub hI hc]⟩

theorem section5AffineBridge_face_combine {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (γ : ℝ) (F₁ F₂ Fw : α → ℝ) (h₁ : Integrable F₁ μ) (h₂ : Integrable F₂ μ)
    (hae : ∀ᵐ x ∂μ, Fw x = F₁ x + γ * F₂ x) :
    Integrable Fw μ ∧ ∫ x, Fw x ∂μ = (∫ x, F₁ x ∂μ) + γ * ∫ x, F₂ x ∂μ := by
  have hae' : Fw =ᵐ[μ] fun x => F₁ x + γ * F₂ x := hae
  exact ⟨(h₁.add (h₂.const_mul γ)).congr hae'.symm, by
    rw [integral_congr_ae hae', integral_add h₁ (h₂.const_mul γ), integral_const_mul]⟩

theorem section5AffineBridge_dpsi_integrable {n : ℕ}
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x => fderiv ℝ ψ x c) (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hb
  have hWsub : (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedBall 0 r := fun x hx =>
    mem_closedBall_zero_iff.mpr (hr x hx)
  have hcont : Continuous (fun x => fderiv ℝ ψ x c) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set hWsub

theorem section5AffineBridge_green_faces {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψw : ∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0)
    (b : EuclideanSpace ℝ (Fin (n - 1))) (bn : ℝ) :
    ∫ x in W, fderiv ℝ ψ x (Q.symm (WithLp.toLp 2 (b, bn))) =
      (∫ x, section5AffineBridgeNormal b bn (fun i => (h i).val) 0 (Q (x - a)).fst * ψ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R (fun i => (h i).val) 0 ∩ frontier W)) +
      ∫ x, section5AffineBridgeNormal b bn (fun i => (h i).val) 1 (Q (x - a)).fst * ψ x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R (fun i => (h i).val) 1 ∩ frontier W) := by
  have hgreen := section5AffineBridge_green_gap hε hR hc₁ h hgeom a Q hψ hψw b bn
  rw [← hW] at hgreen
  rw [hgreen, section5AffineBridge_face_value hε hc₁ h hgeom a Q W hW b bn ψ 0,
    section5AffineBridge_face_value hε hc₁ h hgeom a Q W hW b bn ψ 1]
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp [h10]

end Robin

end PaperFormalization.Internal
