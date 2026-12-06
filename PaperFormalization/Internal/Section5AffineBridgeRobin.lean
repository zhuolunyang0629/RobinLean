module

public import PaperFormalization.Internal.Section5AffineBridgeRobinBase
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

/-!
# The local Robin relation after subtracting an affine function
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval
open PaperFormalization
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

section Robin

theorem section5AffineBridge_robin_int {n : ℕ} (hn : 2 ≤ n) {ε γ R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 < R) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (hu : section3_is_local_robin_solution n hn W hb hl a Q ε R γ (fun i => (h i).val) g u)
    (T : ↥(Sobolev.h1_subspace W) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))))
    (hT : T = Section2.boundary_trace n hn W hb hl)
    (A bn : ℝ) (b : EuclideanSpace ℝ (Fin (n - 1))) (w : ↥(Sobolev.h1_subspace W))
    (hw_snd : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => u.val.snd x - Q.symm (WithLp.toLp 2 (b, bn)))
    (hw_trace : (T w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
        fun x => T u x - (A + inner ℝ (Q.symm (WithLp.toLp 2 (b, bn))) (x - a)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψw : ∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0) :
    Integrable (fun x => (fderiv ℝ ψ x) (w.val.snd x))
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) ∧
      ∀ i : Fin 2, Integrable
        (fun x => (T w x - ((fun i t => g i t - A - inner ℝ b t -
          bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
          γ * section5AffineBridgeNormal b bn (fun i => (h i).val) i t) i (Q (x - a)).fst)) * ψ x)
        ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R (fun i => (h i).val) i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := by
  have hX := (section5AffineBridge_robin_unfold hn a Q W hb hl T hT _ g u).mp hu ψ hψ hψw
  have hI := hX.1
  have hF := hX.2.1
  have hE := hX.2.2
  have hcint := section5AffineBridge_dpsi_integrable W hb hψ (Q.symm (WithLp.toLp 2 (b, bn)))
  have hY := fun i => section5AffineBridge_normal_integrable (ε := ε) h hgeom a Q W hb hl hψ.continuous b bn i
  have hae := fun i => section5AffineBridge_face_ae (ε := ε) (γ := γ) h hgeom a Q (W : Set (EuclideanSpace ℝ (Fin n))) g A bn
    b i ψ _ _ hw_trace
  have hfc := fun i : Fin 2 => section5AffineBridge_face_combine γ _ _ _ (hF i) (hY i) (hae i)
  have hsnd := section5AffineBridge_snd_integrable (W : Set (EuclideanSpace ℝ (Fin n))) ψ _ _ _ hI hcint hw_snd
  exact ⟨hsnd.1, fun i => (hfc i).1⟩

theorem section5AffineBridge_robin_eq {n : ℕ} (hn : 2 ≤ n) {ε γ R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 < R) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (hu : section3_is_local_robin_solution n hn W hb hl a Q ε R γ (fun i => (h i).val) g u)
    (T : ↥(Sobolev.h1_subspace W) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))))
    (hT : T = Section2.boundary_trace n hn W hb hl)
    (A bn : ℝ) (b : EuclideanSpace ℝ (Fin (n - 1))) (w : ↥(Sobolev.h1_subspace W))
    (hw_snd : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => u.val.snd x - Q.symm (WithLp.toLp 2 (b, bn)))
    (hw_trace : (T w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
        fun x => T u x - (A + inner ℝ (Q.symm (WithLp.toLp 2 (b, bn))) (x - a)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψw : ∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0) :
    (∫ x, (fderiv ℝ ψ x) (w.val.snd x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (T w x - ((fun i t => g i t - A - inner ℝ b t -
          bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
          γ * section5AffineBridgeNormal b bn (fun i => (h i).val) i t) i (Q (x - a)).fst)) * ψ x
        ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R (fun i => (h i).val) i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) = 0 := by
  have hX := (section5AffineBridge_robin_unfold hn a Q W hb hl T hT _ g u).mp hu ψ hψ hψw
  have hI := hX.1
  have hF := hX.2.1
  have hE := hX.2.2
  have hcint := section5AffineBridge_dpsi_integrable W hb hψ (Q.symm (WithLp.toLp 2 (b, bn)))
  have hY := fun i => section5AffineBridge_normal_integrable (ε := ε) h hgeom a Q W hb hl hψ.continuous b bn i
  have hae := fun i => section5AffineBridge_face_ae (ε := ε) (γ := γ) h hgeom a Q (W : Set (EuclideanSpace ℝ (Fin n))) g A bn
    b i ψ _ _ hw_trace
  have hfc := fun i : Fin 2 => section5AffineBridge_face_combine γ _ _ _ (hF i) (hY i) (hae i)
  have hsnd := section5AffineBridge_snd_integrable (W : Set (EuclideanSpace ℝ (Fin n))) ψ _ _ _ hI hcint hw_snd
  have hgf := section5AffineBridge_green_faces hε hR hc₁ h hgeom a Q (W : Set (EuclideanSpace ℝ (Fin n))) hW
    (hψ.of_le (by simp)) hψw b bn
  rw [Fin.sum_univ_two] at hE ⊢
  rw [hsnd.2]
  exact section5AffineBridge_final_algebra γ hγ.ne' _ _ _ _ _ _ _ _ _ _ hE (hfc 0).2 (hfc 1).2
    rfl rfl hgf

/-- The local Robin relation for `w = u - ℓ` with the corrected face data, given the weak gradient
and trace of `w`. -/
theorem section5AffineBridge_robin {n : ℕ} (hn : 2 ≤ n) {ε γ R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 < R) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (hu : section3_is_local_robin_solution n hn W hb hl a Q ε R γ (fun i => (h i).val) g u)
    (T : ↥(Sobolev.h1_subspace W) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))))
    (hT : T = Section2.boundary_trace n hn W hb hl)
    (A bn : ℝ) (b : EuclideanSpace ℝ (Fin (n - 1))) (w : ↥(Sobolev.h1_subspace W))
    (hw_snd : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => u.val.snd x - Q.symm (WithLp.toLp 2 (b, bn)))
    (hw_trace : (T w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
        fun x => T u x - (A + inner ℝ (Q.symm (WithLp.toLp 2 (b, bn))) (x - a))) :
    section3_is_local_robin_solution n hn W hb hl a Q ε R γ (fun i => (h i).val)
      (fun i t => g i t - A - inner ℝ b t -
        bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
        γ * section5AffineBridgeNormal b bn (fun i => (h i).val) i t) w := by
  refine (section5AffineBridge_robin_unfold hn a Q W hb hl T hT _ _ w).mpr fun ψ hψ hψw => ?_
  have hint := section5AffineBridge_robin_int hn hε hγ hR hc₁ h hgeom a Q W hb hl hW g u hu T hT A bn b
    w hw_snd hw_trace ψ hψ hψw
  exact ⟨hint.1, hint.2, section5AffineBridge_robin_eq hn hε hγ hR hc₁ h hgeom a Q W hb hl hW g u hu T hT
    A bn b w hw_snd hw_trace ψ hψ hψw⟩

end Robin

end PaperFormalization.Internal
