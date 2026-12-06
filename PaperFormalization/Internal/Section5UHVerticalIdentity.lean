module

public import PaperFormalization.Internal.Section5UHVerticalPhi
public import PaperFormalization.Internal.Section5UHVerticalLayerTest
public import PaperFormalization.Internal.Section5UHS3Global
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section3FirstEstimateData
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Coeff
public import PaperFormalization.Internal.WeakGradientCompSmooth
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Normed.Module.Connected
public import PaperFormalization.Frozen.Section3Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Cauchy
public import PaperFormalization.Internal.Section3RobinC1Tests
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5UHHarmonicMax
public import PaperFormalization.Internal.Section3AffineGeometry
public import Mathlib.Topology.ExtendFrom
public import PaperFormalization.Internal.Section5AffineBridgeGreen
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.GapDomainData
public import PaperFormalization.Internal.Section4FibreMeasure
public import PaperFormalization.Internal.Section5UHLocalTrace
public import PaperFormalization.Internal.Section3FaceIntegralC1
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperFormalization.Internal.Section5UHGapPathIncrement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! Section 5 (Lemma 5.5), vertical derivative bound: the boundary-layer identity (weak Robin identity minus Green's identity). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- Green's identity for the layer test function against the constant field `c`. -/
theorem section5_vd_face_green_c {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : W = section3GapSet Set.univ a Q ε R h 0 R)
    (i : Fin 2) (D₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {c : EuclideanSpace ℝ (Fin n)}
    (hcQ : Q.symm (WithLp.toLp 2 ((Q c).fst, (Q c).snd)) = c)
    (hβ : (Q c).snd = D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))))
    (hbτ : ∀ t, fderiv ℝ (h i) t (Q c).fst = D₀ (Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))))
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hφc : ContDiff ℝ 1 φ)
    (hφsR : tsupport φ ⊆ Metric.ball 0 R) {δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε / 4) :
    ∫ x in W, fderiv ℝ (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
            ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x c =
      (if i = 0 then (1 : ℝ) else -1) * (∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, (D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) - D₀ (Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ))))) * φ t) := by
  have hF0 : ∀ r ≤ -ε, section5VdLayer δ r = 0 := fun r hr => section5VdLayer_of_le hδ (by linarith)
  have h1 := section5_vd_green_face hε hR hc₁ h hgeom a Q i hφc hφsR (section5VdLayer_contDiff δ) hF0 (Q c).fst (Q c).snd
  rw [hcQ] at h1
  rw [hW]
  refine h1.trans ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun t _ => ?_
  rw [hβ, hbτ t, section5VdLayer_zero hδ, mul_one]

/-- Replacing the weak gradient by the classical one in the bulk pairing. -/
theorem section5_vd_face_grad_swap {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {u : ↥(Sobolev.h1_subspace W)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsnd : (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      gradient V)
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n)}
    (hint : IntegrableOn (fun x => fderiv ℝ Ψ x (u.val.snd x)) (W : Set (EuclideanSpace ℝ (Fin n))))
    (hDc : Integrable (fun x => fderiv ℝ Ψ x c)) :
    ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ Ψ x (gradient V x - c) =
      (∫ x, fderiv ℝ Ψ x (u.val.snd x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) -
        ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ Ψ x c := by
  have hae : (fun x => fderiv ℝ Ψ x (u.val.snd x)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      fun x => fderiv ℝ Ψ x (gradient V x) := by
    filter_upwards [hsnd] with x hx
    rw [hx]
  rw [integral_congr_ae hae, ← integral_sub (Integrable.congr hint hae) hDc.integrableOn]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_sub]

/-- The boundary-layer identity: the bump average of the face residual is the bulk pairing of the
layer test function with `∇V - c`. -/
theorem section5_vd_face_identity (hn : 2 ≤ n) {ε R c₁ c₂ γ : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ : 0 < γ)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    {g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R))
    {u : ↥(Sobolev.h1_subspace W)}
    (hrob : section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u)
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsnd : (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      gradient V)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (hvu : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))}
    (D₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {c : EuclideanSpace ℝ (Fin n)}
    (hcQ : Q.symm (WithLp.toLp 2 ((Q c).fst, (Q c).snd)) = c)
    (hβ : (Q c).snd = D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))))
    (hbτ : ∀ t, fderiv ℝ (h i) t (Q c).fst = D₀ (Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))))
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ : ℝ}
    (hφc : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ Metric.closedBall t₀ ρ)
    (hρ : 0 < ρ) (hρball : ‖t₀‖ + 2 * ρ < R / 2) {δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε / 4) :
    ∫ t, φ t * (D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t))) =
      -(if i = 0 then (1 : ℝ) else -1) *
        ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))),
          fderiv ℝ (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
            ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x
            (gradient V x - c) := by
  have hcb : Metric.closedBall t₀ ρ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le t t₀
    linarith
  have hφsR : tsupport φ ⊆ Metric.ball 0 R := hφs.trans hcb
  have hΨc := section5_vd_test_contDiff a Q (c := if i = 0 then ε / 2 else -ε / 2)
    (ς := if i = 0 then (1 : ℝ) else -1) (hgeom.1 i).2.2 hφc (section5VdLayer_contDiff δ) hφsR
  have hΨcs := section5_vd_layer_hasCompactSupport a Q hε hδ hgeom i hφsR
  have hDc : Integrable (fun x => fderiv ℝ (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
            ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x c) :=
    ((hΨc.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hΨcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L c) (by simp))
  obtain ⟨hint1, hid2⟩ := section5_vd_face_weak (γ := γ) hn hε hR hc₁ hgeom hW hrob hv hvu i hφc hφs hρ hρball hδ hδε
  have hGc := section5_vd_face_green_c hε hR hc₁ hgeom hW i D₀ hcQ hβ hbτ hφc hφsR hδ hδε
  have hΦint := section5_vd_face_Phi_integral hε hR hc₁ hgeom hW hgc hv i D₀ (γ := γ) hφc hφs hρ hρball
  have hsw := section5_vd_face_grad_swap hsnd hint1 hDc
  rw [hΦint, hsw, hGc]
  have hς2 : (if i = 0 then (1 : ℝ) else -1) * (if i = 0 then (1 : ℝ) else -1) = 1 := by
    split_ifs <;> norm_num
  linear_combination (if i = 0 then (1 : ℝ) else -1) * hid2 - (∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, (D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) - D₀ (Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ))))) * φ t) * hς2

end PaperFormalization.Internal
