module

public import PaperFormalization.Internal.Section5UHVerticalIdentity
public import PaperFormalization.Internal.Section5UHVerticalBulk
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

/-! Section 5 (Lemma 5.5), vertical derivative bound: the pointwise Robin identity on the faces. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- Bump averages of the face residual are `O(ρ^θ)`. -/
theorem section5_vd_face_bump (hn : 2 ≤ n) {ε R c₁ c₂ γ θ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hR : 0 < R)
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
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))))
    (hsnd : (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      gradient V)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (hvu : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))} (ht₀ : ‖t₀‖ < R / 2)
    (D₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {H ρ₁ : ℝ} (hH : 0 ≤ H) (hρ₁ : 0 < ρ₁)
    (hhol : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ‖(Q (x - a)).fst - t₀‖ < ρ₁ →
      ‖fderiv ℝ V x - D₀‖ ≤
        H * ‖x - (a + Q.symm (WithLp.toLp 2 (t₀, (if i = 0 then ε / 2 else -ε / 2) + h i t₀)))‖ ^ θ) :
    ∀ ρ, 0 < ρ → ρ < min ρ₁ ((R / 2 - ‖t₀‖) / 2) → ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      Integrable φ ∧ Integrable (fun t => φ t * (fun t => D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t))) t) ∧ (∀ t, 0 ≤ φ t) ∧
      (∀ t, φ t ≠ 0 → dist t t₀ < ρ) ∧ 0 < ∫ t, φ t ∧
      |∫ t, φ t * (fun t => D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t))) t| ≤ (H * (1 + c₂) ^ θ * (1 + c₂)) * ρ ^ θ * ∫ t, φ t := by
  have hcf := section5_vd_face_c_facts Q (h i) D₀
  obtain ⟨hcQ, hβ, hbτ⟩ := hcf
  have hΦc := section5_vd_face_Phi_cont hε hR hc₁ hgeom hW hgc hv i D₀ (γ := γ)
  have hc : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D₀ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D₀ := rfl
  intro ρ hρ hρlt
  have hρρ₁ : ρ < ρ₁ := lt_of_lt_of_le hρlt (min_le_left _ _)
  have hρball : ‖t₀‖ + 2 * ρ < R / 2 := by
    have := lt_of_lt_of_le hρlt (min_le_right _ _); linarith
  let f : ContDiffBump t₀ := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  let fh : ContDiffBump t₀ := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  have hcb : ∀ r, r ≤ 2 * ρ → Metric.closedBall t₀ r ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) := by
    intro r hr t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le t t₀
    linarith
  have hφs : tsupport (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) ⊆ Metric.ball 0 (R / 2) := by
    rw [f.tsupport_eq]; exact hcb ρ (by linarith)
  have hφhs : tsupport (fh : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) ⊆ Metric.ball 0 (R / 2) := by
    rw [fh.tsupport_eq]; exact hcb (2 * ρ) le_rfl
  have hφc : ContDiff ℝ 1 (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) := f.contDiff
  have hφhc : ContDiff ℝ 1 (fh : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) := fh.contDiff
  have hφi : Integrable (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hφhi : Integrable (fh : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) :=
    fh.continuous.integrable_of_hasCompactSupport fh.hasCompactSupport
  have hm : 0 < ∫ t, f t := f.integral_pos
  have hφΦi : Integrable (fun t => f t * (fun t => D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t))) t) :=
    (section5_vd_continuous_mul_of_tsupport' Metric.isOpen_ball f.continuous hφs hΦc).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  obtain ⟨Dφ, hDφ⟩ := (f.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hφc.continuous_fderiv one_ne_zero)
  have hDφ0 : 0 ≤ Dφ := (norm_nonneg _).trans (hDφ t₀)
  refine ⟨f, hφi, hφΦi, fun t => f.nonneg, fun t ht => ?_, hm, ?_⟩
  · have : t ∈ Function.support (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) := ht
    rw [f.support_eq] at this
    exact this
  have hδbound : ∀ δ, 0 < δ → δ < ε / 4 →
      |∫ t, f t * (fun t => D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t))) t| ≤ H * (2 * δ + (1 + c₂) * ρ) ^ θ *
        (2 * δ * (Dφ * ∫ t, fh t) + (1 + c₂) * ∫ t, f t) := by
    intro δ hδ hδε
    have hid := section5_vd_face_identity hn hε hR hc₁ hc₂ hγ hgeom hW hgc hrob hsnd hv hvu i D₀ hcQ hβ hbτ
      hφc f.tsupport_eq.le hρ hρball hδ hδε
    have hbd := section5_vd_face_bulk hθ hε hR hc₁ hc₂ hgeom hb hW i ht₀ D₀ hH hhol hc hφc f.tsupport_eq.le
      (fun t => f.nonneg) hφhc fh.tsupport_eq.le (fun t => fh.nonneg)
      (fun t ht => fh.one_of_mem_closedBall ht) hρ hρρ₁ hρball hDφ hδ hδε
    have hςabs' : |(if i = 0 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    show |∫ t, f t * (fun t => D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t))) t| ≤ _
    rw [show (∫ t, f t * (fun t => D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t))) t) = _ from hid, abs_mul, abs_neg, hςabs', one_mul, ← Real.norm_eq_abs]
    exact hbd
  have hlim := section5_vd_le_of_forall_delta (by positivity : 0 < (1 + c₂) * ρ) (by positivity : 0 < ε / 4)
    hδbound
  calc |∫ t, f t * (fun t => D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t))) t| ≤ H * ((1 + c₂) * ρ) ^ θ * ((1 + c₂) * ∫ t, f t) := hlim
    _ = (H * (1 + c₂) ^ θ * (1 + c₂)) * ρ ^ θ * ∫ t, f t := by
      rw [Real.mul_rpow (by positivity) hρ.le]; ring

/-- The pointwise Robin identity at a face point, from the weak Robin identity, Green's identity
for constant fields, and the Hölder continuity of the gradient up to the face. -/
theorem section5_vd_face_zero (hn : 2 ≤ n) {ε R c₁ c₂ γ θ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hR : 0 < R)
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
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))))
    (hsnd : (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      gradient V)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (hvu : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))} (ht₀ : ‖t₀‖ < R / 2)
    (D₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {H ρ₁ : ℝ} (hH : 0 ≤ H) (hρ₁ : 0 < ρ₁)
    (hhol : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ‖(Q (x - a)).fst - t₀‖ < ρ₁ →
      ‖fderiv ℝ V x - D₀‖ ≤
        H * ‖x - (a + Q.symm (WithLp.toLp 2 (t₀, (if i = 0 then ε / 2 else -ε / 2) + h i t₀)))‖ ^ θ) :
    D₀ (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) -
        Q.symm (WithLp.toLp 2 (gradient (h i) t₀, (0 : ℝ)))) +
      (if i = 0 then (1 : ℝ) else -1) *
        (γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h i) t₀‖ ^ 2) *
          (v (a + Q.symm (WithLp.toLp 2 (t₀, (if i = 0 then ε / 2 else -ε / 2) + h i t₀))) - g i t₀)) = 0 := by
  have ht₀R : t₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) := mem_ball_zero_iff.mpr ht₀
  have hΦc := section5_vd_face_Phi_cont hε hR hc₁ hgeom hW hgc hv i D₀ (γ := γ)
  exact section5_vd_zero_of_bump_bounds (hΦc.continuousAt (Metric.isOpen_ball.mem_nhds ht₀R)) hθ
    (lt_min hρ₁ (by linarith))
    (section5_vd_face_bump hn hθ hε hR hc₁ hc₂ hγ hgeom hW hgc hrob hV hsnd hv hvu i ht₀ D₀ hH hρ₁ hhol)

end PaperFormalization.Internal
