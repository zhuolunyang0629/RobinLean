module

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

/-! Section 5 (Lemma 5.5), vertical derivative bound: weak harmonicity of a local Robin solution in the gap, identification of its weak
gradient, and limits of Hölder functions at boundary points. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- A function that is Hölder on `S ∩ U`, `U` a neighbourhood of `x ∈ closure S`, has a limit
along `𝓝[S] x`. -/
theorem section5_vd_exists_tendsto_of_holder {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    [CompleteSpace Y] {S U : Set X} {x : X} (hx : x ∈ closure S) (hU : U ∈ 𝓝 x) {f : X → Y}
    {H θ : ℝ} (hH : 0 ≤ H) (hθ : 0 < θ)
    (hf : ∀ y ∈ S, ∀ z ∈ S, y ∈ U → z ∈ U → ‖f y - f z‖ ≤ H * dist y z ^ θ) :
    ∃ l, Tendsto f (𝓝[S] x) (𝓝 l) := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun η hη => ?_⟩
  have ht : Tendsto (fun d : ℝ => H * d ^ θ) (𝓝 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).tendsto).const_mul H
    simpa [Real.zero_rpow hθ.ne'] using this
  obtain ⟨δ', hδ', hδ'b⟩ := Metric.tendsto_nhds_nhds.mp ht η hη
  obtain ⟨δU, hδU, hball⟩ := Metric.mem_nhds_iff.mp hU
  set δ := min δU (δ' / 2) with hδ
  have hδpos : 0 < δ := lt_min hδU (by linarith)
  refine ⟨f '' (S ∩ Metric.ball x δ), ?_, ?_⟩
  · rw [mem_map]
    refine mem_of_superset (inter_mem_nhdsWithin S (Metric.ball_mem_nhds x hδpos)) ?_
    intro y hy
    exact ⟨y, hy, rfl⟩
  · rintro _ ⟨y, ⟨hyS, hyb⟩, rfl⟩ _ ⟨z, ⟨hzS, hzb⟩, rfl⟩
    have hyU : y ∈ U := hball (Metric.ball_subset_ball (min_le_left _ _) hyb)
    have hzU : z ∈ U := hball (Metric.ball_subset_ball (min_le_left _ _) hzb)
    have hyz : dist y z < δ' := by
      have := dist_triangle_right y z x
      rw [Metric.mem_ball] at hyb hzb
      have : δ ≤ δ' / 2 := min_le_right _ _
      linarith
    have hb := hδ'b (x := dist y z) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]; exact hyz)
    rw [Real.dist_eq, sub_zero] at hb
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hf y hyS z hzS hyU hzU) (lt_of_abs_lt hb)

/-- The local Robin solution is weakly harmonic in the gap (C¹ tests). -/
theorem section5_vd_weak_harmonic {n : ℕ} (hn : 2 ≤ n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W} {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R γ : ℝ} {h g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {u : ↥(Sobolev.h1_subspace W)}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    (hrob : section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u) :
    ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) →
      ∫ x, fderiv ℝ ψ x (u.val.snd x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  intro ψ hψ hc hs
  have hT : Continuous fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst :=
    (WithLp.continuous_fst 2 _ _).comp (Q.continuous.comp (continuous_id.sub continuous_const))
  have hcollar : ∃ η : ℝ, 0 < η ∧
      ∀ x : EuclideanSpace ℝ (Fin n), R - η ≤ ‖(Q (x - a)).fst‖ → ψ x = 0 := by
    by_cases hne : (tsupport ψ).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hc.exists_isMaxOn hne hT.norm.continuousOn
      have hx₀R : ‖(Q (x₀ - a)).fst‖ < R := by
        have := hs hx₀
        rw [hW] at this
        exact this.2.1
      refine ⟨(R - ‖(Q (x₀ - a)).fst‖) / 2, by linarith, fun x hx => ?_⟩
      by_contra hψx
      have hxs : x ∈ tsupport ψ := subset_tsupport _ hψx
      have h2 : ‖(Q (x - a)).fst‖ ≤ ‖(Q (x₀ - a)).fst‖ := hmax hxs
      linarith
    · refine ⟨1, one_pos, fun x _ => ?_⟩
      by_contra hψx
      exact hne ⟨x, subset_tsupport _ hψx⟩
  obtain ⟨-, -, hid⟩ := section3_robin_c1_tests n hn W hb hl a Q ε R γ h g u hrob ψ hψ hc hcollar
  have hzero : ∀ x ∈ frontier (W : Set (EuclideanSpace ℝ (Fin n))), ψ x = 0 := by
    intro x hx
    have hxW : x ∉ (W : Set (EuclideanSpace ℝ (Fin n))) := by
      intro hxW
      have := W.isOpen.inter_frontier_eq
      exact (Set.eq_empty_iff_forall_notMem.mp this) x ⟨hxW, hx⟩
    exact image_eq_zero_of_notMem_tsupport fun h => hxW (hs h)
  have hface : ∀ i : Fin 2, ∫ x, (Section2.boundary_trace n hn W hb hl u x - g i (Q (x - a)).fst) * ψ x
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    intro i
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [hzero x hx.2, mul_zero]
  simp only [hface, mul_zero, Finset.sum_const_zero, add_zero] at hid
  exact hid

/-- The weak gradient of the local solution is the classical gradient of its `C¹` representative. -/
theorem section5_vd_snd_ae_eq_gradient {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (u : ↥(Sobolev.h1_subspace W)) {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))))
    (hVu : V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ)) :
    (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      gradient V := by
  have hu : Sobolev.has_weak_gradient_on W (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ)
      (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := u.property
  have h1 := has_weak_gradient_on_gradient_of_contDiffOn W hV
  have h2 : Sobolev.has_weak_gradient_on W (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) (gradient V) :=
    (has_weak_gradient_on_congr_ae hVu Filter.EventuallyEq.rfl).mp h1
  exact ae_eq_of_has_weak_gradient_on hu h2

end PaperFormalization.Internal
