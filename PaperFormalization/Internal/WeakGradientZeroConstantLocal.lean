module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Topology.MetricSpace.Basic
import PaperFormalization.Internal.H1ConvolutionLeft
import PaperFormalization.Internal.H1InteriorCutoff
import PaperFormalization.Internal.CompactSmoothCutoff
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local rigidity for a zero weak gradient

A compact cutoff reduces the claim to whole-space convolution. Small smooth
convolutions have zero derivative on an interior ball, and their almost-everywhere
limit is constant there.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open Set Metric
open scoped Convolution ContDiff Topology
open ContinuousLinearMap
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- Almost-everywhere constants agree when their open domains overlap. -/
theorem eq_of_ae_eq_const_on_open_inter
    {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {a b : ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : (A ∩ B).Nonempty)
    (ha : u =ᵐ[volume.restrict A] fun _ => a)
    (hb : u =ᵐ[volume.restrict B] fun _ => b) : a = b := by
  rcases hAB with ⟨z, hzA, hzB⟩
  obtain ⟨rA, hrA, hballA⟩ := Metric.isOpen_iff.mp hA z hzA
  obtain ⟨rB, hrB, hballB⟩ := Metric.isOpen_iff.mp hB z hzB
  let r := min rA rB
  have hr : 0 < r := lt_min hrA hrB
  have hball : Metric.ball z r ⊆ A ∩ B := by
    intro w hw
    exact ⟨hballA (Metric.ball_subset_ball (min_le_left _ _) hw),
      hballB (Metric.ball_subset_ball (min_le_right _ _) hw)⟩
  have hDA : Metric.ball z r ⊆ A := by
    intro w hw
    exact (hball hw).1
  have hDB : Metric.ball z r ⊆ B := by
    intro w hw
    exact (hball hw).2
  have hpos : volume (Metric.ball z r) ≠ 0 :=
    (Metric.measure_ball_pos volume z hr).ne'
  have ha' : u =ᵐ[volume.restrict (Metric.ball z r)] fun _ => a :=
    ae_restrict_of_ae_restrict_of_subset hDA ha
  have hb' : u =ᵐ[volume.restrict (Metric.ball z r)] fun _ => b :=
    ae_restrict_of_ae_restrict_of_subset hDB hb
  have hab : (fun _ : EuclideanSpace ℝ (Fin d) => a) =ᵐ[
      volume.restrict (Metric.ball z r)] fun _ => b := ha'.symm.trans hb'
  obtain ⟨w, -, hw⟩ :=
    MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos hab
  exact hw

/-- On a sufficiently small ball inside an open domain, a function with zero
weak gradient is almost everywhere equal to a constant. -/
theorem exists_ae_eq_const_on_ball_of_has_weak_gradient_on_zero
    {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : has_weak_gradient_on Ω u (fun _ => 0))
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ Ω) :
    ∃ r c : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧
      u =ᵐ[volume.restrict (Metric.ball x r)] fun _ => c := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨δ, hδ, hballΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  let R : ℝ := δ / 2
  let r : ℝ := R / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrleR : r ≤ R := by dsimp [r]; linarith
  have hRltδ : R < δ := by dsimp [R]; linarith
  let K : Set E := Metric.closedBall x R
  have hKΩ : K ⊆ (Ω : Set E) :=
    (Metric.closedBall_subset_ball hRltδ).trans hballΩ
  obtain ⟨χ, hχ, hcχ, hsχ, hχone, -, hχgrad⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact
      (K := K) (U := Ω) (isCompact_closedBall x R) hKΩ
  have hχval (y : E) (hy : y ∈ K) : χ y = 1 := by
    have hnear : χ =ᶠ[𝓝 y] fun _ : E => (1 : ℝ) :=
      hχone.filter_mono (nhds_le_nhdsSet hy)
    exact hnear.eq_of_nhds
  let F : E → ℝ := fun y => χ y * u y
  let G : E → E := fun y => χ y • (0 : E) + u y • gradient χ y
  have hFG : has_weak_gradient_on (⊤ : TopologicalSpace.Opens E) F G := by
    simpa only [F, G, smul_zero, zero_add] using
      has_weak_gradient_on_univ_mul_contDiff_of_tsupport_subset hu hχ hcχ hsχ
  have hFli : LocallyIntegrable F volume := locallyIntegrableOn_univ.mp hFG.1
  let ρ : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨((n : ℝ) + 1)⁻¹, 2 * ((n : ℝ) + 1)⁻¹,
      inv_pos.2 (by positivity), by
        have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
        nlinarith⟩
  have hρout : Tendsto (fun n : ℕ => (ρ n).rOut) atTop (𝓝 0) := by
    simpa [ρ, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hratio (n : ℕ) : (ρ n).rOut ≤ 2 * (ρ n).rIn := by
    change 2 * ((n : ℝ) + 1)⁻¹ ≤ 2 * ((n : ℝ) + 1)⁻¹
    exact le_rfl
  have hconvAe : ∀ᵐ z ∂volume,
      Tendsto (fun n : ℕ =>
        ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] F) z) atTop (𝓝 (F z)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := volume) (φ := ρ) (l := atTop) (K := 2) hρout
      (Filter.Eventually.of_forall hratio) hFli
  let q : ℕ → E → ℝ := fun n z =>
    ∫ y, (ρ n).normed volume y * F (z - y) ∂volume
  have hqAe : ∀ᵐ z ∂volume,
      Tendsto (fun n : ℕ => q n z) atTop (𝓝 (F z)) := by
    filter_upwards [hconvAe] with z hz
    simpa only [convolution_def, lsmul_apply, smul_eq_mul, q] using hz
  have hsmall : ∀ᶠ n : ℕ in atTop, (ρ n).rOut < r := by
    simpa only [Set.mem_Iio] using hρout.eventually (Iio_mem_nhds hr)
  have hGzero (y : E) (hy : y ∈ K) : G y = 0 := by
    simp [G, hχgrad y hy]
  have hveczero (n : ℕ) (z : E) (hz : z ∈ Metric.ball x r)
      (hn : (ρ n).rOut < r) :
      (∫ y, (ρ n).normed volume y • G (z - y) ∂volume) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with y
    by_cases hyρ : (ρ n).normed volume y = 0
    · simp [hyρ]
    · have hySupport : y ∈ Function.support (fun w => (ρ n).normed volume w) :=
        Function.mem_support.mpr hyρ
      have hyBall : y ∈ Metric.ball (0 : E) (ρ n).rOut := by
        simpa only [ContDiffBump.support_normed_eq] using hySupport
      have hyDist : dist y 0 < r := (Metric.mem_ball.mp hyBall).trans hn
      have hzDist : dist z x < r := Metric.mem_ball.mp hz
      have htriangle : dist (z - y) x ≤ dist z x + dist y 0 := by
        calc
          dist (z - y) x = ‖(z - x) - y‖ := by
            rw [dist_eq_norm]
            congr 1; abel
          _ ≤ ‖z - x‖ + ‖y‖ := norm_sub_le _ _
          _ = dist z x + dist y 0 := by simp [dist_eq_norm]
      have hzy : z - y ∈ K := by
        apply Metric.mem_closedBall.mpr
        have hlt : dist (z - y) x < R := by
          calc
            dist (z - y) x ≤ dist z x + dist y 0 := htriangle
            _ < r + r := add_lt_add hzDist hyDist
            _ = R := by dsimp [r]; ring
        exact hlt.le
      simp [hGzero (z - y) hzy]
  have hqConst (n : ℕ) (hn : (ρ n).rOut < r) :
      ∀ z ∈ Metric.ball x r, q n z = q n x := by
    have hsmooth := contDiff_and_hasGradientAt_convolution_left hFG
      ((ρ n).contDiff_normed (μ := volume))
      ((ρ n).hasCompactSupport_normed (μ := volume))
    have hfd (z : E) (hz : z ∈ Metric.ball x r) : fderiv ℝ (q n) z = 0 := by
      have hgradAt := hsmooth.2 z
      rw [hasGradientAt_iff_hasFDerivAt] at hgradAt
      have hderiv := hgradAt.fderiv
      rw [hveczero n z hz hn] at hderiv
      simpa using hderiv
    intro z hz
    exact (convex_ball x r).is_const_of_fderivWithin_eq_zero
      (hsmooth.1.differentiable (by simp)).differentiableOn
      (fun y hy => by
        rw [fderivWithin_of_isOpen isOpen_ball hy]
        exact hfd y hy)
      hz (Metric.mem_ball_self hr)
  have hballPos : volume (Metric.ball x r) ≠ 0 :=
    (Metric.measure_ball_pos volume x hr).ne'
  have hqAeR : ∀ᵐ z ∂volume.restrict (Metric.ball x r),
      Tendsto (fun n : ℕ => q n z) atTop (𝓝 (F z)) :=
    hqAe.filter_mono ae_restrict_le
  have hmemR : ∀ᵐ z ∂volume.restrict (Metric.ball x r), z ∈ Metric.ball x r :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  obtain ⟨x₀, hx₀ball, hx₀conv⟩ :=
    MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hballPos hqAeR
  have hFconst : F =ᵐ[volume.restrict (Metric.ball x r)] fun _ => F x₀ := by
    filter_upwards [hqAeR, hmemR] with z hzconv hzball
    have hseq : (fun n : ℕ => q n z) =ᶠ[atTop] fun n => q n x₀ := by
      filter_upwards [hsmall] with n hn
      exact (hqConst n hn z hzball).trans (hqConst n hn x₀ hx₀ball).symm
    exact tendsto_nhds_unique hzconv (Filter.Tendsto.congr' hseq.symm hx₀conv)
  have huF : u =ᵐ[volume.restrict (Metric.ball x r)] F := by
    filter_upwards [hmemR] with z hz
    have hzK : z ∈ K := by
      apply Metric.mem_closedBall.mpr
      exact (Metric.mem_ball.mp hz).le.trans hrleR
    simp [F, hχval z hzK]
  refine ⟨r, F x₀, hr, ?_, huF.trans hFconst⟩
  intro z hz
  apply hKΩ
  apply Metric.mem_closedBall.mpr
  exact (Metric.mem_ball.mp hz).le.trans hrleR

end PaperFormalization.Internal
