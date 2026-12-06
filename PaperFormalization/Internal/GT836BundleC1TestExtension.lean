module

public import PaperFormalization.Internal.GT836BundleStatements
import PaperFormalization.Internal.H1ConvolutionLeft
import PaperFormalization.Internal.SmoothH1
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Extension of conormal tests from smooth to `C¹` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Function
open scoped NNReal ENNReal ContDiff Topology Convolution

namespace PaperFormalization.Internal.GT836Bundle

/-- bump sequence -/
noncomputable def mollBump (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (k : ℕ) : ContDiffBump (0 : E n) where
  rIn := δ / (2 * (k + 2))
  rOut := δ / (k + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0:ℝ) < k + 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) this]; nlinarith

theorem mollBump_rOut_le (δ : ℝ) (hδ : 0 < δ) (n k : ℕ) : (mollBump δ hδ n k).rOut ≤ δ := by
  show δ / ((k : ℝ) + 2) ≤ δ
  have : (1:ℝ) ≤ k + 2 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  exact div_le_self hδ.le this

theorem mollBump_tendsto (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    Tendsto (fun k => (mollBump δ hδ n k).rOut) atTop (𝓝 0) := by
  show Tendsto (fun k : ℕ => δ / ((k : ℝ) + 2)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem norm_mollify_le {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ContDiffBump (0 : E n)) (h : E n → F) (C : ℝ) (hC : ∀ z, ‖h z‖ ≤ C) (x : E n) :
    ‖∫ y, φ.normed volume y • h (x - y) ∂volume‖ ≤ C := by
  calc ‖∫ y, φ.normed volume y • h (x - y) ∂volume‖
      ≤ ∫ y, φ.normed volume y * C ∂volume :=
        norm_integral_le_of_norm_le (φ.integrable_normed.mul_const C)
          (Eventually.of_forall fun y => by
            rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
            exact mul_le_mul_of_nonneg_left (hC _) (φ.nonneg_normed y))
    _ = C := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem gt836_c1_test_extension : gt836_c1_test_extension_statement := by
  intro n W O G q μ hG hq htest ψ hψ1 hψc hψO
  set S := tsupport ψ with hSdef
  have hSc : IsCompact S := hψc
  obtain ⟨δ, hδ, hKO⟩ := hSc.exists_cthickening_subset_open O.isOpen hψO
  set K := Metric.cthickening δ S with hKdef
  have hKc : IsCompact K := hSc.cthickening
  have hKcl : IsClosed K := Metric.isClosed_cthickening
  let ρ : ℕ → E n → ℝ := fun k => (mollBump δ hδ n k).normed volume
  have hρs : ∀ k, ContDiff ℝ ∞ (ρ k) := fun k => (mollBump δ hδ n k).contDiff_normed
  have hρc : ∀ k, HasCompactSupport (ρ k) := fun k => (mollBump δ hδ n k).hasCompactSupport_normed
  have hρsupp : ∀ k y, ρ k y ≠ 0 → ‖y‖ < δ := by
    intro k y hy
    have : y ∈ Function.support (ρ k) := hy
    rw [(mollBump δ hδ n k).support_normed_eq, Metric.mem_ball, dist_zero_right] at this
    exact this.trans_le (mollBump_rOut_le δ hδ n k)
  have hweak := has_weak_gradient_on_gradient_of_contDiff (⊤ : TopologicalSpace.Opens (E n)) hψ1
  have hgc : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hψ1.continuous_fderiv one_ne_zero)
  have hgcs : HasCompactSupport (gradient ψ) :=
    (hψc.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ (E n)).symm)
  obtain ⟨Cψ, hCψ⟩ := hψ1.continuous.bounded_above_of_compact_support hψc
  obtain ⟨Cg, hCg⟩ := hgc.bounded_above_of_compact_support hgcs
  let ψk : ℕ → E n → ℝ := fun k x => ∫ y, ρ k y * ψ (x - y) ∂volume
  have hmol := fun k => contDiff_and_hasGradientAt_convolution_left hweak (hρs k) (hρc k)
  have hzero : ∀ k, ∀ x ∉ K, ∀ y, ρ k y ≠ 0 → x - y ∉ S := by
    intro k x hx y hy hxy
    apply hx
    refine Metric.mem_cthickening_of_dist_le x (x - y) δ S hxy ?_
    rw [dist_eq_norm, sub_sub_cancel]
    exact (hρsupp k y hy).le
  have hψout : ∀ z ∉ S, ψ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hgout : ∀ z ∉ S, gradient ψ z = 0 := by
    intro z hz
    have h0 : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
    simp [gradient, h0.fderiv_eq]
  have hψk_out : ∀ k, ∀ x ∉ K, ψk k x = 0 := by
    intro k x hx
    have : (fun y => ρ k y * ψ (x - y)) = fun _ => 0 := by
      funext y
      by_cases h : ρ k y = 0
      · simp [h]
      · simp [hψout _ (hzero k x hx y h)]
    simp only [ψk, this, integral_zero]
  let gk : ℕ → E n → E n := fun k x => ∫ y, ρ k y • gradient ψ (x - y) ∂volume
  have hgk_out : ∀ k, ∀ x ∉ K, gk k x = 0 := by
    intro k x hx
    have : (fun y => ρ k y • gradient ψ (x - y)) = fun _ => 0 := by
      funext y
      by_cases h : ρ k y = 0
      · simp [h]
      · simp [hgout _ (hzero k x hx y h)]
    simp only [gk, this, integral_zero]
  have hgrad_eq : ∀ k x, gradient (ψk k) x = gk k x := fun k x => ((hmol k).2 x).gradient
  have hgk_cont : ∀ k, Continuous (gradient (ψk k)) := fun k =>
    (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
      (((hmol k).1.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hψk_cont : ∀ k, Continuous (ψk k) := fun k => (hmol k).1.continuous
  have hkey : ∀ k, ∫ x, inner ℝ (G x) (gradient (ψk k) x) ∂volume.restrict (W : Set (E n)) =
      ∫ x, q x * ψk k x ∂μ := by
    intro k
    refine htest (ψk k) (hmol k).1 (HasCompactSupport.intro hKc (hψk_out k)) ?_
    refine (closure_minimal ?_ hKcl).trans hKO
    intro x hx
    by_contra h
    exact hx (hψk_out k x h)
  have hgtend : ∀ x, Tendsto (fun k => gradient (ψk k) x) atTop (𝓝 (gradient ψ x)) := by
    intro x
    have := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (φ := fun k => mollBump δ hδ n k) (l := atTop) (mollBump_tendsto δ hδ n) hgc x
    simpa [hgrad_eq, gk, ρ, convolution_def] using this
  have hψtend : ∀ x, Tendsto (fun k => ψk k x) atTop (𝓝 (ψ x)) := by
    intro x
    have := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (φ := fun k => mollBump δ hδ n k) (l := atTop) (mollBump_tendsto δ hδ n)
      hψ1.continuous x
    simpa [ψk, ρ, convolution_def] using this
  have hgbound : ∀ k x, ‖gradient (ψk k) x‖ ≤ Cg := by
    intro k x
    rw [hgrad_eq]
    exact norm_mollify_le (mollBump δ hδ n k) (gradient ψ) Cg hCg x
  have hψbound : ∀ k x, ‖ψk k x‖ ≤ Cψ := by
    intro k x
    simpa [ψk, ρ, smul_eq_mul] using
      norm_mollify_le (mollBump δ hδ n k) ψ Cψ hCψ x
  let ν1 : Measure (E n) := (volume.restrict (W : Set (E n))).restrict K
  let ν2 : Measure (E n) := μ.restrict K
  haveI : IsFiniteMeasure ν1 := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (Measure.le_iff'.1 Measure.restrict_le_self K) hKc.measure_lt_top⟩
  have hG1 : MemLp G 2 ν1 := hG.restrict K
  have hlimW : Tendsto (fun k => ∫ x, inner ℝ (G x) (gradient (ψk k) x) ∂ν1) atTop
      (𝓝 (∫ x, inner ℝ (G x) (gradient ψ x) ∂ν1)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖G x‖ * Cg) (fun k => ?_) ?_
      (fun k => ?_) ?_
    · exact hG1.aestronglyMeasurable.inner (hgk_cont k).aestronglyMeasurable
    · exact (hG1.integrable one_le_two).norm.mul_const Cg
    · exact Eventually.of_forall fun x =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hgbound k x) (norm_nonneg _))
    · exact Eventually.of_forall fun x => tendsto_const_nhds.inner (hgtend x)
  have hlimH : Tendsto (fun k => ∫ x, q x * ψk k x ∂ν2) atTop (𝓝 (∫ x, q x * ψ x ∂ν2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖q x‖ * Cψ) (fun k => ?_) ?_
      (fun k => ?_) ?_
    · exact (hq K hKc hKO).2.aestronglyMeasurable.mul
        (hψk_cont k).aestronglyMeasurable
    · exact (hq K hKc hKO).2.norm.mul_const Cψ
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hψbound k x) (norm_nonneg _)
    · exact Eventually.of_forall fun x => (hψtend x).const_mul (q x)
  have hk : ∀ k, ∫ x, inner ℝ (G x) (gradient (ψk k) x) ∂ν1 = ∫ x, q x * ψk k x ∂ν2 := by
    intro k
    have e1 : ∫ x, inner ℝ (G x) (gradient (ψk k) x) ∂ν1 =
        ∫ x, inner ℝ (G x) (gradient (ψk k) x) ∂volume.restrict (W : Set (E n)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hgrad_eq, hgk_out k x hx]; simp
    have e2 : ∫ x, q x * ψk k x ∂ν2 = ∫ x, q x * ψk k x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hψk_out k x hx]; simp
    rw [e1, e2]; exact hkey k
  have e1 : ∫ x, inner ℝ (G x) (gradient ψ x) ∂ν1 =
      ∫ x, inner ℝ (G x) (gradient ψ x) ∂volume.restrict (W : Set (E n)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hgout x fun h => hx (Metric.self_subset_cthickening _ h)]; simp
  have e2 : ∫ x, q x * ψ x ∂ν2 = ∫ x, q x * ψ x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hψout x fun h => hx (Metric.self_subset_cthickening _ h)]; simp
  rw [← e1, ← e2]
  simp_rw [hk] at hlimW
  exact tendsto_nhds_unique hlimW hlimH

end PaperFormalization.Internal.GT836Bundle
