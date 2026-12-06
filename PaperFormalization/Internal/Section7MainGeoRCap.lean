module

public import PaperFormalization.Frozen.Section4C2HolderNorm
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.HolderNorm

/-! # The ball-regularity statement: the spherical cap has finite `C^{2,σ}` norm

The lower cap `y ↦ ρ − √(ρ² − ‖y‖²)` is `C³` on `B(0, ρ)`. A function that is `C³` on `B(0, ρ)` has finite ruled
`C^{2,σ}` norm (`section4C2HolderNorm`, `σ ≤ 1`) on every smaller ball `B(0, R₀)`, `R₀ < ρ`, for every graph datum
agreeing with it on `B(0, R₀)`: its first three derivatives are continuous, hence bounded, on the compact
`closedBall 0 R₀ ⊆ B(0, ρ)`, and its second derivative is `C¹`, hence Lipschitz there, hence `σ`-Hölder on the bounded
ball. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- The lower spherical cap `ρ − √(ρ² − ‖y‖²)` is `C³` on `B(0, ρ)`. -/
theorem section7_geoR_cap_contDiffOn {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffOn ℝ 3 (fun y : EuclideanSpace ℝ (Fin d) => ρ - Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2))
      (Metric.ball 0 ρ) := by
  apply contDiffOn_const.sub
  refine (contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).sqrt ?_
  intro y hy
  rw [mem_ball_zero_iff] at hy
  have h0 : 0 ≤ ‖y‖ := norm_nonneg y
  exact (show (0 : ℝ) < ρ ^ 2 - ‖y‖ ^ 2 by nlinarith).ne'

/-- A function continuous on a compact set has finite pointwise supremum norm on every subset. -/
theorem section7_geoR_supNorm_lt_top {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {S K : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → F}
    (hK : IsCompact K) (hg : ContinuousOn g K) (hSK : S ⊆ K) :
    Section3.section3SupNorm S g < ⊤ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  unfold Section3.section3SupNorm
  exact lt_of_le_of_lt (iSup_le fun x => ENNReal.ofReal_le_ofReal (hC x (hSK x.2)))
    ENNReal.ofReal_lt_top

/-- A function that is `C¹` on `B(0, ρ)` is `σ`-Hölder (`σ ≤ 1`) on every smaller ball. -/
theorem section7_geoR_memHolder_of_contDiffOn {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ρ R : ℝ} (hRρ : R < ρ) {σ : ℝ≥0} (hσ : σ ≤ 1)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : ContDiffOn ℝ 1 g (Metric.ball 0 ρ)) :
    MemHolder σ (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => g y) := by
  obtain ⟨K, hK⟩ := (hg.mono (Metric.closedBall_subset_ball hRρ)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  have hK' := lipschitzOnWith_iff_restrict.mp
    (hK.mono (s := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) Metric.ball_subset_closedBall)
  have : BoundedSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    boundedSpace_val_set_iff.2 Metric.isBounded_ball
  exact MemHolder.of_le ⟨K, holderWith_one.mpr hK'⟩ hσ

/-- Derivatives of a function agreeing with `f` on an open ball agree with those of `f` there. -/
theorem section7_geoR_fderiv_congr {d : ℕ} {R : ℝ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, g y = f y) :
    (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, fderiv ℝ g y = fderiv ℝ f y) ∧
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        fderiv ℝ (fderiv ℝ g) y = fderiv ℝ (fderiv ℝ f) y := by
  have h1 : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, fderiv ℝ g y = fderiv ℝ f y :=
    fun y hy => Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hfg)
  exact ⟨h1, fun y hy => Filter.EventuallyEq.fderiv_eq
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) h1)⟩

/-- A graph datum agreeing on `B(0, R₀)` with a function that is `C³` on `B(0, ρ)`, `R₀ < ρ`, has finite
`C^{2,σ}` norm for `σ ≤ 1`. -/
theorem section7_geoR_c2HolderNorm_lt_top {d : ℕ} {ρ R₀ : ℝ} (hR₀ρ : R₀ < ρ) {σ : ℝ≥0}
    (hσ : σ ≤ 1) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 3 f (Metric.ball 0 ρ))
    (q : Section4.section4C2Graph d R₀)
    (hq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀, q.val y = f y) :
    Section4.section4C2HolderNorm σ q < ⊤ := by
  obtain ⟨hD1, hD2⟩ := section7_geoR_fderiv_congr hq
  have hf1 : ContDiffOn ℝ 2 (fun y => fderiv ℝ f y) (Metric.ball 0 ρ) :=
    hf.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hf2 : ContDiffOn ℝ 1 (fun y => fderiv ℝ (fun y => fderiv ℝ f y) y) (Metric.ball 0 ρ) :=
    hf1.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ ⊆ Metric.ball 0 ρ :=
    Metric.closedBall_subset_ball hR₀ρ
  have hS : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ ⊆ Metric.closedBall 0 R₀ :=
    Metric.ball_subset_closedBall
  have e0 : Section3.section3SupNorm (Metric.ball 0 R₀) q.val =
      Section3.section3SupNorm (Metric.ball 0 R₀) f := by
    unfold Section3.section3SupNorm
    exact iSup_congr fun x => by rw [hq x x.2]
  have e1 : Section3.section3SupNorm (Metric.ball 0 R₀) (fderiv ℝ q.val) =
      Section3.section3SupNorm (Metric.ball 0 R₀) (fderiv ℝ f) := by
    unfold Section3.section3SupNorm
    exact iSup_congr fun x => by rw [hD1 x x.2]
  have e2 : Section3.section3SupNorm (Metric.ball 0 R₀) (fderiv ℝ (fderiv ℝ q.val)) =
      Section3.section3SupNorm (Metric.ball 0 R₀) (fderiv ℝ (fderiv ℝ f)) := by
    unfold Section3.section3SupNorm
    exact iSup_congr fun x => by rw [hD2 x x.2]
  have e3 : Section3.section3HolderSeminorm σ (Metric.ball 0 R₀) (fderiv ℝ (fderiv ℝ q.val)) =
      Section3.section3HolderSeminorm σ (Metric.ball 0 R₀) (fderiv ℝ (fderiv ℝ f)) := by
    unfold Section3.section3HolderSeminorm
    congr 1
    funext x
    exact hD2 x x.2
  unfold Section4.section4C2HolderNorm
  rw [e0, e1, e2, e3]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact section7_geoR_supNorm_lt_top (isCompact_closedBall 0 R₀) (hf.continuousOn.mono hsub) hS
  · exact section7_geoR_supNorm_lt_top (isCompact_closedBall 0 R₀) (hf1.continuousOn.mono hsub) hS
  · exact section7_geoR_supNorm_lt_top (isCompact_closedBall 0 R₀) (hf2.continuousOn.mono hsub) hS
  · exact (section7_geoR_memHolder_of_contDiffOn hR₀ρ hσ hf2).eHolderNorm_lt_top

end PaperFormalization.Internal

end
