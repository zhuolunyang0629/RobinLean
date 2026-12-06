module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimPrimitive
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimInterval
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimClassical
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimBootstrap
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimFlux
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Internal.Section5ReducedIdentityIntegrability
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Section 6: the classical first-order system of a one-dimensional homogeneous reduced solution

The proof of `section5_a01_dim_one` (input-free one-dimensional regularity), with the classical flux system kept
in the conclusion: `(U ∘ j)' = (ε + t²)⁻¹ (H ∘ j)` and `(H ∘ j)' = 2 γ⁻¹ (U ∘ j)` on `(-R, R)`, where
`j = section5_a01_line`.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace PaperFormalization.Internal

/-- The chart `section5_a01_line` is multiplication of the unit vector `e₀ = PiLp.single 2 0 1`. -/
theorem section6_reduced_line_eq_smul (t : ℝ) :
    section5_a01_line t = t • (PiLp.single 2 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) := by
  have h1 : section5_a01_line 1 = (PiLp.single 2 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) := by
    apply PiLp.ext
    intro i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    simp [section5_a01_line]
    exact OrthonormalBasis.singleton_repr _ _
  calc section5_a01_line t = section5_a01_line (t • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = t • section5_a01_line 1 := map_smul _ _ _
    _ = _ := by rw [h1]

/-- Dimension one: a homogeneous reduced solution on `B_R ⊂ ℝ¹` has a smooth representative `U` and a
continuous flux `H` solving the classical first-order system `(U ∘ j)' = (ε + t²)⁻¹ (H ∘ j)`,
`(H ∘ j)' = 2 γ⁻¹ (U ∘ j)` on `(-R, R)` (the proof of `section5_a01_dim_one`, with the system kept). -/
theorem section6_reduced_dim_one_flux_system : ∀ (R ε γ : ℝ),
  0 < R → ∀ (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  ∀ u : ↥(Sobolev.h1_subspace B),
  Section5.section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ∃ U H : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiffOn ℝ ∞ U (Metric.ball 0 R) ∧
    U =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst ∧
    ∀ t : ℝ, |t| < R →
      HasDerivAt (fun s => U (section5_a01_line s))
        ((ε + t ^ 2)⁻¹ * H (section5_a01_line t)) t ∧
      HasDerivAt (fun s => H (section5_a01_line s)) (2 * γ⁻¹ * U (section5_a01_line t)) t := by
  intro R ε γ hR hε hγ B u hu
  let j := section5_a01_line
  let m := 2 * γ⁻¹
  let a : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => ε + ‖x‖ ^ 2
  have ha (x : EuclideanSpace ℝ (Fin 1)) : a x ≠ 0 :=
    (add_pos_of_pos_of_nonneg hε (sq_nonneg ‖x‖)).ne'
  have hX1 := section5_a01_continuous_of_weak_gradient_ball hR u.property
    (section5_integrable_of_memLp_ball (Lp.memLp u.val.snd))
  obtain ⟨U, hUc, hUeq⟩ := hX1
  have hflux := section5_a01_flux_weak_gradient hε hγ u hu
  have hmi : IntegrableOn (fun x => (m * u.val.fst x) • j 1) (Metric.ball 0 R) := by
    exact ((section5_integrable_of_memLp_ball (Lp.memLp u.val.fst)).const_mul m).smul_const (j 1)
  have hX2 := section5_a01_continuous_of_weak_gradient_ball hR hflux hmi
  obtain ⟨H, hHc, hHeq⟩ := hX2
  let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x => (H x / a x) • j 1
  have hGc : Continuous G :=
    (hHc.div (continuous_const.add (continuous_norm.pow 2)) ha).smul continuous_const
  have hGeq : G =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.snd := by
    filter_upwards [hHeq] with x hx
    change H x = a x * j.symm (u.val.snd x) at hx
    change (H x / a x) • j 1 = u.val.snd x
    rw [hx, mul_div_cancel_left₀ _ (ha x)]
    rw [← map_smul j, smul_eq_mul, mul_one, j.apply_symm_apply]
  have hUw : Sobolev.has_weak_gradient_on B U G :=
    (has_weak_gradient_on_congr_ae hUeq hGeq).mpr u.property
  let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x => (m * U x) • j 1
  have hKc : Continuous K := (continuous_const.mul hUc).smul continuous_const
  have hKeq : K =ᵐ[volume.restrict (Metric.ball 0 R)]
      (fun x => (m * u.val.fst x) • j 1) := by
    filter_upwards [hUeq] with x hx
    change (m * U x) • j 1 = (m * u.val.fst x) • j 1
    rw [hx]
  have hHw : Sobolev.has_weak_gradient_on B H K :=
    (has_weak_gradient_on_congr_ae hHeq hKeq).mpr hflux
  let S : Set ℝ := j ⁻¹' Metric.ball 0 R
  have hS : IsOpen S := Metric.isOpen_ball.preimage j.continuous
  have hb : ContDiff ℝ ∞ (fun t : ℝ => (ε + t ^ 2)⁻¹) :=
    (contDiff_const.add (contDiff_id.pow 2)).inv
      (fun t => (add_pos_of_pos_of_nonneg hε (sq_nonneg t)).ne')
  have hdu (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun s => U (j s)) ((ε + t ^ 2)⁻¹ * H (j t)) t := by
    have hd := section5_a01_derivative_of_continuous_weak_gradient hR
      hUc.continuousOn hGc hUw t ht
    convert hd using 1
    dsimp only [G, a]
    rw [map_smul j.symm, j.symm_apply_apply, smul_eq_mul, mul_one,
      j.norm_map, Real.norm_eq_abs, sq_abs, div_eq_mul_inv, mul_comm]
  have hdh (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun s => H (j s)) (m * U (j t)) t := by
    have hd := section5_a01_derivative_of_continuous_weak_gradient hR
      hHc.continuousOn hKc hHw t ht
    change HasDerivAt (fun s => H (j s)) (j.symm ((m * U (j t)) • j 1)) t at hd
    simpa only [map_smul j.symm, j.symm_apply_apply, smul_eq_mul, mul_one] using hd
  have hsys := section5_a01_smooth_system hS hb.contDiffOn
    (hUc.comp j.continuous).continuousOn (hHc.comp j.continuous).continuousOn hdu hdh
  have hmaps : Set.MapsTo j.symm (Metric.ball 0 R) S := by
    intro x hx
    change j (j.symm x) ∈ Metric.ball 0 R
    simpa only [j.apply_symm_apply] using hx
  have hUs : ContDiffOn ℝ ∞ U (Metric.ball 0 R) := by
    have hcomp := hsys.1.comp j.symm.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffOn hmaps
    change ContDiffOn ℝ ∞ (fun x => U (j (j.symm x))) (Metric.ball 0 R) at hcomp
    simpa only [j.apply_symm_apply] using hcomp
  have hmemS (t : ℝ) (ht : |t| < R) : t ∈ S := by
    change j t ∈ Metric.ball 0 R
    rw [Metric.mem_ball, dist_zero_right, j.norm_map, Real.norm_eq_abs]
    exact ht
  exact ⟨U, H, hUs, hUeq, fun t ht => ⟨hdu t (hmemS t ht), hdh t (hmemS t ht)⟩⟩

end PaperFormalization.Internal

end
