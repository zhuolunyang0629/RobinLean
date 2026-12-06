module

public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5HomogeneousRepLowDimInterval
import PaperFormalization.Internal.Section5HomogeneousRepLowDimClassical
import PaperFormalization.Internal.Section5HomogeneousRepLowDimBootstrap
import PaperFormalization.Internal.Section5HomogeneousRepLowDimFlux
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.Section5ReducedIdentityIntegrability
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Exact dimension-one specialization of A01.

The interval representative regularizes the flux, the continuous weak-gradient
bridge gives the classical first-order system, and scalar bootstrap gives C∞. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace PaperFormalization.Internal

theorem section5_a01_dim_one : ∀ (R ε γ : ℝ),
  0 < R → ∀ (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  ∀ u : ↥(Sobolev.h1_subspace B),
  Section5.section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ∃ v : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiffOn ℝ ∞ v (Metric.ball 0 R) ∧
    v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst := by
  intro R ε γ hR hε hγ B u hu
  let j := section5_a01_line
  let m := 2 * γ⁻¹
  let a : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => ε + ‖x‖ ^ 2
  have ha (x : EuclideanSpace ℝ (Fin 1)) : a x ≠ 0 :=
    (add_pos_of_pos_of_nonneg hε (sq_nonneg ‖x‖)).ne'
  obtain ⟨U, hUc, hUeq⟩ := section5_a01_continuous_of_weak_gradient_ball hR u.property
    (section5_integrable_of_memLp_ball (Lp.memLp u.val.snd))
  have hflux := section5_a01_flux_weak_gradient hε hγ u hu
  have hmi : IntegrableOn (fun x => (m * u.val.fst x) • j 1) (Metric.ball 0 R) := by
    exact ((section5_integrable_of_memLp_ball (Lp.memLp u.val.fst)).const_mul m).smul_const (j 1)
  obtain ⟨H, hHc, hHeq⟩ := section5_a01_continuous_of_weak_gradient_ball hR hflux hmi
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
  exact ⟨U, hUs, hUeq⟩



end PaperFormalization.Internal
