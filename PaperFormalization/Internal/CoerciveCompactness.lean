module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Topology.Sequences

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Abstract coercivity from compact coordinates

A sequential compactness criterion for coercive bilinear forms, plus restriction
and coercivity-transfer lemmas for closed submodules.
-/

set_option autoImplicit false

public section

open Filter
open scoped Topology

namespace PaperFormalization.Internal

theorem exists_unit_sequence_of_not_isCoercive
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] X →L[ℝ] ℝ) :
    (∀ x, 0 ≤ B x x) → ¬ IsCoercive B →
      ∃ x : ℕ → X, (∀ j, ‖x j‖ = 1) ∧
        Tendsto (fun j ↦ B (x j) (x j)) atTop (𝓝 0) := by
  intro hnonneg hnot
  have hex : ∀ C : ℝ, 0 < C → ∃ u : X, B u u < C * ‖u‖ * ‖u‖ := by
    intro C hC
    by_contra h
    have hbound : ∀ u : X, C * ‖u‖ * ‖u‖ ≤ B u u := by
      intro u
      exact le_of_not_gt (fun hu => h ⟨u, hu⟩)
    exact hnot ⟨C, hC, hbound⟩
  have hchoose : ∀ j : ℕ, ∃ u : X,
      B u u < (1 / ((j : ℝ) + 1)) * ‖u‖ * ‖u‖ := by
    intro j
    apply hex
    positivity
  choose u hu using hchoose
  have hun : ∀ j, u j ≠ 0 := by
    intro j hz
    have h := hu j
    rw [hz] at h
    simp at h
  let x : ℕ → X := fun j => (‖u j‖⁻¹) • u j
  have hxnorm : ∀ j, ‖x j‖ = 1 := by
    intro j
    have hpos : 0 < ‖u j‖ := norm_pos_iff.mpr (hun j)
    change ‖(‖u j‖⁻¹) • u j‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_mul_cancel₀ (ne_of_gt hpos)
  have hdiag : ∀ j, 0 ≤ B (x j) (x j) ∧
      B (x j) (x j) < 1 / ((j : ℝ) + 1) := by
    intro j
    have hpos : 0 < ‖u j‖ := norm_pos_iff.mpr (hun j)
    have hscaled : B (x j) (x j) = (‖u j‖⁻¹) ^ 2 * B (u j) (u j) := by
      simp only [x, map_smul, smul_apply, smul_eq_mul]
      ring
    constructor
    · exact hnonneg _
    · rw [hscaled]
      have hmul := mul_lt_mul_of_pos_left (hu j) (sq_pos_of_pos (inv_pos.mpr hpos))
      have hrhs : (‖u j‖⁻¹) ^ 2 *
          ((1 / ((j : ℝ) + 1)) * ‖u j‖ * ‖u j‖) = 1 / ((j : ℝ) + 1) := by
        field_simp [ne_of_gt hpos]
      exact lt_of_lt_of_eq hmul hrhs
  refine ⟨x, hxnorm, ?_⟩
  have hbound : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun j => (hdiag j).1) (fun j => (hdiag j).2.le)

theorem cauchySeq_of_coordinate_tendsto_of_gradient_tendsto_zero
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (Y V : Type)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : X →L[ℝ] Y) (G : X →L[ℝ] V) :
    (∀ x, ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖G x‖ ^ 2) →
    ∀ (x : ℕ → X) (p : Y), Tendsto (fun j ↦ P (x j)) atTop (𝓝 p) →
      Tendsto (fun j ↦ G (x j)) atTop (𝓝 0) → CauchySeq x := by
  intro hnorm x p hP hG
  have hPc : CauchySeq (fun j => P (x j)) := hP.cauchySeq
  have hGc : CauchySeq (fun j => G (x j)) := hG.cauchySeq
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hPc (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hGc (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun i hi j hj => ?_⟩
  have hPi : ‖P (x i) - P (x j)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ i (le_trans (le_max_left _ _) hi) j
      (le_trans (le_max_left _ _) hj)
  have hGi : ‖G (x i) - G (x j)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ i (le_trans (le_max_right _ _) hi) j
      (le_trans (le_max_right _ _) hj)
  have hsq := hnorm (x i - x j)
  have hp : P (x i - x j) = P (x i) - P (x j) := by simp
  have hg : G (x i - x j) = G (x i) - G (x j) := by simp
  rw [hp, hg] at hsq
  have hsquares : ‖P (x i) - P (x j)‖ ^ 2 +
      ‖G (x i) - G (x j)‖ ^ 2 < ε ^ 2 := by
    have hpnn := norm_nonneg (P (x i) - P (x j))
    have hgnn := norm_nonneg (G (x i) - G (x j))
    nlinarith
  have hnormlt : ‖x i - x j‖ < ε := by
    rw [← hsq] at hsquares
    have hxn := norm_nonneg (x i - x j)
    nlinarith [sq_nonneg (‖x i - x j‖ - ε)]
  simpa [dist_eq_norm] using hnormlt

theorem isCoercive_of_compact_coordinate_of_energy_control
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y V : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : X →L[ℝ] Y) (G : X →L[ℝ] V) (B : X →L[ℝ] X →L[ℝ] ℝ) :
    (∀ x : ℕ → X, (∀ j, ‖x j‖ ≤ 1) →
      ∃ p : Y, ∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun j ↦ P (x (s j))) atTop (𝓝 p)) →
    (∀ x, ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖G x‖ ^ 2) →
    (∀ x, 0 ≤ B x x) →
    (∃ C : ℝ, 0 < C ∧ ∀ x, ‖G x‖ ^ 2 ≤ C * B x x) →
    (∀ x, B x x = 0 → x = 0) → IsCoercive B := by
  intro hcompact hnorm hnonneg hcontrol hrigid
  by_contra hnot
  obtain ⟨x, hxnorm, hdiag⟩ :=
    exists_unit_sequence_of_not_isCoercive X B hnonneg hnot
  rcases hcontrol with ⟨C, _, hCG⟩
  have hdiagSub : Tendsto (fun j => B (x j) (x j)) atTop (𝓝 0) := hdiag
  have hGsq : Tendsto (fun j => ‖G (x j)‖ ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun j => C * B (x j) (x j)) atTop (𝓝 0) := by
      simpa using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul hdiagSub)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun j => sq_nonneg (‖G (x j)‖)) (fun j => hCG (x j))
  have hGnorm : Tendsto (fun j => ‖G (x j)‖) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.tendsto 0 |>.comp hGsq
    have hsqrt' : Tendsto (fun j => Real.sqrt (‖G (x j)‖ ^ 2)) atTop (𝓝 0) := by
      convert hsqrt using 1
      · funext j
        rfl
      · simp [Real.sqrt_zero]
    have hfun : (fun j : ℕ => ‖G (x j)‖) =
        fun j => Real.sqrt (‖G (x j)‖ ^ 2) := by
      funext j
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [hfun]
    exact hsqrt'
  have hGvec : Tendsto (fun j => G (x j)) atTop (𝓝 (0 : V)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using hGnorm
  obtain ⟨p, s, hs, hPsub⟩ := hcompact x (fun j => le_of_eq (hxnorm j))
  let xs : ℕ → X := fun j => x (s j)
  have hPxs : Tendsto (fun j => P (xs j)) atTop (𝓝 p) := by
    simpa [xs] using hPsub
  have hGxs : Tendsto (fun j => G (xs j)) atTop (𝓝 (0 : V)) := by
    convert hGvec.comp hs.tendsto_atTop using 1
    funext j
    rfl
  have hxsCauchy :=
    cauchySeq_of_coordinate_tendsto_of_gradient_tendsto_zero X Y V P G hnorm xs p hPxs hGxs
  obtain ⟨xinf, hxlim⟩ := cauchySeq_tendsto_of_complete hxsCauchy
  have hnormlim : ‖xinf‖ = 1 := by
    have ht : Tendsto (fun j : ℕ => ‖xs j‖) atTop (𝓝 ‖xinf‖) := by
      convert (continuous_norm.tendsto xinf).comp hxlim using 1
      funext j
      rfl
    have htone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have htunit : (fun j : ℕ => ‖xs j‖) = fun _ => (1 : ℝ) := by
      funext j
      simpa [xs] using hxnorm (s j)
    rw [htunit] at ht
    exact tendsto_nhds_unique ht htone
  have hBcont : Continuous fun y : X => B y y :=
    B.continuous₂.comp (continuous_id.prodMk continuous_id)
  have hBlimg := (hBcont.tendsto xinf).comp hxlim
  have hBsub : Tendsto (fun j => B (xs j) (xs j)) atTop (𝓝 0) := by
    convert hdiagSub.comp hs.tendsto_atTop using 1
    funext j
    rfl
  have hBzero : B xinf xinf = 0 := tendsto_nhds_unique hBlimg hBsub
  have hxzero := hrigid xinf hBzero
  rw [hxzero] at hnormlim
  norm_num at hnormlim

theorem exists_restricted_bilin_on_closedSubmodule
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : ClosedSubmodule ℝ X) (B : X →L[ℝ] X →L[ℝ] ℝ) :
    ∃ BZ : ↥Z →L[ℝ] ↥Z →L[ℝ] ℝ, ∀ x y : ↥Z, BZ x y = B x y := by
  let i : ↥Z →L[ℝ] X := Z.toSubmodule.subtypeL
  let BZ : ↥Z →L[ℝ] ↥Z →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ ↥Z X ℝ).flip i).comp (B.comp i)
  have i_apply (z : ↥Z) : i z = (z : X) := by
    simpa only [i] using Z.toSubmodule.subtypeL_apply z
  refine ⟨BZ, ?_⟩
  intro x y
  simp [BZ, i_apply]

theorem exists_coercive_const_of_restricted_isCoercive
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : ClosedSubmodule ℝ X) (B : X →L[ℝ] X →L[ℝ] ℝ)
    (BZ : ↥Z →L[ℝ] ↥Z →L[ℝ] ℝ) :
    (∀ x y : ↥Z, BZ x y = B x y) → IsCoercive BZ →
      ∃ c : ℝ, 0 < c ∧ ∀ z : ↥Z, c * ‖z‖ ^ 2 ≤ B z z := by
  intro hBZ hcoercive
  rcases hcoercive with ⟨c, hc, hcb⟩
  refine ⟨c, hc, fun z => ?_⟩
  calc
    c * ‖z‖ ^ 2 = (c * ‖z‖) * ‖z‖ := by rw [pow_two]; ring
    _ ≤ BZ z z := hcb z
    _ = B z z := hBZ z z

end PaperFormalization.Internal
