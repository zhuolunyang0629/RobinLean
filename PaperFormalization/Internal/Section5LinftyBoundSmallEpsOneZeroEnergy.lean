module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsEnergy
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! # One-dimensional I01: OneZeroEnergy -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The I01 energy inequality for an actual shifted H¹₀ truncation when the scalar forcing
is zero; the L² vector forcing is derived from the weighted source data in every d ≥ 1. -/
theorem section5_linfty_i01_zero_truncation_energy
    (d : ℕ) (hd : 1 ≤ d) (ε γ σ s : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ) (hσ : 0 < σ) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
    (F : E d → E d)
    (hu0 : section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u)
    (hu : section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F (fun _ => 0))
    (hF : section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ v : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ v ∧
      (v.val.fst : E d → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
        (fun x => max (u.val.fst x - k) 0) ∧
      (v.val.snd : E d → E d) =ᵐ[volume.restrict (Metric.ball 0 1)]
        (fun x => if k < u.val.fst x then u.val.snd x else 0) ∧
      (∫ x, (ε + ‖x‖ ^ 2) * ‖v.val.snd x‖ ^ 2
        ∂volume.restrict (Metric.ball 0 1)) ≤
        ∫ x, inner ℝ (F x) (v.val.snd x) ∂volume.restrict (Metric.ball 0 1) := by
  classical
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hF2 : MemLp F 2 m :=
    section5_linfty_radial_data_memLp_two d hd σ _ (by linarith only [hdR, hσ]) (E d) F
      hu.1.aestronglyMeasurable
      (section5_linfty_i01_forcing_ball d hd ε σ s hε hε1 hs hs1 (E d) F hu.1 hF)
  have hG2 : MemLp (fun _ : E d => (0 : ℝ)) 2 m := MemLp.zero'
  exact (section5_linfty_h10_truncation d ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    u hu0 k hk).elim fun v hv => by
    have hi := section5_linfty_h10_energy_identity d 1 ε γ hε hγ
      u F (fun _ => 0) hF2 hG2 hu v hv.1
    have hpair : (∫ x, inner ℝ ((ε + ‖x‖ ^ 2) • u.val.snd x) (v.val.snd x) ∂m) =
        ∫ x, inner ℝ ((ε + ‖x‖ ^ 2) • v.val.snd x) (v.val.snd x) ∂m := by
      apply integral_congr_ae
      filter_upwards [hv.2.2] with x hx
      rw [hx]
      by_cases h : k < u.val.fst x
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, inner_zero_right]
    have hm : 0 ≤ (2 * γ⁻¹) * ∫ x, u.val.fst x * v.val.fst x ∂m := by
      apply mul_nonneg (by positivity)
      apply integral_nonneg_of_ae
      filter_upwards [hv.2.1] with x hx
      change 0 ≤ u.val.fst x * v.val.fst x
      rw [hx]
      by_cases h : k < u.val.fst x
      · exact mul_nonneg (hk.trans h.le) (le_max_right _ _)
      · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]
    refine ⟨v, hv.1, hv.2.1, hv.2.2, ?_⟩
    rw [hpair] at hi
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, zero_mul, integral_zero,
      sub_zero] at hi
    linarith only [hi, hm]

/-- The same inequality in the weighted measure `ν = (ε + |x|²) dx`. -/
theorem section5_linfty_i01_zero_truncation_weighted_energy
    (d : ℕ) (hd : 1 ≤ d) (ε γ σ s : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ) (hσ : 0 < σ) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
    (F : E d → E d)
    (hu0 : section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u)
    (hu : section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F (fun _ => 0))
    (hF : section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤)
    (k : ℝ) (hk : 0 ≤ k) :
    let ν := (volume.restrict (Metric.ball (0 : E d) 1)).withDensity
      (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2))
    ∃ v : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ v ∧
      (v.val.fst : E d → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
        (fun x => max (u.val.fst x - k) 0) ∧
      (v.val.snd : E d → E d) =ᵐ[volume.restrict (Metric.ball 0 1)]
        (fun x => if k < u.val.fst x then u.val.snd x else 0) ∧
      MemLp (v.val.snd : E d → E d) 2 ν ∧
      (eLpNorm v.val.snd 2 ν).toReal ^ 2 ≤
        ∫ x, inner ℝ ((ε + ‖x‖ ^ 2)⁻¹ • F x) (v.val.snd x) ∂ν := by
  intro ν
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  let a : E d → ℝ := fun x => ε + ‖x‖ ^ 2
  have ha (x : E d) : 0 < a x := add_pos_of_pos_of_nonneg hε (sq_nonneg _)
  have hchange (f : E d → ℝ) : (∫ x, f x ∂ν) = ∫ x, a x * f x ∂m := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with x
    change (ENNReal.ofReal (a x)).toReal * f x = a x * f x
    rw [ENNReal.toReal_ofReal (ha x).le]
  exact (section5_linfty_i01_zero_truncation_energy d hd ε γ σ s hε hε1 hγ hσ hs hs1
    u F hu0 hu hF k hk).elim fun v hv => by
    have hg : MemLp (v.val.snd : E d → E d) 2 ν :=
      (Lp.memLp v.val.snd).of_measure_le_smul (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (section5_linfty_i01_measure_le d ε hε.le hε1)
    have hsq : (eLpNorm v.val.snd 2 ν).toReal ^ 2 = ∫ x, ‖v.val.snd x‖ ^ 2 ∂ν := by
      rw [← Lp.norm_toLp _ hg, ← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    refine ⟨v, hv.1, hv.2.1, hv.2.2.1, hg, ?_⟩
    rw [hsq, hchange, hchange]
    have hflux (x : E d) :
        a x * inner ℝ ((a x)⁻¹ • F x) (v.val.snd x) = inner ℝ (F x) (v.val.snd x) := by
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (ha x).ne', one_mul]
    change (∫ x, a x * ‖v.val.snd x‖ ^ 2 ∂m) ≤
      (∫ x, a x * inner ℝ ((a x)⁻¹ • F x) (v.val.snd x) ∂m)
    simp_rw [hflux]
    exact hv.2.2.2

end PaperFormalization.Internal

end
