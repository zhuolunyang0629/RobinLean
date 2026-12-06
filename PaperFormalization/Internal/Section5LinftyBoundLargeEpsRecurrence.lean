module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsTruncationNorm
import PaperFormalization.Internal.Section5LinftyBoundLevelSetHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Lemma 5.3 for `ε ≥ 1`: superlevel recurrences derived from the source hypotheses -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The continuous large-ε superlevel recurrence, with no assumed energy,
truncation, Sobolev, or level-set estimate. -/
theorem section5_linfty_i02_level_set_recurrence
    (d : ℕ) (hd : 3 ≤ d) (ε γ σ s : ℝ)
    (hε : 0 < ε) (hε1 : 1 ≤ ε) (hγ : 0 < γ) (hσ : 0 < σ) (hs : 0 ≤ s)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
    (F : E d → E d) (G : E d → ℝ)
    (hu0 : section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u)
    (hu : section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F G)
    (hF : section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤)
    (hG : section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤)
    (k h : ℝ) (hk : 0 ≤ k) (hkh : k < h) :
    let m := volume.restrict (Metric.ball (0 : E d) 1)
    let q : ℝ≥0 := 2 * d / (d - 2)
    let S := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2
    let MF := (eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal
    let MG := (eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) m).toReal
    let C : ℝ := (S : ℝ) * (MF + (S : ℝ) * MG)
    m.real {x | h < u.val.fst x} ≤
      (C / (h - k)) ^ (q : ℝ) * (m.real {x | k < u.val.fst x}) ^ ((q : ℝ) / 2) := by
  intro m q S MF MG C
  have hq : 0 < q := by
    dsimp only [q]
    apply div_pos (mul_pos (by norm_num) (by exact_mod_cast (show 0 < d by omega)))
      (tsub_pos_iff_lt.mpr (by exact_mod_cast (show 2 < d by omega)))
  have hnorm := section5_linfty_i02_truncation_norm d hd ε γ σ s hε hε1 hγ hσ hs
    u F G hu0 hu hF hG k hk
  have hlower := section5_linfty_superlevel_truncation_lower m u.val.fst
    (fun x => max (u.val.fst x - k) 0) (Lp.stronglyMeasurable u.val.fst).measurable
    q hq hnorm.1 k h hkh EventuallyEq.rfl
  exact section5_linfty_superlevel_rpow_bound _ _ C (h - k) q
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (mul_nonneg S.coe_nonneg (add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg S.coe_nonneg ENNReal.toReal_nonneg)))
    (sub_pos.mpr hkh) (by exact_mod_cast hq) (hlower.trans hnorm.2)

/-- The exact superlinear geometric-level recurrence consumed by the iteration helpers.
The only hypotheses are the source data, the dimension range, and the chosen level scale. -/
theorem section5_linfty_i02_iteration_recurrence
    (d : ℕ) (hd : 3 ≤ d) (ε γ σ s : ℝ)
    (hε : 0 < ε) (hε1 : 1 ≤ ε) (hγ : 0 < γ) (hσ : 0 < σ) (hs : 0 ≤ s)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
    (F : E d → E d) (G : E d → ℝ)
    (hu0 : section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u)
    (hu : section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F G)
    (hF : section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤)
    (hG : section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤)
    (L : ℝ) (hL : 0 < L) :
    let m := volume.restrict (Metric.ball (0 : E d) 1)
    let q : ℝ≥0 := 2 * d / (d - 2)
    let S := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2
    let MF := (eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal
    let MG := (eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) m).toReal
    let C : ℝ := (S : ℝ) * (MF + (S : ℝ) * MG)
    let y := fun j : ℕ => m.real {x | L * (1 - (1 / 2 : ℝ) ^ j) < u.val.fst x}
    1 < (2 : ℝ) ^ (q : ℝ) ∧ 0 < (q : ℝ) / 2 - 1 ∧
    ∀ j, y (j + 1) ≤ (2 * C / L) ^ (q : ℝ) * ((2 : ℝ) ^ (q : ℝ)) ^ j *
      (y j) ^ (1 + ((q : ℝ) / 2 - 1)) := by
  intro m q S MF MG C y
  have hdR : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hd2 : (2 : ℝ≥0) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hq : (2 : ℝ) < q := by
    dsimp only [q]
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hd2]
    push_cast
    apply (lt_div_iff₀ (sub_pos.mpr hdR)).mpr
    linarith only []
  have hqpos : 0 < (q : ℝ) := lt_trans (by norm_num) hq
  have hC : 0 ≤ C := mul_nonneg S.coe_nonneg
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg S.coe_nonneg ENNReal.toReal_nonneg))
  refine ⟨Real.one_lt_rpow (by norm_num) hqpos, by linarith only [hq], ?_⟩
  intro j
  let k := L * (1 - (1 / 2 : ℝ) ^ j)
  let h := L * (1 - (1 / 2 : ℝ) ^ (j + 1))
  have hk : 0 ≤ k := mul_nonneg hL.le (sub_nonneg.mpr
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) : (1 / 2 : ℝ) ^ j ≤ 1))
  have hgap : h - k = L / 2 * (1 / 2 : ℝ) ^ j := by
    dsimp only [h, k]
    rw [pow_succ]
    ring
  have hkh : k < h := sub_pos.mp (by
    rw [hgap]
    exact mul_pos (div_pos hL (by norm_num)) (pow_pos (by norm_num) j))
  have hr := section5_linfty_i02_level_set_recurrence d hd ε γ σ s hε hε1 hγ hσ hs
    u F G hu0 hu hF hG k h hk hkh
  have hratio : C / (h - k) = (2 * C / L) * (2 : ℝ) ^ j := by
    rw [hgap, div_pow, one_pow]
    field_simp [hL.ne']
  have hsplit : (C / (h - k)) ^ (q : ℝ) =
      (2 * C / L) ^ (q : ℝ) * ((2 : ℝ) ^ (q : ℝ)) ^ j := by
    rw [hratio, Real.mul_rpow (div_nonneg (mul_nonneg (by norm_num) hC) hL.le)
      (pow_nonneg (by norm_num) j), ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) (q : ℝ) j]
  have hexp : 1 + ((q : ℝ) / 2 - 1) = (q : ℝ) / 2 := by ring
  change y (j + 1) ≤ (C / (h - k)) ^ (q : ℝ) * (y j) ^ ((q : ℝ) / 2) at hr
  rw [hsplit] at hr
  simpa only [hexp] using hr

end PaperFormalization.Internal

end
