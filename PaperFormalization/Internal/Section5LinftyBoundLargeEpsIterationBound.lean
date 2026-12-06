module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsRecurrence
public import PaperFormalization.Internal.Section5LinftyBoundIteration
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Source-only I02 iteration bound, including zero forcing -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

private theorem section5_linfty_ae_upper_of_level_decay
    {α : Type*} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m]
    (u : α → ℝ) (L : ℝ) (levels : ℕ → ℝ) (hlevels : ∀ j, levels j ≤ L)
    (ht : Tendsto (fun j => m.real {x | levels j < u x}) atTop (𝓝 0)) :
    ∀ᵐ x ∂m, u x ≤ L := by
  have hbound (j : ℕ) : m.real {x | L < u x} ≤ m.real {x | levels j < u x} := by
    apply ENNReal.toReal_mono (measure_lt_top m _).ne
    exact measure_mono (fun x hx => (hlevels j).trans_lt hx)
  have hz : m.real {x | L < u x} = 0 :=
    le_antisymm (ge_of_tendsto' ht hbound) ENNReal.toReal_nonneg
  have hzero : m {x | L < u x} = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_lt_top m _).ne
  simpa only [ae_iff, not_le] using hzero

private theorem section5_linfty_exists_iteration_scale
    (q δ K r : ℝ) (hq : 0 < q) (hK : 0 < K) (hr : 0 < r) :
    ∃ D : ℝ, 0 < D ∧ ∀ B η : ℝ, 0 ≤ B → 0 < η →
      (2 * B / (D * (B + η))) ^ q * K ^ δ ≤ r := by
  let R := (K ^ δ / r) ^ (1 / q)
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hK _) hr) _
  have hRpow : R ^ q = K ^ δ / r := by
    dsimp only [R]
    rw [← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hK.le _) hr.le)]
    have hi : 1 / q * q = 1 := by field_simp [hq.ne']
    rw [hi, Real.rpow_one]
  refine ⟨2 * R, mul_pos (by norm_num) hR, ?_⟩
  intro B η hB hη
  have hL : 0 < (2 * R) * (B + η) := mul_pos (mul_pos (by norm_num) hR)
    (add_pos_of_nonneg_of_pos hB hη)
  have hratio : 2 * B / ((2 * R) * (B + η)) ≤ 1 / R := by
    apply (div_le_iff₀ hL).mpr
    have heq : 1 / R * ((2 * R) * (B + η)) = 2 * (B + η) := by field_simp [hR.ne']
    rw [heq]
    linarith only [hη]
  have hp := Real.rpow_le_rpow (div_nonneg (mul_nonneg (by norm_num) hB) hL.le) hratio hq.le
  rw [Real.div_rpow zero_le_one hR.le, Real.one_rpow, hRpow] at hp
  calc
    (2 * B / ((2 * R) * (B + η))) ^ q * K ^ δ ≤ (1 / (K ^ δ / r)) * K ^ δ :=
      mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hK.le _)
    _ = r := by field_simp [(Real.rpow_pos_of_pos hK δ).ne', hr.ne']

/-- A dimension-only iteration constant gives the one-sided I02 bound.
No positivity assumption is made on either forcing norm. -/
theorem section5_linfty_i02_exists_positive_norm_bound
    (d : ℕ) (hd : 3 ≤ d) :
    let m := volume.restrict (Metric.ball (0 : E d) 1)
    let S := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2
    ∃ D : ℝ, 0 < D ∧ ∀ (ε γ σ s : ℝ)
      (hε : 0 < ε) (hγ : 0 < γ), 1 ≤ ε → 0 < σ → 0 ≤ s →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
        (F : E d → E d) (G : E d → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      ∀ᵐ x ∂m, u.val.fst x ≤ D * ((S : ℝ) *
        ((eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal + (S : ℝ) *
          (eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) m).toReal)) := by
  classical
  intro m S
  let q : ℝ≥0 := 2 * d / (d - 2)
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hdR : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hd2 : (2 : ℝ≥0) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hq : (2 : ℝ) < q := by
    dsimp only [q]
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hd2]
    push_cast
    apply (lt_div_iff₀ (sub_pos.mpr hdR)).mpr
    linarith only []
  have hqpos : 0 < (q : ℝ) := lt_trans (by norm_num) hq
  let δ : ℝ := (q : ℝ) / 2 - 1
  let b : ℝ := 2 ^ (q : ℝ)
  let r : ℝ := b ^ (-1 / δ)
  let K := m.real Set.univ + 1
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hq]
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hqpos
  have hK : 0 < K := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hthreshold := section5_linfty_iteration_threshold 1 b δ zero_lt_one hb hδ
  have hr : 0 < r := hthreshold.2.1
  have hr1 : r < 1 := hthreshold.2.2.1
  have hdecay : b * r ^ δ ≤ 1 := hthreshold.2.2.2.2.le
  exact (section5_linfty_exists_iteration_scale q δ K r hqpos hK hr).elim fun D hD => by
    refine ⟨D, hD.1, ?_⟩
    intro ε γ σ s hε hγ hε1 hσ hs u F G hu0 hu hF hG
    let B : ℝ := (S : ℝ) *
      ((eLpNorm (fun x => ε⁻¹ • F x) ∞ m).toReal + (S : ℝ) *
        (eLpNorm (fun x => ε⁻¹ * G x) (d : ℝ≥0∞) m).toReal)
    have hB : 0 ≤ B := mul_nonneg S.coe_nonneg
      (add_nonneg ENNReal.toReal_nonneg (mul_nonneg S.coe_nonneg ENNReal.toReal_nonneg))
    have hupper (η : ℝ) (hη : 0 < η) : ∀ᵐ x ∂m, u.val.fst x ≤ D * (B + η) := by
      let L := D * (B + η)
      have hL : 0 < L := mul_pos hD.1 (add_pos_of_nonneg_of_pos hB hη)
      let levels := fun j : ℕ => L * (1 - (1 / 2 : ℝ) ^ j)
      let y := fun j : ℕ => m.real {x | levels j < u.val.fst x}
      let A := (2 * B / L) ^ (q : ℝ)
      have hrec := section5_linfty_i02_iteration_recurrence d hd ε γ σ s
        hε hε1 hγ hσ hs u F G hu0 hu hF hG L hL
      have hrecy : ∀ j, y (j + 1) ≤ A * b ^ j * (y j) ^ (1 + δ) := hrec.2.2
      have hy : ∀ j, 0 ≤ y j := fun _ => ENNReal.toReal_nonneg
      have hinit : y 0 ≤ K := (ENNReal.toReal_mono (measure_lt_top m Set.univ).ne
        (measure_mono (Set.subset_univ _))).trans (le_add_of_nonneg_right zero_le_one)
      have ht := section5_linfty_iteration_tendsto_zero y A b δ K r hy
        (Real.rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) hB) hL.le) _)
        (zero_lt_one.trans hb).le hδ.le hK hr hr1 (hD.2 B η hB hη) hdecay hinit hrecy
      apply section5_linfty_ae_upper_of_level_decay m u.val.fst L levels ?_ ht
      intro j
      exact (mul_le_mul_of_nonneg_left
        (sub_le_self 1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)) hL.le).trans_eq (mul_one L)
    let η := fun j : ℕ => 1 / ((j : ℝ) + 1)
    have hηpos (j : ℕ) : 0 < η j := by dsimp only [η]; positivity
    have hηlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hall : ∀ᵐ x ∂m, ∀ j, u.val.fst x ≤ D * (B + η j) :=
      ae_all_iff.mpr (fun j => hupper (η j) (hηpos j))
    have ht : Tendsto (fun j => D * (B + η j)) atTop (𝓝 (D * B)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hηlim).const_mul D
    filter_upwards [hall] with x hx
    exact ge_of_tendsto' ht hx

end PaperFormalization.Internal

end
