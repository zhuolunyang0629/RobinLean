module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsTwoLeRecurrence
public import PaperFormalization.Internal.Section5LinftyBoundIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Lemma 5.3 for `0 < ε ≤ 1`, `d ≥ 2`: the iteration bound -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

private theorem section5_linfty_i01_ae_upper_of_level_decay_two_le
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

private theorem section5_linfty_i01_exists_iteration_scale_two_le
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


/-- A one-sided small-ε bound from the source-only recurrence, including zero
forcing, with one constant selected before epsilon, gamma and s. -/

theorem section5_linfty_i01_exists_positive_norm_bound_two_le
    (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε γ s : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
      ε ≤ 1 → 0 ≤ s → s ≤ 1 / 2 →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
        (F : E d → E d) (G : E d → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), u.val.fst x ≤ C *
        ((section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal +
          (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal) := by
  classical
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  let q : ℝ := 2 + 4 / (d : ℝ)
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hq : 0 < q := by dsimp only [q]; positivity
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let K : ℝ := 2 * m.real Set.univ + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  exact (section5_linfty_i01_exists_level_set_recurrence_two_le d hd σ hσ).elim fun p hp =>
    hp.elim fun C hC => by
      let α : ℝ := 1 / 2 - 1 / p
      let δ : ℝ := α * q - 1
      let b : ℝ := 2 ^ q
      let r : ℝ := b ^ (-1 / δ)
      have hδ : 0 < δ := by
        have hh := (section5_linfty_i01_iteration_exponents d (by omega) p hC.1).2.2.2
        simpa only [δ, mul_comm] using hh
      have hb : 1 < b := Real.one_lt_rpow (by norm_num) hq
      have ht := section5_linfty_iteration_threshold 1 b δ zero_lt_one hb hδ
      have hr : 0 < r := ht.2.1
      have hr1 : r < 1 := ht.2.2.1
      have hdecay : b * r ^ δ ≤ 1 := ht.2.2.2.2.le
      exact (section5_linfty_i01_exists_iteration_scale_two_le q δ K r hq hK hr).elim fun D hD => by
        refine ⟨D * C, mul_pos hD.1 hC.2.1, ?_⟩
        intro ε γ s hε hγ hε1 hs hs1 u F G hu0 hu hF hG
        let ν := m.withDensity (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2))
        have hνle := section5_linfty_i01_measure_le d ε hε.le hε1
        have : IsFiniteMeasure ((2 : ℝ≥0∞) • m) := by
          change IsFiniteMeasure ((2 : ℝ≥0) • m)
          infer_instance
        have : IsFiniteMeasure ν := isFiniteMeasure_of_le ((2 : ℝ≥0∞) • m) hνle
        let M := (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F).toReal +
          (section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G).toReal
        let B := C * M
        have hB : 0 ≤ B := mul_nonneg hC.2.1.le
          (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        have hupper (η : ℝ) (hη : 0 < η) : ∀ᵐ x ∂ν, u.val.fst x ≤ D * (B + η) := by
          let L := D * (B + η)
          have hL : 0 < L := mul_pos hD.1 (add_pos_of_nonneg_of_pos hB hη)
          let levels := fun j : ℕ => L * (1 - (1 / 2 : ℝ) ^ j)
          let y := fun j : ℕ => ν.real {x | levels j < u.val.fst x}
          let A := (2 * B / L) ^ q
          have hrecy (j : ℕ) : y (j + 1) ≤ A * b ^ j * (y j) ^ (1 + δ) := by
            let k := levels j
            let h := levels (j + 1)
            have hk : 0 ≤ k := mul_nonneg hL.le (sub_nonneg.mpr
              (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) : (1 / 2 : ℝ) ^ j ≤ 1))
            have hgap : h - k = L / 2 * (1 / 2 : ℝ) ^ j := by
              dsimp only [h, k, levels]
              rw [pow_succ]
              ring
            have hkh : k < h := sub_pos.mp (by
              rw [hgap]
              exact mul_pos (div_pos hL (by norm_num)) (pow_pos (by norm_num) j))
            have hh := hC.2.2 ε γ s hε hγ hε1 hs hs1 u F G hu0 hu hF hG k h hk hkh
            have hratio : B / (h - k) = (2 * B / L) * (2 : ℝ) ^ j := by
              rw [hgap, div_pow, one_pow]
              field_simp [hL.ne']
            have hsplit : (B / (h - k)) ^ q = (2 * B / L) ^ q * ((2 : ℝ) ^ q) ^ j := by
              rw [hratio, Real.mul_rpow (div_nonneg (mul_nonneg (by norm_num) hB) hL.le)
                (pow_nonneg (by norm_num) j), ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) q j]
            change y (j + 1) ≤ (B / (h - k)) ^ q * (y j) ^ (α * q) at hh
            rw [hsplit] at hh
            simpa only [A, b, δ, show 1 + (α * q - 1) = α * q by ring] using hh
          have hinit : y 0 ≤ K := by
            have hle : ν {x | levels 0 < u.val.fst x} ≤ (2 : ℝ≥0∞) * m Set.univ := by
              calc
                _ ≤ ((2 : ℝ≥0∞) • m) {x | levels 0 < u.val.fst x} := hνle _
                _ = (2 : ℝ≥0∞) * m {x | levels 0 < u.val.fst x} := by
                  simp only [Measure.smul_apply, smul_eq_mul]
                _ ≤ (2 : ℝ≥0∞) * m Set.univ := mul_le_mul' le_rfl (measure_mono (Set.subset_univ _))
            have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_lt_top m _).ne) hle
            simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hh
            exact hh.trans (le_add_of_nonneg_right zero_le_one)
          have htzero := section5_linfty_iteration_tendsto_zero y A b δ K r
            (fun _ => ENNReal.toReal_nonneg)
            (Real.rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) hB) hL.le) _)
            (zero_lt_one.trans hb).le hδ.le hK hr hr1 (hD.2 B η hB hη) hdecay hinit hrecy
          apply section5_linfty_i01_ae_upper_of_level_decay_two_le ν u.val.fst L levels ?_ htzero
          intro j
          exact (mul_le_mul_of_nonneg_left
            (sub_le_self 1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)) hL.le).trans_eq (mul_one L)
        let η := fun j : ℕ => 1 / ((j : ℝ) + 1)
        have hηpos (j : ℕ) : 0 < η j := by dsimp only [η]; positivity
        have hηlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hall : ∀ᵐ x ∂ν, ∀ j, u.val.fst x ≤ D * (B + η j) :=
          ae_all_iff.mpr (fun j => hupper (η j) (hηpos j))
        have htlim : Tendsto (fun j => D * (B + η j)) atTop (𝓝 (D * B)) := by
          simpa only [add_zero] using (tendsto_const_nhds.add hηlim).const_mul D
        have hνbound : ∀ᵐ x ∂ν, u.val.fst x ≤ D * B := by
          filter_upwards [hall] with x hx
          exact ge_of_tendsto' htlim hx
        have hmBound := (section5_linfty_i01_ae_iff d ε hε _).mp hνbound
        simpa only [B, mul_assoc] using hmBound



end PaperFormalization.Internal

end
