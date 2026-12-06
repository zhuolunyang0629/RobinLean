module

public import PaperFormalization.Internal.Section5UHThinSymmetricArith
public import PaperFormalization.Internal.Section5UHThinSymmetricNorms
public import PaperFormalization.Internal.Section5UHPatchVolume
public import PaperFormalization.Internal.Section5UHGapPathIncrement
public import PaperFormalization.Internal.Section5UHReducedPointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! # Section 5 (Lemma 5.5): vertical deviation from the fibre average and the near/far assembly -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-! ### vertical deviation and assembly -/

theorem section5_ts_vertical {n : ℕ} {R c₁ c₂ ε L : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hε : 0 < ε) (hL : 0 ≤ L) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) {t : EuclideanSpace ℝ (Fin (n - 1))}
    (hv : ∀ x : EuclideanSpace ℝ (Fin n), (Q (x - a)).fst = t → -ε / 2 + h 1 t < (Q (x - a)).snd →
      (Q (x - a)).snd < ε / 2 + h 0 t → DifferentiableAt ℝ V x ∧ ‖fderiv ℝ V x‖ ≤ L)
    (ht : ‖t‖ < R) {s s' : ℝ} (hs1 : -ε / 2 + h 1 t < s) (hs2 : s < ε / 2 + h 0 t)
    (hs1' : -ε / 2 + h 1 t < s') (hs2' : s' < ε / 2 + h 0 t) :
    |V (a + Q.symm (WithLp.toLp 2 (t, s))) - V (a + Q.symm (WithLp.toLp 2 (t, s')))| ≤
      L * (ε + h 0 t - h 1 t) := by
  have key := section5_uh_gap_path_increment_chart (Λ := 1) (L := L) hc₂ hε hL a Q hg hc₁.le
    (v := V) (u := WithLp.toLp 2 (t, s')) (w := WithLp.toLp 2 (t, s))
    (by
      change segment ℝ t t ⊆ _
      rw [segment_same]
      exact Set.singleton_subset_iff.2 (mem_ball_zero_iff.2 ht))
    hs1' hs2' hs1 hs2
    (by
      change ∀ y ∈ segment ℝ t t, ε + h 0 y - h 1 y ≤ 1 * (ε + h 0 t - h 1 t)
      intro y hy
      rw [segment_same, Set.mem_singleton_iff] at hy
      rw [hy]; linarith)
    (by
      change ∀ p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ), p.fst ∈ segment ℝ t t →
        -ε / 2 + h 1 p.fst < p.snd → p.snd < ε / 2 + h 0 p.fst →
        DifferentiableAt ℝ V (a + Q.symm p) ∧ ‖fderiv ℝ V (a + Q.symm p)‖ ≤ L
      intro p hp hp1 hp2
      rw [segment_same, Set.mem_singleton_iff] at hp
      have e : Q (a + Q.symm p - a) = p := by
        rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
      rw [hp] at hp1 hp2
      exact hv _ (by rw [e, hp]) (by rw [e]; exact hp1) (by rw [e]; exact hp2))
  change |V (a + Q.symm (WithLp.toLp 2 (t, s))) - V (a + Q.symm (WithLp.toLp 2 (t, s')))| ≤
    L * ((1 + 3 * c₂) * ‖t - t‖ + 1 * (|s - s'| + 3 * c₂ * ‖t - t‖)) at key
  simp only [sub_self, norm_zero, mul_zero, zero_add, add_zero, one_mul] at key
  have habs : |s - s'| ≤ ε + h 0 t - h 1 t := by
    rw [abs_le]; constructor <;> linarith
  exact key.trans (mul_le_mul_of_nonneg_left habs hL)

theorem section5_ts_vertical_avg {ε K L : ℝ} (hε : 0 < ε) (f : ℝ → ℝ)
    (hfc : ContinuousOn f (Set.Ioo (-ε) ε)) (hfK : ∀ z ∈ Set.Ioo (-ε) ε, |f z| ≤ K)
    (hosc : ∀ z ∈ Set.Ioo (-ε) ε, ∀ z' ∈ Set.Ioo (-ε) ε, |f z - f z'| ≤ L) :
    ∀ z ∈ Set.Ioo (-ε) ε, |f z - (2 * ε)⁻¹ * ∫ z' in Set.Ioo (-ε) ε, f z'| ≤ L := by
  intro z hz
  have hint : Integrable f (volume.restrict (Set.Ioo (-ε) ε)) := by
    refine Integrable.mono' (integrable_const K) (hfc.aestronglyMeasurable measurableSet_Ioo) ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun z hz => by rw [Real.norm_eq_abs]; exact hfK z hz)
  have hconst : ∫ _ in Set.Ioo (-ε) ε, f z = 2 * ε * f z := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]; ring
  have hinv : (2 * ε)⁻¹ * (2 * ε) = 1 := inv_mul_cancel₀ (by positivity)
  have heq : f z - (2 * ε)⁻¹ * ∫ z' in Set.Ioo (-ε) ε, f z' =
      (2 * ε)⁻¹ • ∫ z' in Set.Ioo (-ε) ε, (f z - f z') := by
    rw [integral_sub (integrable_const _) hint, hconst, smul_eq_mul]
    linear_combination (-f z) * hinv
  rw [heq, ← Real.norm_eq_abs]
  exact section5_rd_avg_le hε (fun z' => f z - f z') ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun z' hz' => by rw [Real.norm_eq_abs]; exact hosc z hz z' hz'))

theorem section5_ts_vertical_dev {n : ℕ} {R c₁ c₂ ε K Lg β : ℝ} (hR : 0 < R) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hε : 0 < ε) (hεR : ε ≤ R ^ 2 / 16) (hLg : 0 ≤ Lg) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hVd : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 R, DifferentiableAt ℝ V x)
    (hVc : ContinuousOn V (section3GapSet Set.univ a Q ε R h 0 R))
    (hVbd : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 R, |V x| ≤ K)
    (hgrad : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ Lg * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ))) :
    ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 4), ∀ z ∈ Set.Ioo (-ε) ε,
      |V (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) -
        (2 * ε)⁻¹ * ∫ z' in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
          (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z' + ε) / (2 * ε))))| ≤
        Lg * (1 + 6 * c₂) * max 1 R * (ε + ‖t‖ ^ 2) ^ (β / 2) := by
  intro t ht z hz
  have ht4 : ‖t‖ < R / 4 := mem_ball_zero_iff.1 ht
  have htR : ‖t‖ < R := by linarith [norm_nonneg t]
  have hD : 0 < ε + ‖t‖ ^ 2 := by positivity
  have hδ0 : 0 ≤ h 0 t - h 1 t := le_trans (by positivity) (hg.2.1 t (mem_ball_zero_iff.2 htR))
  have hv : ∀ x : EuclideanSpace ℝ (Fin n), (Q (x - a)).fst = t →
      -ε / 2 + h 1 t < (Q (x - a)).snd → (Q (x - a)).snd < ε / 2 + h 0 t →
      DifferentiableAt ℝ V x ∧ ‖fderiv ℝ V x‖ ≤ Lg * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro x hx1 hx2 hx3
    have hxG : x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2) := by
      refine ⟨trivial, ?_, ?_, ?_, ?_⟩
      · rw [hx1]; exact htR
      · rw [hx1]; exact hx2
      · rw [hx1]; exact hx3
      · rw [hx1, sub_zero]; linarith
    refine ⟨hVd x (section5_ts_gapSet_mono (by linarith) hxG), ?_⟩
    have := hgrad x hxG
    rw [hx1] at this
    exact this
  have hosc : ∀ z ∈ Set.Ioo (-ε) ε, ∀ z' ∈ Set.Ioo (-ε) ε,
      |V (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) -
        V (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t +
          (ε + h 0 t - h 1 t) * (z' + ε) / (2 * ε))))| ≤
        Lg * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (ε + h 0 t - h 1 t) := by
    intro z hz z' hz'
    obtain ⟨hs1, hs2⟩ := section5_ts_fibre_bounds hε hδ0 hz
    obtain ⟨hs1', hs2'⟩ := section5_ts_fibre_bounds hε hδ0 hz'
    exact section5_ts_vertical hc₁ hc₂ hε (by positivity) a Q hg V hv htR hs1 hs2 hs1' hs2'
  have hfc : ContinuousOn (fun z => V (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))) (Set.Ioo (-ε) ε) :=
    hVc.comp (section5_ts_Xz_continuous a Q h t).continuousOn
      (fun z hz => (section5_ts_X_mem hε hc₁ a Q hg htR hz _ rfl).2.2)
  have hfK : ∀ z ∈ Set.Ioo (-ε) ε, |V (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))| ≤ K :=
    fun z hz => hVbd _ (section5_ts_X_mem hε hc₁ a Q hg htR hz _ rfl).2.2
  have h1 := section5_ts_vertical_avg hε _ hfc hfK hosc z hz
  have hheight : ε + h 0 t - h 1 t ≤ (1 + 6 * c₂) * (ε + ‖t‖ ^ 2) :=
    section5_uh_gap_height_le (ξ := t) (D := 0) hg hc₂ hε.le (mem_ball_zero_iff.2 htR)
      (by simp) (by nlinarith [sq_nonneg ‖t‖])
  have e : (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (ε + ‖t‖ ^ 2) = Real.sqrt (ε + ‖t‖ ^ 2) := by
    rw [Real.rpow_neg hD.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div, Real.div_sqrt]
  have hsR : Real.sqrt (ε + ‖t‖ ^ 2) ≤ R := by
    calc Real.sqrt (ε + ‖t‖ ^ 2) ≤ Real.sqrt (R ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [norm_nonneg t, mul_self_lt_mul_self (norm_nonneg t) ht4])
      _ = R := Real.sqrt_sq hR.le
  have hsh := section5_ts_rpow_shift (Real.sqrt_pos.2 hD) hsR hβ1 (by linarith)
  rw [Real.rpow_one, section5_ts_sqrt_rpow hD.le] at hsh
  calc _ ≤ Lg * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (ε + h 0 t - h 1 t) := h1
    _ ≤ Lg * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ((1 + 6 * c₂) * (ε + ‖t‖ ^ 2)) := by gcongr
    _ = Lg * (1 + 6 * c₂) * Real.sqrt (ε + ‖t‖ ^ 2) := by rw [← e]; ring
    _ ≤ Lg * (1 + 6 * c₂) * (max 1 R * (ε + ‖t‖ ^ 2) ^ (β / 2)) := by gcongr
    _ = _ := by ring

theorem section5_ts_assemble {n : ℕ} {R ε K Kg A₁ A₂ C β : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hK : 0 ≤ K) (hKg : 0 ≤ Kg) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hbd : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2), |V x| ≤ K)
    (hgrad : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ Kg * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)))
    (hsmall : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 16),
      |V x| ≤ A₁ * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (β / 2) ∧
      ‖fderiv ℝ V x‖ ≤ A₂ * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β - 1) / 2))
    (hC : max (max A₁ A₂) (max (max 1 (R / 16)⁻¹) (Kg * max 1 (R / 16)⁻¹)) ≤ C) :
    ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      |V x| ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (β / 2) ∧
      ‖fderiv ℝ V x‖ ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β - 1) / 2) := by
  intro x hx
  have hD : 0 < ε + ‖(Q (x - a)).fst‖ ^ 2 := by positivity
  by_cases hsm : ‖(Q (x - a)).fst‖ < R / 16
  · have hx16 : x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 16) :=
      ⟨trivial, hx.2.1, hx.2.2.1, hx.2.2.2.1, by rw [sub_zero]; exact hsm⟩
    obtain ⟨h1, h2⟩ := hsmall x hx16
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · gcongr
      exact (le_max_left _ _).trans ((le_max_left _ _).trans hC)
    · gcongr
      exact (le_max_right _ _).trans ((le_max_left _ _).trans hC)
  · rw [not_lt] at hsm
    have hR16 : (0 : ℝ) < R / 16 := by positivity
    obtain ⟨hf1, hf2⟩ := section5_ts_far_arith hR16
      (by nlinarith [mul_le_mul hsm hsm hR16.le (norm_nonneg _)] :
        (R / 16) ^ 2 ≤ ε + ‖(Q (x - a)).fst‖ ^ 2) hβ0 hβ1
    have hCm : max 1 (R / 16)⁻¹ ≤ C :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hC)
    have hCk : Kg * max 1 (R / 16)⁻¹ ≤ C :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hC)
    constructor
    · calc |V x| ≤ K := hbd x hx
        _ ≤ K * (max 1 (R / 16)⁻¹ * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (β / 2)) :=
            le_mul_of_one_le_right hK hf1
        _ = max 1 (R / 16)⁻¹ * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (β / 2) := by ring
        _ ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (β / 2) := by gcongr
    · calc ‖fderiv ℝ V x‖ ≤ Kg * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := hgrad x hx
        _ ≤ Kg * K * (max 1 (R / 16)⁻¹ * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β - 1) / 2)) := by
            gcongr
        _ = Kg * max 1 (R / 16)⁻¹ * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β - 1) / 2) := by ring
        _ ≤ C * K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((β - 1) / 2) := by gcongr

end PaperFormalization.Internal
