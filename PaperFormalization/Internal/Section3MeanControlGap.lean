module

public import PaperFormalization.Internal.Section3MeanControlChange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 3 mean control: gap patches in fibre coordinates

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

theorem section3MC_gap_eq {n : ℕ} {ε R : ℝ} {a : E n} {Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)}
    {h : Fin 2 → E (n - 1) → ℝ} {W : Set (E n)}
    (hW : W = section3GapSet univ a Q ε R h 0 R) (ξ : E (n - 1)) (s : ℝ) :
    section3GapSet W a Q ε R h ξ s = {x | x ∈ W ∧ (Q (x - a)).fst ∈ Metric.ball ξ s} := by
  ext x
  simp only [section3GapSet, mem_setOf_eq, Metric.mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨hx, _, _, _, hs⟩
    exact ⟨hx, hs⟩
  · rintro ⟨hx, hs⟩
    have hx' := hx
    rw [hW] at hx'
    exact ⟨hx, hx'.2.1, hx'.2.2.1, hx'.2.2.2.1, hs⟩

theorem section3MC_W_eq {n : ℕ} {ε R : ℝ} {a : E n} {Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)}
    {h : Fin 2 → E (n - 1) → ℝ} {W : Set (E n)}
    (hW : W = section3GapSet univ a Q ε R h 0 R) :
    {x | x ∈ section3GapSet univ a Q ε R h 0 R ∧ (Q (x - a)).fst ∈ Metric.ball 0 R} = W := by
  ext x
  rw [hW]
  simp only [mem_setOf_eq, Metric.mem_ball, dist_zero_right, and_iff_left_iff_imp]
  intro hx
  exact hx.2.1

/-- The fibre point of the flattening over `(t, z)`. -/
theorem section3MC_fibre_mem {n : ℕ} {ε R c₁ c₂ : ℝ} (hn : 2 ≤ n) (hε : 0 < ε)
    (hc₁ : 0 < c₁) (h : Fin 2 → E (n - 1) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {W : Set (E n)} (hW : W = section3GapSet univ a Q ε R h 0 R)
    {t : E (n - 1)} {z : ℝ} (ht : t ∈ Metric.ball 0 R) (hz : z ∈ Ioo (-ε) ε) :
    section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 (t, z))) ∈ W ∧
    (Q (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 (t, z))) - a)).fst = t := by
  have hmaps := section3C1_anchor_map_mapsTo hn hε hc₁ h hgeom a Q
  rw [section3C1_flatteningW_eq] at hmaps
  have hy : Q.symm (WithLp.toLp 2 (t, z)) ∈ section4FlatteningY Q ε R := by
    simp only [section4FlatteningY, mem_setOf_eq, LinearIsometryEquiv.apply_symm_apply,
      WithLp.toLp_fst, WithLp.toLp_snd]
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using ht, abs_lt.mpr hz⟩
  refine ⟨hW ▸ hmaps hy, ?_⟩
  rw [section4FlatteningMap_chart]
  simp

theorem section3MC_lintegral_le_avg {d : ℕ} {S : Set (E d)} (hS0 : volume S ≠ 0)
    (hS : volume S ≠ ⊤) {f : E d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict S)) :
    ∫⁻ x in S, ENNReal.ofReal |f x| ≤ volume S * section3AverageL2 S f := by
  let μ' : Measure (E d) := (volume S)⁻¹ • volume.restrict S
  have hprob : IsProbabilityMeasure μ' := by
    constructor
    simp only [μ', Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hS0 hS
  have h12 : eLpNorm f 1 μ' ≤ eLpNorm f 2 μ' := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hf' : AEStronglyMeasurable f μ' := hf.smul_measure _
  have h1 : eLpNorm f 1 μ' = (volume S)⁻¹ * ∫⁻ x in S, ENNReal.ofReal |f x| := by
    rw [eLpNorm_one_eq_lintegral_enorm hf', lintegral_smul_measure, smul_eq_mul]
    simp only [Real.enorm_eq_ofReal_abs]
  have hS' : section3AverageL2 S f = eLpNorm f 2 μ' := rfl
  rw [hS']
  have h3 : volume S * (volume S)⁻¹ = 1 := ENNReal.mul_inv_cancel hS0 hS
  calc ∫⁻ x in S, ENNReal.ofReal |f x| = (volume S * (volume S)⁻¹) *
        ∫⁻ x in S, ENNReal.ofReal |f x| := by rw [h3, one_mul]
    _ = volume S * eLpNorm f 1 μ' := by rw [h1, mul_assoc]
    _ ≤ volume S * eLpNorm f 2 μ' := by gcongr

theorem section3MC_ball_ratio {d : ℕ} (ξ : E d) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    volume (Metric.ball ξ (c * r)) = ENNReal.ofReal (c ^ d) * volume (Metric.ball ξ r) := by
  rw [Measure.addHaar_ball_of_pos volume ξ (mul_pos hc hr),
    Measure.addHaar_ball_of_pos volume ξ hr, finrank_euclideanSpace_fin, mul_pow,
    ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- Gap volumes and gap `L¹` norms in product fibre coordinates. -/
theorem section3MC_gap_lintegral {n : ℕ} {ε R c₁ c₂ : ℝ} (hn : 2 ≤ n) (hε : 0 < ε)
    (hc₁ : 0 < c₁) (h : Fin 2 → E (n - 1) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {W : Set (E n)} (hW : W = section3GapSet univ a Q ε R h 0 R)
    {ξ : E (n - 1)} {s : ℝ} (hball : Metric.ball ξ s ⊆ Metric.ball 0 R) (F : E n → ℝ≥0∞) :
    ∫⁻ x in section3GapSet W a Q ε R h ξ s, F x =
      ∫⁻ p, ENNReal.ofReal ((ε + h 0 p.1 - h 1 p.1) / (2 * ε)) *
        F (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p)))
        ∂((volume.restrict (Metric.ball ξ s)).prod (volume.restrict (Ioo (-ε) ε))) := by
  have hchg := section3MC_change hn hε hc₁ h hgeom a Q (A := Metric.ball ξ s)
    Metric.isOpen_ball.measurableSet hball
  have hset : {x | x ∈ section3GapSet univ a Q ε R h 0 R ∧ (Q (x - a)).fst ∈ Metric.ball ξ s} =
      section3GapSet W a Q ε R h ξ s := by
    rw [section3MC_gap_eq hW, hW]
  rw [← hset, hchg.2.2 F, Measure.prod_restrict]

/-- The volume of the `s`-gap is at most the maximal thickness times the tangential ball. -/
theorem section3MC_gap_volume_le {n : ℕ} {ε R c₁ c₂ K : ℝ} (hn : 2 ≤ n) (hε : 0 < ε)
    (hc₁ : 0 < c₁) (h : Fin 2 → E (n - 1) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {W : Set (E n)} (hW : W = section3GapSet univ a Q ε R h 0 R)
    {ξ : E (n - 1)} {s : ℝ} (hball : Metric.ball ξ s ⊆ Metric.ball 0 R)
    (hK : 0 ≤ K) (hthick : ∀ t ∈ Metric.ball ξ s, ε + h 0 t - h 1 t ≤ K) :
    volume (section3GapSet W a Q ε R h ξ s) ≤ ENNReal.ofReal K * volume (Metric.ball ξ s) := by
  have hv := section3MC_gap_lintegral hn hε hc₁ h hgeom a Q hW hball (fun _ => 1)
  simp only [lintegral_const, Measure.restrict_apply_univ, mul_one, one_mul] at hv
  rw [hv]
  have hmeas : (volume.restrict (Metric.ball ξ s)).prod (volume.restrict (Ioo (-ε) ε)) =
      ((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict
        (Metric.ball ξ s ×ˢ Ioo (-ε) ε) := Measure.prod_restrict _ _
  calc ∫⁻ p, ENNReal.ofReal ((ε + h 0 p.1 - h 1 p.1) / (2 * ε))
        ∂((volume.restrict (Metric.ball ξ s)).prod (volume.restrict (Ioo (-ε) ε)))
      ≤ ∫⁻ p, ENNReal.ofReal (K / (2 * ε))
        ∂((volume.restrict (Metric.ball ξ s)).prod (volume.restrict (Ioo (-ε) ε))) := by
        refine lintegral_mono_ae ?_
        rw [hmeas]
        filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo)]
          with p hp
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (hthick p.1 hp.1) (by linarith))
    _ = ENNReal.ofReal K * volume (Metric.ball ξ s) := by
        rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
          Measure.restrict_apply_univ, Real.volume_Ioo, show ε - -ε = 2 * ε by ring]
        rw [ENNReal.ofReal_div_of_pos (by linarith),
          mul_comm (volume (Metric.ball ξ s)), ← mul_assoc,
          ENNReal.div_mul_cancel (by simp; linarith) ENNReal.ofReal_ne_top]

end PaperFormalization.Internal
