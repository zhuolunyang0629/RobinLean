module

public import PaperFormalization.Internal.Section5UHPatchDecayPush
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! # Section 5 (Lemma 5.5): the vertical parametrisation and patch volumes

`section5_pd_X_inverse`: every point of a gap patch is `X (π x) z` for some `z ∈ (-ε, ε)`, where `X` is
the vertical parametrisation of the flattening of Section 4. `section5_pd_patch_volume_ge`: lower volume bound of
the region under a thin legal patch. `section5_pd_patch_volume_ne_top`: doubled legal patches have
finite volume. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Inverse of the vertical parametrisation of the gap used by the flattening map `X` of Section 4. -/
theorem section5_pd_X_inverse {n : ℕ} {R c₁ c₂ ε : ℝ} (hc₁ : 0 < c₁) (hε : 0 < ε)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {ξ : EuclideanSpace ℝ (Fin (n - 1))} {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ section3GapSet Set.univ a Q ε R h ξ s) :
    ∃ z ∈ Set.Ioo (-ε) ε, a + Q.symm (WithLp.toLp 2 ((Q (x - a)).fst,
      -ε / 2 + h 1 (Q (x - a)).fst +
        (ε + h 0 (Q (x - a)).fst - h 1 (Q (x - a)).fst) * (z + ε) / (2 * ε))) = x := by
  obtain ⟨-, hxR, hx1, hx2, -⟩ := hx
  set t := (Q (x - a)).fst with ht
  set s' := (Q (x - a)).snd with hs
  have htR : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := mem_ball_zero_iff.mpr hxR
  set δ := ε + h 0 t - h 1 t with hδ
  have hδpos : 0 < δ := by
    have h1 := hg.2.1 t htR
    have h2 : 0 ≤ c₁ * ‖t‖ ^ 2 := by positivity
    rw [hδ]
    linarith
  have hnum : 0 < s' + ε / 2 - h 1 t := by linarith
  have hnum2 : s' + ε / 2 - h 1 t < δ := by
    rw [hδ]
    linarith
  refine ⟨(s' + ε / 2 - h 1 t) * (2 * ε) / δ - ε, ⟨?_, ?_⟩, ?_⟩
  · have : 0 < (s' + ε / 2 - h 1 t) * (2 * ε) / δ := by positivity
    linarith
  · have : (s' + ε / 2 - h 1 t) * (2 * ε) / δ < 2 * ε := by
      rw [div_lt_iff₀ hδpos]
      calc (s' + ε / 2 - h 1 t) * (2 * ε) < δ * (2 * ε) :=
            mul_lt_mul_of_pos_right hnum2 (by positivity)
        _ = 2 * ε * δ := by ring
    linarith
  · have hsnd : -ε / 2 + h 1 t + δ * ((s' + ε / 2 - h 1 t) * (2 * ε) / δ - ε + ε) / (2 * ε) =
        s' := by
      have hδne := hδpos.ne'
      have hεne := hε.ne'
      field_simp
      ring
    rw [hsnd]
    have hQ : WithLp.toLp 2 (t, s') = Q (x - a) := rfl
    rw [hQ, LinearIsometryEquiv.symm_apply_apply]
    abel

/-- Volume lower bound for the region under a thin legal patch. -/
theorem section5_pd_patch_volume_ge {d : ℕ} {R c₁ c₂ ε : ℝ} (hc₁ : 0 < c₁) (hε : 0 < ε)
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ + section3Scale ε ξ < R) :
    ENNReal.ofReal (min 1 c₁ / 4 * (ε + ‖ξ‖ ^ 2)) * volume (Metric.ball ξ (section3Scale ε ξ)) ≤
      volume (regionBetween (fun t => -ε / 2 + h 1 t) (fun t => ε / 2 + h 0 t)
          {t | ‖t‖ < R ∧ ‖t - ξ‖ < section3Scale ε ξ}) := by
  obtain ⟨hr0, hr2, -, -⟩ := section5_pd_scale hε ξ
  rw [section5_uh_regionBetween_volume hg]
  have hS : {t : EuclideanSpace ℝ (Fin d) | ‖t‖ < R ∧ ‖t - ξ‖ < section3Scale ε ξ} =
      Metric.ball ξ (section3Scale ε ξ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
    constructor
    · exact fun ht => ht.2
    · intro ht
      refine ⟨?_, ht⟩
      have := norm_le_norm_add_norm_sub' t ξ
      linarith
  rw [hS, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_ball fun t ht => ENNReal.ofReal_le_ofReal ?_
  have htξ : ‖t - ξ‖ ≤ section3Scale ε ξ := by
    rw [Metric.mem_ball, dist_eq_norm] at ht
    exact ht.le
  have htR : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' t ξ
    linarith
  have hge := section5_uh_gap_height_ge hg hε.le htR
  have h4 : 4 * section3Scale ε ξ ^ 2 < ε + ‖ξ‖ ^ 2 := by
    have : 0 < section3Scale ε ξ ^ 2 := by positivity
    linarith
  have hw := section5_uh_weight_lower hε.le htξ h4
  have hm : 0 < min 1 c₁ := lt_min one_pos hc₁
  have e1 := mul_le_mul_of_nonneg_left hw hm.le
  linarith

/-- The doubled legal patch has finite volume. -/
theorem section5_pd_patch_volume_ne_top {n : ℕ} {R c₁ c₂ ε : ℝ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (hc₂ : 0 < c₂) (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    volume (section3GapSet Set.univ a Q ε R h ξ (2 * section3Scale ε ξ)) ≠ ∞ := by
  obtain ⟨c, hc⟩ := section5_pd_gap_push a Q
  have h1 := (hc ε R h ξ (2 * section3Scale ε ξ)).2 (fun _ => 1) _ aemeasurable_const
    (fun t htR htξ => section5_pd_height_bound hg hc₂ hε t htR htξ)
  simp only [setLIntegral_one] at h1
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)) h1

end PaperFormalization.Internal
