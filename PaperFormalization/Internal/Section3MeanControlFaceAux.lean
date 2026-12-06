module

public import PaperFormalization.Internal.Section3MeanControlVolumeBound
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

/-! # Section 3 mean control: scalar helpers

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

theorem section3MC_holder_continuousOn {d : ℕ} {β : ℝ≥0} (hβ : 0 < β) {S : Set (E d)}
    {f : E d → ℝ} (hf : section3HolderSeminorm β S f < (⊤ : ℝ≥0∞)) : ContinuousOn f S := by
  have hmem : MemHolder β (fun x : S => f x) := eHolderNorm_lt_top.mp hf
  rw [continuousOn_iff_continuous_domRestrict]
  exact hmem.holderWith.continuous hβ

theorem section3MC_holder_pair {d : ℕ} {β : ℝ≥0} {S : Set (E d)} {f : E d → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : section3HolderSeminorm β S f ≤ ENNReal.ofReal M)
    {x y : E d} (hx : x ∈ S) (hy : y ∈ S) : |f x - f y| ≤ M * ‖x - y‖ ^ (β : ℝ) := by
  have hw := (section3HolderSeminorm_le_iff_holderWith β S f M hM).mp hf
  have := hw.dist_le ⟨x, hx⟩ ⟨y, hy⟩
  rw [Subtype.dist_eq, Real.dist_eq, dist_eq_norm] at this
  exact this

theorem section3MC_sqrt_bounds {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ Real.sqrt (1 + a ^ 2) ∧ Real.sqrt (1 + a ^ 2) ≤ 1 + a := by
  constructor
  · calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  · calc Real.sqrt (1 + a ^ 2) ≤ Real.sqrt ((1 + a) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + a := Real.sqrt_sq (by linarith)

/-- Pointwise bound for the face error term. -/
theorem section3MC_face_pointwise {tr0 tr1 g0 g1 g00 g10 s0 s1 φ m D0 D1 c₂ ρ Gr : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hc₂ : 0 ≤ c₂) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (hD0c : D0 ≤ c₂ * ρ) (hD1c : D1 ≤ c₂ * ρ)
    (hs0 : s0 = Real.sqrt (1 + D0 ^ 2)) (hs1 : s1 = Real.sqrt (1 + D1 ^ 2))
    (hD0' : D0 ≤ c₂) (hD1' : D1 ≤ c₂)
    (hG : |g00 - g0| + |g10 - g1| ≤ Gr) :
    |(tr0 - g0) * φ * s0 + (tr1 - g1) * φ * s1 - (m - (g00 + g10) / 2) * (φ * (s0 + s1))| ≤
      (1 + c₂) * (|tr0 - m| + |tr1 - m|) + c₂ * ρ * |g00 - g10| + (1 + c₂) * Gr := by
  obtain ⟨hs0l, hs0u⟩ := section3MC_sqrt_bounds hD0
  obtain ⟨hs1l, hs1u⟩ := section3MC_sqrt_bounds hD1
  rw [← hs0] at hs0l hs0u
  rw [← hs1] at hs1l hs1u
  have hs0c : s0 ≤ 1 + c₂ := by linarith
  have hs1c : s1 ≤ 1 + c₂ := by linarith
  have hds : |s0 - s1| ≤ c₂ * ρ := by
    rw [abs_le]; constructor <;> linarith
  have hkey : (tr0 - g0) * φ * s0 + (tr1 - g1) * φ * s1 - (m - (g00 + g10) / 2) * (φ * (s0 + s1)) =
      φ * ((tr0 - m) * s0 + (tr1 - m) * s1 + (g10 - g00) / 2 * (s0 - s1) +
        (g00 - g0) * s0 + (g10 - g1) * s1) := by ring
  rw [hkey, abs_mul, abs_of_nonneg hφ0]
  have hin : |(tr0 - m) * s0 + (tr1 - m) * s1 + (g10 - g00) / 2 * (s0 - s1) +
        (g00 - g0) * s0 + (g10 - g1) * s1| ≤
      (1 + c₂) * (|tr0 - m| + |tr1 - m|) + c₂ * ρ * |g00 - g10| + (1 + c₂) * Gr := by
    have e1 : |(tr0 - m) * s0| ≤ |tr0 - m| * (1 + c₂) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s0)]
      exact mul_le_mul_of_nonneg_left hs0c (abs_nonneg _)
    have e2 : |(tr1 - m) * s1| ≤ |tr1 - m| * (1 + c₂) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s1)]
      exact mul_le_mul_of_nonneg_left hs1c (abs_nonneg _)
    have e3 : |(g10 - g00) / 2 * (s0 - s1)| ≤ |g00 - g10| * (c₂ * ρ) := by
      rw [abs_mul, abs_div, abs_two, abs_sub_comm g10 g00]
      have : |g00 - g10| / 2 ≤ |g00 - g10| := by linarith [abs_nonneg (g00 - g10)]
      calc |g00 - g10| / 2 * |s0 - s1| ≤ |g00 - g10| * (c₂ * ρ) :=
            mul_le_mul this hds (abs_nonneg _) (abs_nonneg _)
        _ = _ := rfl
    have e4 : |(g00 - g0) * s0| ≤ |g00 - g0| * (1 + c₂) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s0)]
      exact mul_le_mul_of_nonneg_left hs0c (abs_nonneg _)
    have e5 : |(g10 - g1) * s1| ≤ |g10 - g1| * (1 + c₂) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s1)]
      exact mul_le_mul_of_nonneg_left hs1c (abs_nonneg _)
    have htri := abs_add_le ((tr0 - m) * s0 + (tr1 - m) * s1 + (g10 - g00) / 2 * (s0 - s1) +
      (g00 - g0) * s0) ((g10 - g1) * s1)
    have htri2 := abs_add_le ((tr0 - m) * s0 + (tr1 - m) * s1 + (g10 - g00) / 2 * (s0 - s1))
      ((g00 - g0) * s0)
    have htri3 := abs_add_le ((tr0 - m) * s0 + (tr1 - m) * s1) ((g10 - g00) / 2 * (s0 - s1))
    have htri4 := abs_add_le ((tr0 - m) * s0) ((tr1 - m) * s1)
    have hGc := mul_le_mul_of_nonneg_left hG (by linarith : (0 : ℝ) ≤ 1 + c₂)
    nlinarith [abs_nonneg (g00 - g0), abs_nonneg (g10 - g1)]
  calc φ * |(tr0 - m) * s0 + (tr1 - m) * s1 + (g10 - g00) / 2 * (s0 - s1) +
        (g00 - g0) * s0 + (g10 - g1) * s1| ≤ 1 * ((1 + c₂) * (|tr0 - m| + |tr1 - m|) +
          c₂ * ρ * |g00 - g10| + (1 + c₂) * Gr) :=
        mul_le_mul hφ1 hin (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Lower bound for the normalizing integral `∫ φ (s₀ + s₁)`. -/
theorem section3MC_phi_lower {d : ℕ} {R r : ℝ} {ξ : E d} (hr : 0 < r)
    (hball : Metric.ball ξ r ⊆ Metric.ball 0 R) {φ s₀ s₁ : E d → ℝ}
    (hI : IntegrableOn (fun t => φ t * (s₀ t + s₁ t)) (Metric.ball 0 R))
    (hnn : ∀ t ∈ Metric.ball (0 : E d) R, 0 ≤ φ t * (s₀ t + s₁ t))
    (hone : ∀ t ∈ Metric.ball ξ (r / 4), 2 ≤ φ t * (s₀ t + s₁ t)) :
    2 * (1 / 4 : ℝ) ^ d * (volume (Metric.ball ξ r)).toReal ≤
      ∫ t in Metric.ball 0 R, φ t * (s₀ t + s₁ t) := by
  have hsub : Metric.ball ξ (r / 4) ⊆ Metric.ball 0 R :=
    (Metric.ball_subset_ball (by linarith)).trans hball
  have hvol : volume (Metric.ball ξ (r / 4)) =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ d) * volume (Metric.ball ξ r) := by
    rw [show r / 4 = (1 / 4) * r by ring]
    exact section3MC_ball_ratio ξ hr (by norm_num)
  calc 2 * (1 / 4 : ℝ) ^ d * (volume (Metric.ball ξ r)).toReal =
        ∫ t in Metric.ball ξ (r / 4), (2 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)]
        ring
    _ ≤ ∫ t in Metric.ball ξ (r / 4), φ t * (s₀ t + s₁ t) :=
        setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hI.mono_set hsub)
          Metric.isOpen_ball.measurableSet hone
    _ ≤ ∫ t in Metric.ball 0 R, φ t * (s₀ t + s₁ t) :=
        setIntegral_mono_set hI
          (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with t ht
              exact hnn t ht)
          (Filter.Eventually.of_forall hsub)

/-- The fibre oscillation integral is controlled by the averaged `L²` norm on `N₂`. -/
theorem section3MC_lambda_bound {n : ℕ} {ε R c₁ c₂ κ₁ r m : ℝ} (hn : 2 ≤ n) (hε : 0 < ε)
    (hc₁ : 0 < c₁) (h : Fin 2 → E (n - 1) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {W : Set (E n)} (hW : W = section3GapSet univ a Q ε R h 0 R)
    {ξ : E (n - 1)} (hball : Metric.ball ξ r ⊆ Metric.ball 0 R)
    (hthick : ∀ t ∈ Metric.ball ξ r, κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t)
    {f : E n → ℝ} :
    ENNReal.ofReal (κ₁ * r ^ 2 / (2 * ε)) *
        ∫⁻ p, ENNReal.ofReal |f (section4FlatteningMap ε (h 0) (h 1) a Q
          (Q.symm (WithLp.toLp 2 p))) - m| ∂((volume.restrict (Metric.ball ξ r)).prod
            (volume.restrict (Ioo (-ε) ε))) ≤
      ∫⁻ x in section3GapSet W a Q ε R h ξ r, ENNReal.ofReal |f x - m| := by
  rw [section3MC_gap_lintegral hn hε hc₁ h hgeom a Q hW hball,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeas : (volume.restrict (Metric.ball ξ r)).prod (volume.restrict (Ioo (-ε) ε)) =
      ((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict
        (Metric.ball ξ r ×ˢ Ioo (-ε) ε) := Measure.prod_restrict _ _
  refine lintegral_mono_ae ?_
  rw [hmeas]
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo)]
    with p hp
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (hthick p.1 hp.1) (by linarith))) zero_le

/-- Final arithmetic: dividing the tested identity by `∫ φ (s₀ + s₁)`. -/
theorem section3MC_core_arith {γ Φ vB q dm a₁ a₂ a₃ a₄ a₅ a₆ L rS J Gβ : ℝ}
    (hγ : 0 < γ) (hvB : 0 < vB) (hq : 0 < q) (hΦ : q * vB ≤ Φ)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (ha₅ : 0 ≤ a₅) (ha₆ : 0 ≤ a₆)
    (hL : 0 ≤ L) (hrS : 0 ≤ rS) (hJ : 0 ≤ J) (hGβ : 0 ≤ Gβ)
    (hmain : |dm| * Φ ≤ vB * (γ * (a₁ * L + a₂ * rS) + a₃ * L + a₄ * rS + a₅ * J + a₆ * Gβ)) :
    |dm| ≤ q⁻¹ * (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) * (1 + γ) * (L + J + Gβ + rS) := by
  set K := a₁ + a₂ + a₃ + a₄ + a₅ + a₆
  set Z := L + J + Gβ + rS
  have hK1 : a₁ ≤ K := by simp only [K]; linarith
  have hK2 : a₂ ≤ K := by simp only [K]; linarith
  have hK3 : a₃ ≤ K := by simp only [K]; linarith
  have hK4 : a₄ ≤ K := by simp only [K]; linarith
  have hK5 : a₅ ≤ K := by simp only [K]; linarith
  have hK6 : a₆ ≤ K := by simp only [K]; linarith
  have hbr : γ * (a₁ * L + a₂ * rS) + a₃ * L + a₄ * rS + a₅ * J + a₆ * Gβ ≤
      K * (1 + γ) * Z := by
    have e1 : a₁ * L ≤ K * L := mul_le_mul_of_nonneg_right hK1 hL
    have e2 : a₂ * rS ≤ K * rS := mul_le_mul_of_nonneg_right hK2 hrS
    have e3 : a₃ * L ≤ K * L := mul_le_mul_of_nonneg_right hK3 hL
    have e4 : a₄ * rS ≤ K * rS := mul_le_mul_of_nonneg_right hK4 hrS
    have e5 : a₅ * J ≤ K * J := mul_le_mul_of_nonneg_right hK5 hJ
    have e6 : a₆ * Gβ ≤ K * Gβ := mul_le_mul_of_nonneg_right hK6 hGβ
    have eγ : γ * (a₁ * L + a₂ * rS) ≤ γ * (K * L + K * rS) :=
      mul_le_mul_of_nonneg_left (by linarith) hγ.le
    have hK0 : 0 ≤ K := by simp only [K]; linarith
    have hKZ : 0 ≤ K * J + K * Gβ + γ * (K * J + K * Gβ) := by positivity
    nlinarith
  have hΦpos : 0 < Φ := lt_of_lt_of_le (mul_pos hq hvB) hΦ
  have hK0 : 0 ≤ K := by simp only [K]; linarith
  have hZ0 : 0 ≤ Z := by simp only [Z]; linarith
  have h1 : |dm| * (q * vB) ≤ vB * (K * (1 + γ) * Z) :=
    (mul_le_mul_of_nonneg_left hΦ (abs_nonneg _)).trans
      (hmain.trans (mul_le_mul_of_nonneg_left hbr hvB.le))
  have h2 : |dm| * q ≤ K * (1 + γ) * Z := by
    have : vB * (|dm| * q) ≤ vB * (K * (1 + γ) * Z) := by
      calc vB * (|dm| * q) = |dm| * (q * vB) := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_left this hvB
  rw [show q⁻¹ * K * (1 + γ) * Z = (K * (1 + γ) * Z) / q by field_simp]
  rw [le_div_iff₀ hq]
  exact h2

end PaperFormalization.Internal
