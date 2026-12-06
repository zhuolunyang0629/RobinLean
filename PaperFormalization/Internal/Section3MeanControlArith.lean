module

public import PaperFormalization.Internal.Section3MeanControlFace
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

/-! # Section 3 mean control: oscillation integral and arithmetic

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Shared a.e. facts on a legal patch: the patch is open, the weak gradient is the classical
gradient of `v`, both identities hold a.e. on the product fibre chart, and fibres over
`B'(ξ, 2r)` lie in the patch. -/
theorem section3MC_patch_ae {n : ℕ} {ε R c₁ c₂ r : ℝ} (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (W : TopologicalSpace.Opens (E n))
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    (u : PaperFormalization.Sobolev.h1_subspace W) {ξ : E (n - 1)}
    (hball2 : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R) {v : E n → ℝ}
    (hv : ContDiffOn ℝ 1 v (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)))
    (hvu : v =ᵐ[volume.restrict (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))]
      u.val.fst) :
    IsOpen (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)) ∧
    (∀ᵐ p ∂(volume.restrict (Metric.ball (0 : E (n - 1)) R)).prod
        (volume.restrict (Ioo (-ε) ε)),
      section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p)) ∈
          section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r) →
        u.val.snd (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))) =
          gradient v (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p)))) ∧
    (∀ᵐ p ∂(volume.restrict (Metric.ball (0 : E (n - 1)) R)).prod
        (volume.restrict (Ioo (-ε) ε)),
      section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p)) ∈
          section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r) →
        v (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p))) =
          u.val.fst (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 p)))) ∧
    (∀ t ∈ Metric.ball ξ (2 * r), ∀ z ∈ Ioo (-ε) ε,
      section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 (t, z))) ∈
        section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)) := by
  obtain ⟨hN₂open, hgrad⟩ := section3MC_grad_ae W hW u ξ (2 * r) hv hvu
  have hN₂eq := section3MC_gap_eq hW ξ (2 * r)
  refine ⟨hN₂open, ?_, ?_, ?_⟩
  · exact section3MC_ae_transfer hn hε hR hc₁ hc₂ h hgeom a Q W hW
      (P := fun x => x ∈ section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r) →
        u.val.snd x = gradient v x)
      (ae_restrict_of_ae ((ae_restrict_iff' hN₂open.measurableSet).mp hgrad))
  · exact section3MC_ae_transfer hn hε hR hc₁ hc₂ h hgeom a Q W hW
      (P := fun x => x ∈ section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r) → v x = u.val.fst x)
      (ae_restrict_of_ae ((ae_restrict_iff' hN₂open.measurableSet).mp hvu))
  · intro t ht z hz
    obtain ⟨hXW, hXt⟩ := section3MC_fibre_mem hn hε hc₁ h hgeom a Q hW (hball2 ht) hz
    rw [hN₂eq]
    exact ⟨hXW, by rw [hXt]; exact ht⟩

/-- The fibre oscillation integral on a legal patch is finite and bounded by the averaged `L²`
oscillation on `N₂`. -/
theorem section3MC_patch_lambda {n : ℕ} {ε R c₁ c₂ r κ₁ κ₂ m : ℝ} (hn : 2 ≤ n)
    (hε : 0 < ε) (hc₁ : 0 < c₁) (hr : 0 < r) (hκ₁ : 0 < κ₁)
    (h : Fin 2 → E (n - 1) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (W : TopologicalSpace.Opens (E n))
    (hb : Bornology.IsBounded (W : Set (E n)))
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    (u : PaperFormalization.Sobolev.h1_subspace W) {ξ : E (n - 1)}
    (hball2 : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2)
    (hN₂pos : volume (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)) ≠ 0)
    (hLne : section3AverageL2 (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))
      (fun x => u.val.fst x - m) ≠ ⊤) :
    (∫⁻ p, ENNReal.ofReal |u.val.fst (section4FlatteningMap ε (h 0) (h 1) a Q
        (Q.symm (WithLp.toLp 2 p))) - m| ∂((volume.restrict (Metric.ball ξ r)).prod
          (volume.restrict (Ioo (-ε) ε)))) ≠ ⊤ ∧
    κ₁ * r ^ 2 / (2 * ε) * (∫⁻ p, ENNReal.ofReal |u.val.fst (section4FlatteningMap ε (h 0)
        (h 1) a Q (Q.symm (WithLp.toLp 2 p))) - m| ∂((volume.restrict (Metric.ball ξ r)).prod
          (volume.restrict (Ioo (-ε) ε)))).toReal ≤
      κ₂ * r ^ 2 * ((2 : ℝ) ^ (n - 1) * (volume (Metric.ball ξ r)).toReal) *
        (section3AverageL2 (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))
          (fun x => u.val.fst x - m)).toReal := by
  set N₂ := section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r) with hN₂
  set LE := section3AverageL2 N₂ (fun x => u.val.fst x - m) with hLE
  set ΛU := ∫⁻ p, ENNReal.ofReal |u.val.fst (section4FlatteningMap ε (h 0) (h 1) a Q
    (Q.symm (WithLp.toLp 2 p))) - m| ∂((volume.restrict (Metric.ball ξ r)).prod
      (volume.restrict (Ioo (-ε) ε))) with hΛU
  have hB2 : Metric.ball ξ r ⊆ Metric.ball ξ (2 * r) := Metric.ball_subset_ball (by linarith)
  have hball : Metric.ball ξ r ⊆ Metric.ball 0 R := hB2.trans hball2
  have hW' : (W : Set (E n)) = section3GapSet Set.univ a Q ε R h 0 R := hW
  have hN₂W : N₂ ⊆ (W : Set (E n)) := fun x hx => hx.1
  have hN₂fin : volume N₂ ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hN₂W) hb.measure_lt_top).ne
  have hLavg := section3MC_lintegral_le_avg hN₂pos hN₂fin (f := fun x => u.val.fst x - m)
    (((Lp.aestronglyMeasurable u.val.fst).mono_measure
      (Measure.restrict_mono hN₂W le_rfl)).sub aestronglyMeasurable_const)
  have hNsub : section3GapSet (W : Set (E n)) a Q ε R h ξ r ⊆ N₂ := fun x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, by linarith [hx.2.2.2.2]⟩
  have hΛb := section3MC_lambda_bound (m := m) (κ₁ := κ₁) (f := u.val.fst) hn hε hc₁ h hgeom
    a Q hW' hball (fun t ht => (hthick t (hB2 ht)).1)
  have hκ₂r : 0 ≤ κ₂ * r ^ 2 := by
    obtain ⟨t, ht⟩ : (Metric.ball ξ (2 * r)).Nonempty := ⟨ξ, Metric.mem_ball_self (by linarith)⟩
    have e := hthick t ht
    nlinarith [mul_pos hκ₁ (pow_pos hr 2)]
  have hvolN₂ := section3MC_gap_volume_le hn hε hc₁ h hgeom a Q hW' hball2 hκ₂r
    (fun t ht => (hthick t ht).2)
  have hball2r : volume (Metric.ball ξ (2 * r)) =
      ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) * volume (Metric.ball ξ r) :=
    section3MC_ball_ratio ξ hr (by norm_num)
  have hΛE : ENNReal.ofReal (κ₁ * r ^ 2 / (2 * ε)) * ΛU ≤
      ENNReal.ofReal (κ₂ * r ^ 2) * (ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) *
        volume (Metric.ball ξ r)) * LE := by
    refine hΛb.trans ((lintegral_mono_set hNsub).trans (hLavg.trans ?_))
    rw [← hball2r]
    exact mul_le_mul_of_nonneg_right hvolN₂ zero_le
  have hRHSne : ENNReal.ofReal (κ₂ * r ^ 2) * (ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) *
      volume (Metric.ball ξ r)) * LE ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)) hLne
  have hcoef : 0 < κ₁ * r ^ 2 / (2 * ε) := by positivity
  have hΛne : ΛU ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoef).ne'] at hΛE
    exact hRHSne (top_le_iff.mp hΛE)
  refine ⟨hΛne, ?_⟩
  have := ENNReal.toReal_mono hRHSne hΛE
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef.le, ENNReal.toReal_ofReal hκ₂r,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 1))] using this

/-- The final real arithmetic of the mean control: from the tested identity, the volume and
face estimates, the oscillation bound and the lower bound of the normalizing integral. -/
theorem section3MC_final_arith {n : ℕ} {γ ε r R κ₁ κ₂ c₂ M₁ M₂ L Sr G₀ G₁ vB Λr Φ VOL Err dm
    Δ : ℝ} {β : ℝ≥0} (hβ1 : β < 1) (hγ0 : 0 < γ) (hε : 0 < ε) (hr : 0 < r) (hR : 0 < R)
    (hrR : r ≤ R / 2)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 ≤ κ₂) (hc₂ : 0 < c₂) (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂) (hL0 : 0 ≤ L)
    (hSr0 : 0 ≤ Sr) (hG₀0 : 0 ≤ G₀) (hG₁0 : 0 ≤ G₁) (hvB0 : 0 < vB) (hΛr0 : 0 ≤ Λr)
    (hdmΦ : |dm| * Φ ≤ γ * |VOL| + |Err|)
    (hVr : |VOL| ≤ ((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) / (2 * ε) * Λr +
      ((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * r ^ 2 * Sr * vB)
    (hFr : |Err| ≤ (1 + c₂) / ε * Λr + (2 * (1 + c₂) * κ₂ * r ^ 2 * Sr + 5 * c₂ * r * |Δ| +
      (1 + c₂) * ((G₀ + G₁) * (5 * r) ^ (β : ℝ))) * vB)
    (hΛ : κ₁ * r ^ 2 / (2 * ε) * Λr ≤ κ₂ * r ^ 2 * ((2 : ℝ) ^ (n - 1) * vB) * L)
    (hΦ : 2 * (1 / 4 : ℝ) ^ (n - 1) * vB ≤ Φ) :
    |dm| ≤ (2 * (1 / 4 : ℝ) ^ (n - 1))⁻¹ *
      (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        ((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * (R / 2) + 2 * (1 + c₂) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        2 * (1 + c₂) * κ₂ * (R / 2) + 5 * c₂ + 5 * (1 + c₂)) * (1 + γ) *
      (L + r * |Δ| + r ^ (β : ℝ) * (G₀ + G₁) + r * Sr) := by
  set d : ℝ := ((n - 1 : ℕ) : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set A₃ : ℝ := κ₂ / κ₁ * 2 ^ (n - 1) with hA₃
  have hA₃0 : 0 ≤ A₃ := by rw [hA₃]; positivity
  have hεne : ε ≠ 0 := hε.ne'
  have hκ₁ne : κ₁ ≠ 0 := hκ₁.ne'
  have hcoef : 0 < κ₁ * r ^ 2 / (2 * ε) := by positivity
  have hΛ' : Λr ≤ 2 * ε * A₃ * vB * L := by
    have h1 : κ₁ * r ^ 2 / (2 * ε) * Λr ≤ κ₁ * r ^ 2 / (2 * ε) * (2 * ε * A₃ * vB * L) := by
      calc _ ≤ κ₂ * r ^ 2 * ((2 : ℝ) ^ (n - 1) * vB) * L := hΛ
        _ = κ₁ * r ^ 2 / (2 * ε) * (2 * ε * A₃ * vB * L) := by
          rw [hA₃]
          field_simp
          try ring
    exact le_of_mul_le_mul_left h1 hcoef
  have hr2 : r ^ 2 ≤ R / 2 * r := by nlinarith
  have e5 : d * (M₂ * κ₂ + 10 * c₂ * M₁) / (2 * ε) * Λr ≤
      d * (M₂ * κ₂ + 10 * c₂ * M₁) * A₃ * vB * L := by
    calc _ ≤ d * (M₂ * κ₂ + 10 * c₂ * M₁) / (2 * ε) * (2 * ε * A₃ * vB * L) :=
          mul_le_mul_of_nonneg_left hΛ' (by positivity)
      _ = d * (M₂ * κ₂ + 10 * c₂ * M₁) * A₃ * vB * L := by
          field_simp
          try ring
  have e6 : d * (15 * c₂ * M₁ * κ₂) * r ^ 2 * Sr * vB ≤
      d * (15 * c₂ * M₁ * κ₂) * (R / 2) * (r * Sr) * vB := by
    calc _ = (d * (15 * c₂ * M₁ * κ₂) * Sr * vB) * r ^ 2 := by ring
      _ ≤ (d * (15 * c₂ * M₁ * κ₂) * Sr * vB) * (R / 2 * r) :=
          mul_le_mul_of_nonneg_left hr2 (by positivity)
      _ = _ := by ring
  have e7 : (1 + c₂) / ε * Λr ≤ 2 * (1 + c₂) * A₃ * vB * L := by
    calc _ ≤ (1 + c₂) / ε * (2 * ε * A₃ * vB * L) :=
          mul_le_mul_of_nonneg_left hΛ' (by positivity)
      _ = 2 * (1 + c₂) * A₃ * vB * L := by
          field_simp
          try ring
  have h5β : (5 * r) ^ (β : ℝ) ≤ 5 * r ^ (β : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    gcongr
    calc (5 : ℝ) ^ (β : ℝ) ≤ 5 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hβ1.le)
      _ = 5 := Real.rpow_one 5
  have e8 : 2 * (1 + c₂) * κ₂ * r ^ 2 * Sr + 5 * c₂ * r * |Δ| +
      (1 + c₂) * ((G₀ + G₁) * (5 * r) ^ (β : ℝ)) ≤
      2 * (1 + c₂) * κ₂ * (R / 2) * (r * Sr) + 5 * c₂ * (r * |Δ|) +
        5 * (1 + c₂) * (r ^ (β : ℝ) * (G₀ + G₁)) := by
    have f1 : 2 * (1 + c₂) * κ₂ * r ^ 2 * Sr ≤ 2 * (1 + c₂) * κ₂ * (R / 2) * (r * Sr) := by
      calc _ = (2 * (1 + c₂) * κ₂ * Sr) * r ^ 2 := by ring
        _ ≤ (2 * (1 + c₂) * κ₂ * Sr) * (R / 2 * r) :=
            mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = _ := by ring
    have f3 : (1 + c₂) * ((G₀ + G₁) * (5 * r) ^ (β : ℝ)) ≤
        5 * (1 + c₂) * (r ^ (β : ℝ) * (G₀ + G₁)) := by
      calc _ = ((1 + c₂) * (G₀ + G₁)) * (5 * r) ^ (β : ℝ) := by ring
        _ ≤ ((1 + c₂) * (G₀ + G₁)) * (5 * r ^ (β : ℝ)) :=
            mul_le_mul_of_nonneg_left h5β (by positivity)
        _ = _ := by ring
    linarith [f1, f3]
  have hmain : |dm| * Φ ≤ vB * (γ * (d * (M₂ * κ₂ + 10 * c₂ * M₁) * A₃ * L +
      d * (15 * c₂ * M₁ * κ₂) * (R / 2) * (r * Sr)) + 2 * (1 + c₂) * A₃ * L +
      2 * (1 + c₂) * κ₂ * (R / 2) * (r * Sr) + 5 * c₂ * (r * |Δ|) +
      5 * (1 + c₂) * (r ^ (β : ℝ) * (G₀ + G₁))) := by
    have hγV := mul_le_mul_of_nonneg_left (hVr.trans (add_le_add e5 e6)) hγ0.le
    have hE := hFr.trans (add_le_add e7 (mul_le_mul_of_nonneg_right e8 hvB0.le))
    calc |dm| * Φ ≤ γ * |VOL| + |Err| := hdmΦ
      _ ≤ γ * (d * (M₂ * κ₂ + 10 * c₂ * M₁) * A₃ * vB * L +
            d * (15 * c₂ * M₁ * κ₂) * (R / 2) * (r * Sr) * vB) +
          (2 * (1 + c₂) * A₃ * vB * L + (2 * (1 + c₂) * κ₂ * (R / 2) * (r * Sr) +
            5 * c₂ * (r * |Δ|) + 5 * (1 + c₂) * (r ^ (β : ℝ) * (G₀ + G₁))) * vB) :=
          add_le_add hγV hE
      _ = _ := by ring
  have hcore := section3MC_core_arith (q := 2 * (1 / 4 : ℝ) ^ (n - 1)) hγ0 hvB0 (by positivity)
    hΦ (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hL0 (by positivity) (by positivity) (by positivity) hmain
  exact hcore.trans_eq (by rw [hA₃])

end PaperFormalization.Internal
