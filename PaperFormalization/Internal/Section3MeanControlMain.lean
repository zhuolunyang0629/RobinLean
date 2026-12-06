module

public import PaperFormalization.Internal.Section3MeanControlIdentity
public import PaperFormalization.Frozen.Section3Mean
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

/-! # Section 3 mean control on one legal patch

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- The mean control on one legal patch (finite case, test function given). -/
theorem section3MC_mp_core {n : ℕ} (hn : 2 ≤ n) {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {γ₀ R c₁ c₂ κ₁ κ₂ M₁ M₂ γ ε r : ℝ} {ξ : E (n - 1)} (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hγ : γ₀ ≤ γ) (hε : 0 < ε) {φ : E (n - 1) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Metric.closedBall ξ (r / 2))
    (hφsB : tsupport φ ⊆ Metric.ball ξ r) (hφ01 : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1)
    (hφM₁ : ∀ t w, |fderiv ℝ φ t w| ≤ M₁ / r * ‖w‖)
    (hφM₂ : ∀ t w, |fderiv ℝ (fun t => fderiv ℝ φ t w) t w| ≤ M₂ / r ^ 2 * ‖w‖ ^ 2)
    {a : E n} {Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)} {h : Fin 2 → E (n - 1) → ℝ}
    (hgeom : section3_graph_geometry R c₁ c₂ h) {W : TopologicalSpace.Opens (E n)}
    (hb : Bornology.IsBounded (W : Set (E n)))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R) {g : Fin 2 → E (n - 1) → ℝ}
    {u : PaperFormalization.Sobolev.h1_subspace W}
    (hg : ∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (⊤ : ℝ≥0∞))
    (hrob : section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u)
    (hφR : ∀ x : E n, ‖(Q (x - a)).fst‖ = R → φ (Q (x - a)).fst = 0)
    {S : Set (E (n - 1))} (hr : 0 < r) (hξ4 : ‖ξ‖ ≤ 4 * r)
    (hrR : r ≤ R / 2) (hball2 : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (h0S : (0 : E (n - 1)) ∈ S) (hballS : Metric.ball ξ (2 * r) ⊆ S)
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2)
    (hN₂pos : volume (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)) ≠ 0)
    (hΦ : 2 * (1 / 4 : ℝ) ^ (n - 1) * (volume (Metric.ball ξ r)).toReal ≤
      ∫ t in Metric.ball 0 R, φ t * (Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) +
        Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2)))
    {v : E n → ℝ} (hv : ContDiffOn ℝ 1 v (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)))
    (hvu : v =ᵐ[volume.restrict (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))] u.val.fst)
    (hLne : section3AverageL2 (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))
      (fun x => u.val.fst x - section3Mean (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))
        u.val.fst) ≠ ⊤)
    (hSne : section3SupNorm (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))
      (fun x => fderiv ℝ v x (Q.symm (WithLp.toLp 2 (0, 1)))) ≠ ⊤)
    (hG0ne : section3HolderSeminorm β S (g 0) ≠ ⊤) (hG1ne : section3HolderSeminorm β S (g 1) ≠ ⊤) :
    ENNReal.ofReal |section3Mean (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)) u.val.fst -
        (g 0 0 + g 1 0) / 2| ≤
      ENNReal.ofReal ((2 * (1 / 4 : ℝ) ^ (n - 1))⁻¹ *
      (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        ((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * (R / 2) + 2 * (1 + c₂) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        2 * (1 + c₂) * κ₂ * (R / 2) + 5 * c₂ + 5 * (1 + c₂)) * (1 + γ)) *
        (section3AverageL2 (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))
            (fun x => u.val.fst x -
              section3Mean (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)) u.val.fst) +
          ENNReal.ofReal (r * |g 0 0 - g 1 0|) + ENNReal.ofReal (r ^ (β : ℝ)) *
            (section3HolderSeminorm β S (g 0) + section3HolderSeminorm β S (g 1)) +
          ENNReal.ofReal r * section3SupNorm (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))
            (fun x => fderiv ℝ v x (Q.symm (WithLp.toLp 2 (0, 1))))) := by
  have hγ0 : 0 < γ := lt_of_lt_of_le hγ₀ hγ
  have hB2 : Metric.ball ξ r ⊆ Metric.ball ξ (2 * r) := Metric.ball_subset_ball (by linarith)
  have hnorm : ∀ t ∈ Metric.ball ξ r, ‖t‖ ≤ 5 * r := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm] at ht
    linarith [norm_sub_norm_le t ξ]
  have hvB0 : 0 < (volume (Metric.ball ξ r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume ξ hr).ne' measure_ball_lt_top.ne
  have hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R) := fun i =>
    section3MC_holder_continuousOn hβ ((section3HolderNorm_lt_top_iff β _ (g i)).mp (hg i)).2
  have hS : ∀ x ∈ section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r),
      |fderiv ℝ v x (Q.symm (WithLp.toLp 2 (0, 1)))| ≤
        (section3SupNorm (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))
          (fun x => fderiv ℝ v x (Q.symm (WithLp.toLp 2 (0, 1))))).toReal := by
    have := (section3SupNorm_le_iff _ (fun x => fderiv ℝ v x (Q.symm (WithLp.toLp 2 (0, 1))))
      _ ENNReal.toReal_nonneg).mp (le_of_eq (ENNReal.ofReal_toReal hSne).symm)
    simpa only [Real.norm_eq_abs] using this
  have hGt : ∀ t ∈ Metric.ball ξ r, |g 0 0 - g 0 t| + |g 1 0 - g 1 t| ≤
      ((section3HolderSeminorm β S (g 0)).toReal + (section3HolderSeminorm β S (g 1)).toReal) *
        (5 * r) ^ (β : ℝ) := by
    intro t ht
    have htS : t ∈ S := hballS (hB2 ht)
    have hpow : ‖(0 : E (n - 1)) - t‖ ^ (β : ℝ) ≤ (5 * r) ^ (β : ℝ) := by
      rw [zero_sub, norm_neg]
      exact Real.rpow_le_rpow (norm_nonneg _) (hnorm t ht) (NNReal.coe_nonneg β)
    have e0 := section3MC_holder_pair (β := β) (f := g 0) ENNReal.toReal_nonneg
      (le_of_eq (ENNReal.ofReal_toReal hG0ne).symm) h0S htS
    have e1 := section3MC_holder_pair (β := β) (f := g 1) ENNReal.toReal_nonneg
      (le_of_eq (ENNReal.ofReal_toReal hG1ne).symm) h0S htS
    have e0' := e0.trans (mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg)
    have e1' := e1.trans (mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg)
    linarith
  have hGr0 : 0 ≤ ((section3HolderSeminorm β S (g 0)).toReal +
      (section3HolderSeminorm β S (g 1)).toReal) * (5 * r) ^ (β : ℝ) :=
    mul_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Real.rpow_nonneg (by linarith) _)
  -- the big estimates (no context-scanning tactics below this line)
  obtain ⟨hint, hid⟩ := section3MC_main_identity hn hε hc₁ h hgeom a Q W hb hl hW g u hrob hφ hφR
  rw [← Finset.mul_sum] at hid
  have hVb := section3MC_patch_volume (m := section3Mean
      (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)) u.val.fst)
    hn hε hR hc₁ hc₂ hr
    hκ₁ hκ₂.le hM₁0 hM₂0 h hgeom a Q W hW u hball2 hnorm hthick hφ hφc hφs hφM₁ hφM₂ hv hvu
    hS hint
  have hFb := section3MC_patch_face (m := section3Mean
      (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)) u.val.fst)
    hn hε hR hc₁ hc₂ hr
    hκ₁ hκ₂.le ENNReal.toReal_nonneg hGr0 h hgeom a Q W hb hl hW u g hgc hball2 hnorm hthick
    hφ hφc hφsB hφ01 hGt hv hvu hS
  obtain ⟨hΛne, hΛreal⟩ := section3MC_patch_lambda
    (m := section3Mean
      (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)) u.val.fst) hn hε
    hc₁ hr hκ₁ h hgeom a Q W hb hW u hball2 hthick hN₂pos hLne
  exact section3MC_mp_finite hβ1 hγ0 hε hr hR hrR hκ₁ hκ₂.le hc₂ hM₁0 hM₂0 hvB0
    hLne hSne hG0ne hG1ne hΛne hid hVb hFb hΛreal hΦ

/-- The mean control on one legal patch, with the legal patch geometry facts and the bump given. -/
theorem section3MC_main_patch {n : ℕ} (hn : 2 ≤ n) {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    {γ₀ R c₁ c₂ κ₁ κ₂ M₁ M₂ γ ε r : ℝ} (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hγ : γ₀ ≤ γ) (hε : 0 < ε) {φ₀ : E (n - 1) → ℝ} (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hφ₀01 : ∀ t, 0 ≤ φ₀ t ∧ φ₀ t ≤ 1) (hφ₀one : ∀ t, ‖t‖ ≤ 1 / 4 → φ₀ t = 1)
    (hφ₀s : tsupport φ₀ ⊆ Metric.closedBall 0 (1 / 2))
    (hM₁ : ∀ t, ‖fderiv ℝ φ₀ t‖ ≤ M₁) (hM₂ : ∀ t, ‖fderiv ℝ (fderiv ℝ φ₀) t‖ ≤ M₂)
    {a : E n} {Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)} {h : Fin 2 → E (n - 1) → ℝ}
    (hgeom : section3_graph_geometry R c₁ c₂ h) {W : TopologicalSpace.Opens (E n)}
    (hb : Bornology.IsBounded (W : Set (E n)))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R) {g : Fin 2 → E (n - 1) → ℝ}
    {u : PaperFormalization.Sobolev.h1_subspace W}
    (hg : ∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (⊤ : ℝ≥0∞))
    (hrob : section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u)
    {ξ : E (n - 1)} {S : Set (E (n - 1))} (hr : 0 < r) (hξ4 : ‖ξ‖ ≤ 4 * r)
    (hrR : r ≤ R / 2) (hball2 : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (h0S : (0 : E (n - 1)) ∈ S) (hballS : Metric.ball ξ (2 * r) ⊆ S)
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2)
    {x₀ : E n} (hx₀N : x₀ ∈ section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))
    {v : E n → ℝ} (hv : ContDiffOn ℝ 1 v (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)))
    (hvu : v =ᵐ[volume.restrict (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))] u.val.fst) :
    ENNReal.ofReal |section3Mean (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)) u.val.fst -
        (g 0 0 + g 1 0) / 2| ≤
      ENNReal.ofReal ((2 * (1 / 4 : ℝ) ^ (n - 1))⁻¹ *
      (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        ((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * (R / 2) + 2 * (1 + c₂) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        2 * (1 + c₂) * κ₂ * (R / 2) + 5 * c₂ + 5 * (1 + c₂)) * (1 + γ)) *
        (section3AverageL2 (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))
            (fun x => u.val.fst x -
              section3Mean (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r)) u.val.fst) +
          ENNReal.ofReal (r * |g 0 0 - g 1 0|) + ENNReal.ofReal (r ^ (β : ℝ)) *
            (section3HolderSeminorm β S (g 0) + section3HolderSeminorm β S (g 1)) +
          ENNReal.ofReal r * section3SupNorm (section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r))
            (fun x => fderiv ℝ v x (Q.symm (WithLp.toLp 2 (0, 1))))) := by
  have hB2 : Metric.ball ξ r ⊆ Metric.ball ξ (2 * r) := Metric.ball_subset_ball (by linarith)
  have hball : Metric.ball ξ r ⊆ Metric.ball 0 R := hB2.trans hball2
  obtain ⟨hφ, hφc, hφs, hφsB, hφ01, hφone, hφR, hφM₁, hφM₂⟩ :=
    section3MC_mp_test hφ₀ hφ₀01 hφ₀one hφ₀s hM₁ hM₂ hr hball a Q
  have hΦ := section3MC_mp_phi hgeom hr hball hφ hφc hφsB hφ01 hφone
  obtain ⟨hN₂open, -⟩ := section3MC_grad_ae W hW u ξ (2 * r) hv hvu
  have hN₂pos := (hN₂open.measure_pos volume ⟨x₀, hx₀N⟩).ne'
  have hKpos : 0 < ((2 * (1 / 4 : ℝ) ^ (n - 1))⁻¹ *
      (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        ((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * (R / 2) + 2 * (1 + c₂) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        2 * (1 + c₂) * κ₂ * (R / 2) + 5 * c₂ + 5 * (1 + c₂))) * (1 + γ) := by
    have hγ0 : 0 < γ := lt_of_lt_of_le hγ₀ hγ
    positivity
  refine section3MC_mp_cases hKpos (Real.rpow_pos_of_pos hr _) hr
    (fun hLne hSne hG0ne hG1ne => ?_)
  exact section3MC_mp_core hn hβ hβ1 hγ₀ hR hc₁ hc₂ hκ₁ hκ₂ hM₁0 hM₂0 hγ hε hφ hφc hφs hφsB hφ01
    hφM₁ hφM₂ hgeom hb hl hW hg hrob hφR hr hξ4 hrR hball2 h0S hballS hthick hN₂pos hΦ hv hvu
    hLne hSne hG0ne hG1ne

end PaperFormalization.Internal
