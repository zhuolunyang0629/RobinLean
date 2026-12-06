module

public import PaperFormalization.Internal.Section3MeanControlPatch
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

/-! # Section 3 mean control: tested identity and scalar steps

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

theorem section3MC_real_of_ennreal {x a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal a * ENNReal.ofReal b + ENNReal.ofReal c) :
    x ≤ a * b + c := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (mul_nonneg ha hb) hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg ha hb) hc)).mp h

theorem section3MC_identity_arith {γ VOL I₀ I₁ dm Φ : ℝ} (hγ0 : 0 < γ) (hΦ0 : 0 ≤ Φ)
    (hid : VOL + (γ⁻¹ * I₀ + γ⁻¹ * I₁) = 0) :
    |dm| * Φ ≤ γ * |VOL| + |I₀ + I₁ - dm * Φ| := by
  have hsum : I₀ + I₁ = -γ * VOL := by
    have h1 : γ * (VOL + (γ⁻¹ * I₀ + γ⁻¹ * I₁)) = 0 := by rw [hid, mul_zero]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hγ0.ne', one_mul,
      one_mul] at h1
    linarith
  have htri : |dm * Φ| ≤ |I₀ + I₁| + |I₀ + I₁ - dm * Φ| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (I₀ + I₁), neg_abs_le (I₀ + I₁),
      le_abs_self (I₀ + I₁ - dm * Φ), neg_abs_le (I₀ + I₁ - dm * Φ)]
  have hI : |I₀ + I₁| = γ * |VOL| := by
    rw [hsum, abs_mul, abs_neg, abs_of_pos hγ0]
  calc |dm| * Φ = |dm * Φ| := by rw [abs_mul, abs_of_nonneg hΦ0]
    _ ≤ |I₀ + I₁| + |I₀ + I₁ - dm * Φ| := htri
    _ = γ * |VOL| + |I₀ + I₁ - dm * Φ| := by rw [hI]

theorem section3MC_ennreal_conclude {K γ r L Sr G₀ G₁ Δ dm : ℝ} {β : ℝ≥0}
    {LE SE G0E G1E : ℝ≥0∞} (hr : 0 < r) (hK : 0 ≤ K * (1 + γ)) (hL0 : 0 ≤ L) (hSr0 : 0 ≤ Sr)
    (hG₀0 : 0 ≤ G₀) (hG₁0 : 0 ≤ G₁) (hLeq : LE = ENNReal.ofReal L)
    (hSeq : SE = ENNReal.ofReal Sr) (hG0 : G0E = ENNReal.ofReal G₀)
    (hG1 : G1E = ENNReal.ofReal G₁)
    (hcore : |dm| ≤ K * (1 + γ) * (L + r * |Δ| + r ^ (β : ℝ) * (G₀ + G₁) + r * Sr)) :
    ENNReal.ofReal |dm| ≤ ENNReal.ofReal (K * (1 + γ)) * (LE + ENNReal.ofReal (r * |Δ|) +
      ENNReal.ofReal (r ^ (β : ℝ)) * (G0E + G1E) + ENNReal.ofReal r * SE) := by
  rw [hLeq, hSeq, hG0, hG1, ← ENNReal.ofReal_add hG₀0 hG₁0,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ (β : ℝ)),
    ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_add hL0 (by positivity : (0 : ℝ) ≤ r * |Δ|),
    ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ L + r * |Δ|)
      (by positivity : (0 : ℝ) ≤ r ^ (β : ℝ) * (G₀ + G₁)),
    ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ L + r * |Δ| +
      r ^ (β : ℝ) * (G₀ + G₁)) (by positivity : (0 : ℝ) ≤ r * Sr),
    ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal hcore

/-- The frozen Robin identity tested with a tangential function, faces as graph-parameter
integrals. -/
theorem section3MC_main_identity {n : ℕ} {ε R c₁ c₂ γ : ℝ} (hn : 2 ≤ n) (hε : 0 < ε)
    (hc₁ : 0 < c₁) (h : Fin 2 → E (n - 1) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (W : TopologicalSpace.Opens (E n)) (hb : Bornology.IsBounded (W : Set (E n)))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (E n)) = section3GapSet univ a Q ε R h 0 R)
    (g : Fin 2 → E (n - 1) → ℝ) (u : PaperFormalization.Sobolev.h1_subspace W)
    (hrob : section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u)
    {φ : E (n - 1) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφR : ∀ x : E n, ‖(Q (x - a)).fst‖ = R → φ (Q (x - a)).fst = 0) :
    Integrable (fun x => fderiv ℝ (fun x => φ (Q (x - a)).fst) x (u.val.snd x))
      (volume.restrict (W : Set (E n))) ∧
    (∫ x in (W : Set (E n)), fderiv ℝ (fun x => φ (Q (x - a)).fst) x (u.val.snd x)) +
      ∑ i : Fin 2, γ⁻¹ * ∫ t in Metric.ball 0 R,
        (Section2.boundary_trace n hn W hb hl u
            (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) -
          g i t) * φ t * Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) = 0 := by
  obtain ⟨hint, -, hid⟩ := hrob (fun x => φ (Q (x - a)).fst) (section3MC_test_contDiff a Q hφ)
    hφR
  refine ⟨hint, ?_⟩
  simp only [Fin.sum_univ_two] at hid
  rw [integral_section3C1_faceMeasure a Q ε R c₁ c₂ hε hc₁ h hgeom (W : Set (E n)) hW 0,
    integral_section3C1_faceMeasure a Q ε R c₁ c₂ hε hc₁ h hgeom (W : Set (E n)) hW 1] at hid
  simp only [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst] at hid
  rw [Fin.sum_univ_two]
  exact hid

/-- The final scalar step of the mean control (all analytic inputs as hypotheses). -/
theorem section3MC_mp_finite {n : ℕ} {β : ℝ≥0} (hβ1 : β < 1)
    {γ ε r R κ₁ κ₂ c₂ M₁ M₂ m g00 g10 VOL Sm Φ vB : ℝ} {LE SE G0E G1E Λ : ℝ≥0∞}
    (hγ0 : 0 < γ) (hε : 0 < ε) (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R / 2) (hκ₁ : 0 < κ₁)
    (hκ₂ : 0 ≤ κ₂) (hc₂ : 0 < c₂) (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂) (hvB0 : 0 < vB)
    (hLne : LE ≠ ⊤) (hSne : SE ≠ ⊤) (hG0ne : G0E ≠ ⊤) (hG1ne : G1E ≠ ⊤) (hΛne : Λ ≠ ⊤)
    (hid : VOL + γ⁻¹ * Sm = 0)
    (hVb : ENNReal.ofReal |VOL| ≤
      ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) / (2 * ε)) * Λ +
      ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * r ^ 2 * SE.toReal * vB))
    (hFb : ENNReal.ofReal |Sm - (m - (g00 + g10) / 2) * Φ| ≤
      ENNReal.ofReal ((1 + c₂) / ε) * Λ +
      ENNReal.ofReal ((2 * (1 + c₂) * κ₂ * r ^ 2 * SE.toReal + 5 * c₂ * r * |g00 - g10| +
        (1 + c₂) * ((G0E.toReal + G1E.toReal) * (5 * r) ^ (β : ℝ))) * vB))
    (hΛ : κ₁ * r ^ 2 / (2 * ε) * Λ.toReal ≤ κ₂ * r ^ 2 * ((2 : ℝ) ^ (n - 1) * vB) * LE.toReal)
    (hΦ : 2 * (1 / 4 : ℝ) ^ (n - 1) * vB ≤ Φ) :
    ENNReal.ofReal |m - (g00 + g10) / 2| ≤
      ENNReal.ofReal ((2 * (1 / 4 : ℝ) ^ (n - 1))⁻¹ *
      (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        ((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * (R / 2) + 2 * (1 + c₂) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        2 * (1 + c₂) * κ₂ * (R / 2) + 5 * c₂ + 5 * (1 + c₂)) * (1 + γ)) *
        (LE + ENNReal.ofReal (r * |g00 - g10|) + ENNReal.ofReal (r ^ (β : ℝ)) * (G0E + G1E) +
          ENNReal.ofReal r * SE) := by
  rw [← ENNReal.ofReal_toReal hΛne] at hVb hFb
  have hVr := section3MC_real_of_ennreal (by positivity) ENNReal.toReal_nonneg (by positivity) hVb
  have hFr := section3MC_real_of_ennreal (by positivity) ENNReal.toReal_nonneg (by positivity) hFb
  have hΦ0 := le_trans (by positivity : (0 : ℝ) ≤ 2 * (1 / 4 : ℝ) ^ (n - 1) * vB) hΦ
  have hid' : VOL + (γ⁻¹ * Sm + γ⁻¹ * 0) = 0 := by rw [mul_zero, add_zero]; exact hid
  have hdmΦ := section3MC_identity_arith (dm := m - (g00 + g10) / 2) hγ0 hΦ0 hid'
  rw [add_zero] at hdmΦ
  have hcore := section3MC_final_arith (n := n) (R := R) (κ₁ := κ₁) (Δ := g00 - g10) hβ1
    hγ0 hε hr hR hrR hκ₁ hκ₂ hc₂ hM₁0 hM₂0 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hvB0 ENNReal.toReal_nonneg hdmΦ hVr hFr hΛ hΦ
  have hK : 0 ≤ ((2 * (1 / 4 : ℝ) ^ (n - 1))⁻¹ *
      (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        ((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * (R / 2) + 2 * (1 + c₂) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        2 * (1 + c₂) * κ₂ * (R / 2) + 5 * c₂ + 5 * (1 + c₂))) * (1 + γ) := by positivity
  exact section3MC_ennreal_conclude hr hK ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hLne).symm
    (ENNReal.ofReal_toReal hSne).symm (ENNReal.ofReal_toReal hG0ne).symm
    (ENNReal.ofReal_toReal hG1ne).symm hcore

/-- The scaled bump at a legal centre and its properties. -/
theorem section3MC_mp_test {n : ℕ} {R r M₁ M₂ : ℝ} {φ₀ : E (n - 1) → ℝ}
    (hφ₀ : ContDiff ℝ ∞ φ₀) (hφ₀01 : ∀ t, 0 ≤ φ₀ t ∧ φ₀ t ≤ 1)
    (hφ₀one : ∀ t, ‖t‖ ≤ 1 / 4 → φ₀ t = 1) (hφ₀s : tsupport φ₀ ⊆ Metric.closedBall 0 (1 / 2))
    (hM₁ : ∀ t, ‖fderiv ℝ φ₀ t‖ ≤ M₁) (hM₂ : ∀ t, ‖fderiv ℝ (fderiv ℝ φ₀) t‖ ≤ M₂)
    {ξ : E (n - 1)} (hr : 0 < r) (hball : Metric.ball ξ r ⊆ Metric.ball 0 R) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) :
    ContDiff ℝ ∞ (fun t => φ₀ (r⁻¹ • (t - ξ))) ∧
    HasCompactSupport (fun t => φ₀ (r⁻¹ • (t - ξ))) ∧
    tsupport (fun t => φ₀ (r⁻¹ • (t - ξ))) ⊆ Metric.closedBall ξ (r / 2) ∧
    tsupport (fun t => φ₀ (r⁻¹ • (t - ξ))) ⊆ Metric.ball ξ r ∧
    (∀ t, 0 ≤ φ₀ (r⁻¹ • (t - ξ)) ∧ φ₀ (r⁻¹ • (t - ξ)) ≤ 1) ∧
    (∀ t ∈ Metric.closedBall ξ (r / 4), φ₀ (r⁻¹ • (t - ξ)) = 1) ∧
    (∀ x : E n, ‖(Q (x - a)).fst‖ = R → φ₀ (r⁻¹ • ((Q (x - a)).fst - ξ)) = 0) ∧
    (∀ t w, |fderiv ℝ (fun t => φ₀ (r⁻¹ • (t - ξ))) t w| ≤ M₁ / r * ‖w‖) ∧
    (∀ t w, |fderiv ℝ (fun t => fderiv ℝ (fun t => φ₀ (r⁻¹ • (t - ξ))) t w) t w| ≤
      M₂ / r ^ 2 * ‖w‖ ^ 2) := by
  obtain ⟨hφ, hφc, hφs, hφ01, hφone⟩ := section3MC_bump_facts hφ₀ hφ₀01 hφ₀one hφ₀s ξ hr
  have hφsB : tsupport (fun t => φ₀ (r⁻¹ • (t - ξ))) ⊆ Metric.ball ξ r :=
    hφs.trans (Metric.closedBall_subset_ball (half_lt_self hr))
  refine ⟨hφ, hφc, hφs, hφsB, hφ01, hφone, fun x hx => ?_,
    fun t w => (section3MC_scaled_bump hφ₀ hM₁ hM₂ ξ hr w).2.1 t,
    fun t w => (section3MC_scaled_bump hφ₀ hM₁ hM₂ ξ hr w).2.2 t⟩
  refine image_eq_zero_of_notMem_tsupport (f := fun t => φ₀ (r⁻¹ • (t - ξ))) fun h' => ?_
  have := hball (hφsB h')
  rw [Metric.mem_ball, dist_zero_right] at this
  exact this.ne hx

/-- The normalizing integral of the tangential test. -/
theorem section3MC_mp_phi {n : ℕ} {R r c₁ c₂ : ℝ} {ξ : E (n - 1)} {φ : E (n - 1) → ℝ}
    {h : Fin 2 → E (n - 1) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h) (hr : 0 < r)
    (hball : Metric.ball ξ r ⊆ Metric.ball 0 R) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφsB : tsupport φ ⊆ Metric.ball ξ r)
    (hφ01 : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1) (hφone : ∀ t ∈ Metric.closedBall ξ (r / 4), φ t = 1) :
    2 * (1 / 4 : ℝ) ^ (n - 1) * (volume (Metric.ball ξ r)).toReal ≤
      ∫ t in Metric.ball 0 R, φ t * (Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) +
        Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2)) := by
  have hC1 := section3C1_graph_contDiffOn h hgeom
  have hDc : ∀ i : Fin 2, ContinuousOn (fun t => ‖fderiv ℝ (h i) t‖) (Metric.ball 0 R) := by
    intro i
    fin_cases i
    · exact (hC1.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).norm
    · exact (hC1.2.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).norm
  have hs1 : ∀ i : Fin 2, ∀ t, 1 ≤ Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) := fun i t =>
    (section3MC_sqrt_bounds (norm_nonneg _)).1
  have hIΦ : IntegrableOn (fun t => φ t *
      (Real.sqrt (1 + ‖fderiv ℝ (h 0) t‖ ^ 2) + Real.sqrt (1 + ‖fderiv ℝ (h 1) t‖ ^ 2)))
      (Metric.ball 0 R) :=
    (section3MC_integrable_mul_of_tsupport Metric.isOpen_ball hφ.continuous hφc
      (hφsB.trans hball) ((((continuousOn_const.add ((hDc 0).pow 2)).sqrt).add
        ((continuousOn_const.add ((hDc 1).pow 2)).sqrt)))).integrableOn
  exact section3MC_phi_lower (R := R) hr hball hIΦ
    (fun t _ => mul_nonneg (hφ01 t).1 (by linarith [hs1 0 t, hs1 1 t]))
    (fun t ht => by
      rw [hφone t (Metric.ball_subset_closedBall ht)]
      linarith [hs1 0 t, hs1 1 t])

/-- The infinite right-hand side is trivial. -/
theorem section3MC_mp_cases {X LE J G0 G1 SE : ℝ≥0∞} {K rβ r : ℝ} (hK : 0 < K) (hrβ : 0 < rβ)
    (hr : 0 < r)
    (hfin : LE ≠ ⊤ → SE ≠ ⊤ → G0 ≠ ⊤ → G1 ≠ ⊤ →
      X ≤ ENNReal.ofReal K * (LE + J + ENNReal.ofReal rβ * (G0 + G1) + ENNReal.ofReal r * SE)) :
    X ≤ ENNReal.ofReal K * (LE + J + ENNReal.ofReal rβ * (G0 + G1) + ENNReal.ofReal r * SE) := by
  have hK' : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK).ne'
  by_cases hL : LE = ⊤
  · have : LE + J + ENNReal.ofReal rβ * (G0 + G1) + ENNReal.ofReal r * SE = ⊤ := by simp [hL]
    rw [this, ENNReal.mul_top hK']
    exact le_top
  by_cases hS : SE = ⊤
  · have : LE + J + ENNReal.ofReal rβ * (G0 + G1) + ENNReal.ofReal r * SE = ⊤ := by
      rw [hS, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne', add_top]
    rw [this, ENNReal.mul_top hK']
    exact le_top
  by_cases hG0 : G0 = ⊤
  · have : LE + J + ENNReal.ofReal rβ * (G0 + G1) + ENNReal.ofReal r * SE = ⊤ := by
      rw [hG0, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hrβ).ne', add_top, top_add]
    rw [this, ENNReal.mul_top hK']
    exact le_top
  by_cases hG1 : G1 = ⊤
  · have : LE + J + ENNReal.ofReal rβ * (G0 + G1) + ENNReal.ofReal r * SE = ⊤ := by
      rw [hG1, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hrβ).ne', add_top, top_add]
    rw [this, ENNReal.mul_top hK']
    exact le_top
  exact hfin hL hS hG0 hG1

end PaperFormalization.Internal
