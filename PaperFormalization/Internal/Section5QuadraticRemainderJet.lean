module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Jet decay helpers for the quadratic remainder (Section 5, N02)

Mean value inequality on balls, vanishing of a continuous map with polynomial decay, and the
jet-decay lemma: a map with vanishing-order decay and a Hölder bound on its derivative at the origin
is itself bounded by the Hölder constant. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

open scoped Topology

theorem section5_qr_rpow_mul {r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 ≤ σ) :
    r ^ σ * r = r ^ (1 + σ) := by
  rw [add_comm, Real.rpow_add_of_nonneg hr hσ zero_le_one, Real.rpow_one]

theorem section5_qr_mean_value {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {R : ℝ} {f : X → G} {f' : X → X →L[ℝ] G}
    {φ : X →L[ℝ] G} {C : ℝ} {t : X} (ht : ‖t‖ < R)
    (hf : ∀ x : X, ‖x‖ < R → HasFDerivAt f (f' x) x)
    (hC : ∀ x : X, ‖x‖ ≤ ‖t‖ → ‖f' x - φ‖ ≤ C) :
    ‖f t - f 0 - φ t‖ ≤ C * ‖t‖ := by
  have h := (convex_closedBall (0 : X) ‖t‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := f') (φ := φ) (x := 0) (y := t)
    (fun x hx => (hf x (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hx) ht)).hasFDerivWithinAt)
    (fun x hx => hC x (mem_closedBall_zero_iff.1 hx))
    (Metric.mem_closedBall_self (norm_nonneg t)) (by simp)
  simpa using h

theorem section5_qr_zero_of_decay {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] {R : ℝ} (hR : 0 < R) {f : X → G} (hc : ContinuousAt f 0)
    {A p : ℝ} (hp : 0 < p) (h : ∀ x : X, ‖x‖ < R → ‖f x‖ ≤ A * ‖x‖ ^ p) : f 0 = 0 := by
  have h1 : Filter.Tendsto f (𝓝 0) (𝓝 (f 0)) := hc
  have hcont : ContinuousAt (fun x : X => A * ‖x‖ ^ p) 0 :=
    continuousAt_const.mul ((Real.continuous_rpow_const hp.le).comp continuous_norm).continuousAt
  have hlim : Filter.Tendsto (fun x : X => A * ‖x‖ ^ p) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using hcont.tendsto
  have h2 : Filter.Tendsto f (𝓝 0) (𝓝 0) :=
    squeeze_zero_norm' (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : X) hR)
      (fun x hx => h x (by simpa using hx))) hlim
  exact tendsto_nhds_unique h1 h2

theorem section5_qr_linear_zero {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {R : ℝ} (hR : 0 < R) {B : X →L[ℝ] G}
    {C σ : ℝ} (hσ : 0 < σ)
    (h : ∀ x : X, ‖x‖ < R → ‖B x‖ ≤ C * ‖x‖ ^ (1 + σ)) : B = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have key : ∀ s : ℝ, 0 < s → s * ‖v‖ < R →
      ‖B v‖ ≤ (C * ‖v‖ ^ (1 + σ)) * s ^ σ := by
    intro s hs hsv
    have h0 := h (s • v) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]; exact hsv)
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h0
    rw [Real.mul_rpow hs.le (norm_nonneg _), Real.rpow_add hs, Real.rpow_one] at h0
    have h3 : s * ‖B v‖ ≤ s * ((C * ‖v‖ ^ (1 + σ)) * s ^ σ) := by
      calc s * ‖B v‖ ≤ C * (s * s ^ σ * ‖v‖ ^ (1 + σ)) := h0
        _ = s * ((C * ‖v‖ ^ (1 + σ)) * s ^ σ) := by ring
    exact le_of_mul_le_mul_left h3 hs
  have hlim : Filter.Tendsto (fun s : ℝ => (C * ‖v‖ ^ (1 + σ)) * s ^ σ) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ => (C * ‖v‖ ^ (1 + σ)) * s ^ σ) 0 :=
      continuousAt_const.mul (Real.continuous_rpow_const hσ.le).continuousAt
    have := hcont.tendsto
    simp only [Real.zero_rpow hσ.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpos : (0 : ℝ) < R / (‖v‖ + 1) := div_pos hR (by positivity)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖B v‖ ≤ (C * ‖v‖ ^ (1 + σ)) * s ^ σ := by
    filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
    refine key s hs.1 ?_
    have h4 := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖v‖ + 1)).1 hs.2
    nlinarith [hs.1, norm_nonneg v]
  have := ge_of_tendsto hlim hev
  simpa using norm_le_zero_iff.1 this

theorem section5_qr_jet_decay {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {R : ℝ} (hR : 0 < R) {Φ : X → G}
    {Φ' : X → X →L[ℝ] G} {A K σ : ℝ} (hσ : 0 < σ) (hK0 : 0 ≤ K)
    (hΦ : ∀ x : X, ‖x‖ < R → HasFDerivAt Φ (Φ' x) x)
    (hK : ∀ x : X, ‖x‖ < R → ‖Φ' x - Φ' 0‖ ≤ K * ‖x‖ ^ σ)
    (hA : ∀ x : X, ‖x‖ < R → ‖Φ x‖ ≤ A * ‖x‖ ^ (1 + σ)) :
    Φ 0 = 0 ∧ ∀ t : X, ‖t‖ < R → ‖Φ t‖ ≤ K * ‖t‖ ^ (1 + σ) := by
  have hΦ0 : Φ 0 = 0 :=
    section5_qr_zero_of_decay hR (hΦ 0 (by simpa using hR)).continuousAt
      (by linarith) hA
  have taylor : ∀ t : X, ‖t‖ < R → ‖Φ t - Φ 0 - Φ' 0 t‖ ≤ K * ‖t‖ ^ (1 + σ) := by
    intro t ht
    have h := section5_qr_mean_value (f := Φ) (f' := Φ') (φ := Φ' 0)
      (C := K * ‖t‖ ^ σ) ht hΦ (fun x hx =>
        (hK x (lt_of_le_of_lt hx ht)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx hσ.le) hK0))
    rwa [mul_assoc, section5_qr_rpow_mul (norm_nonneg t) hσ.le] at h
  have hB : Φ' 0 = 0 := by
    refine section5_qr_linear_zero hR (C := A + K) hσ fun x hx => ?_
    have h1 := taylor x hx
    rw [hΦ0, sub_zero] at h1
    calc ‖Φ' 0 x‖ = ‖Φ x - (Φ x - Φ' 0 x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖Φ x‖ + ‖Φ x - Φ' 0 x‖ := norm_sub_le _ _
      _ ≤ A * ‖x‖ ^ (1 + σ) + K * ‖x‖ ^ (1 + σ) := add_le_add (hA x hx) h1
      _ = (A + K) * ‖x‖ ^ (1 + σ) := by ring
  refine ⟨hΦ0, fun t ht => ?_⟩
  simpa [hΦ0, hB] using taylor t ht

end PaperFormalization.Internal

end
