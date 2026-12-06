module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Internal.Section5UHThinSymmetricArith
public import PaperFormalization.Internal.Section5WeightedBoundsForcing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-! # Theorem 1.1, symmetric improvement step: real arithmetic and the `G̃₂` weight

Exponent positivity for `α`, the conversion `K q^{-s} ≤ K max(1,X) q^{-1/2}`, the near-centre
arithmetic after the first Section 3 estimate (Lipschitz datum: `C₁ (m/r + K)`), the near/far assembly,
and the weighted norm of the `G̃₂` forcing in both resonance cases. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section5

/-- The exponent `α` of Theorem 1.1 is positive. -/
theorem section5_stepsym_alpha_pos {nr μγ : ℝ} (hn : 2 ≤ nr) (hμγ : 0 < μγ) :
    0 < (-(nr - 1) + Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2 + 2 / μγ))) / 2 := by
  have h1 : 0 ≤ nr - 1 := by linarith
  have h2 : 0 < 2 / μγ := div_pos two_pos hμγ
  have h3 : (nr - 1) ^ 2 < (nr - 1) ^ 2 + 4 * (nr - 2 + 2 / μγ) := by nlinarith
  have h4 : nr - 1 < Real.sqrt ((nr - 1) ^ 2 + 4 * (nr - 2 + 2 / μγ)) :=
    (Real.lt_sqrt h1).2 h3
  linarith

/-- `K q^{-s} ≤ K max(1, X) q^{-1/2}` for `0 < q ≤ X`, `0 ≤ s ≤ 1/2`. -/
theorem section5_stepsym_grad_half {K D X s : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hDX : D ≤ X)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    K * D ^ (-s) ≤ K * max 1 X * D ^ (-(1 / 2 : ℝ)) := by
  have h1 : D ^ (1 / 2 - s) ≤ max 1 X :=
    section5_ts_rpow_le_max hD.le hDX (by linarith) (by linarith)
  have e : D ^ (-s) = D ^ (1 / 2 - s) * D ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hD]; congr 1; ring
  rw [e, ← mul_assoc]
  gcongr

/-- Near-centre arithmetic: from the first Section 3 estimate `G ≤ C₁ (Cm r^m / r + K)` to
`G ≤ 4 C₁ (Cm + K max(1,R)) q^{(m-1)/2}`. -/
theorem section5_stepsym_near_arith {d : ℕ} {ε C₁ Cm K R G m : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) (hC₁ : 0 ≤ C₁) (hCm : 0 ≤ Cm) (hK : 0 ≤ K)
    (hrR : section3Scale ε ξ ≤ R) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hG : G ≤ C₁ * (Cm * section3Scale ε ξ ^ m / section3Scale ε ξ + K)) :
    G ≤ 4 * C₁ * (Cm + K * max 1 R) * (ε + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) := by
  have hr : 0 < section3Scale ε ξ := by unfold section3Scale; positivity
  have e : section3Scale ε ξ ^ (m - 1) = section3Scale ε ξ ^ m / section3Scale ε ξ :=
    Real.rpow_sub_one hr.ne' m
  have h1 : section3Scale ε ξ ^ (0 : ℝ) ≤ max 1 R * section3Scale ε ξ ^ (m - 1) :=
    section5_ts_rpow_shift hr hrR (by linarith) (by linarith)
  rw [Real.rpow_zero] at h1
  have h2 := (section5_ts_scale_rpow hε ξ hm0 hm1).2
  have hp : 0 ≤ section3Scale ε ξ ^ (m - 1) := (Real.rpow_pos_of_pos hr _).le
  calc G ≤ C₁ * (Cm * section3Scale ε ξ ^ m / section3Scale ε ξ + K) := hG
    _ = C₁ * (Cm * section3Scale ε ξ ^ (m - 1) + K * 1) := by rw [e]; ring
    _ ≤ C₁ * (Cm * section3Scale ε ξ ^ (m - 1) +
          K * (max 1 R * section3Scale ε ξ ^ (m - 1))) := by gcongr
    _ = C₁ * (Cm + K * max 1 R) * section3Scale ε ξ ^ (m - 1) := by ring
    _ ≤ C₁ * (Cm + K * max 1 R) * (4 * (ε + ‖ξ‖ ^ 2) ^ ((m - 1) / 2)) := by gcongr
    _ = 4 * C₁ * (Cm + K * max 1 R) * (ε + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) := by ring

/-- Near/far assembly: small centres by `hsmall`, far centres (`‖ξ‖ ≥ R/16`) by the
`q^{-1/2}` gradient bound. -/
theorem section5_stepsym_assemble {n : ℕ} {R ε Lg Cn C m : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hgrad : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ Lg * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)))
    (hsmall : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 16),
      ‖fderiv ℝ V x‖ ≤ Cn * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((m - 1) / 2))
    (hLg : 0 ≤ Lg) (hC : max Cn (Lg * max 1 (R / 16)⁻¹) ≤ C) :
    ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 2),
      ‖fderiv ℝ V x‖ ≤ C * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((m - 1) / 2) := by
  intro x hx
  have hD : 0 < ε + ‖(Q (x - a)).fst‖ ^ 2 := by positivity
  have hDp : 0 ≤ (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((m - 1) / 2) := (Real.rpow_pos_of_pos hD _).le
  by_cases hsm : ‖(Q (x - a)).fst‖ < R / 16
  · have hx16 : x ∈ section3GapSet Set.univ a Q ε R h 0 (R / 16) :=
      ⟨trivial, hx.2.1, hx.2.2.1, hx.2.2.2.1, by rw [sub_zero]; exact hsm⟩
    refine (hsmall x hx16).trans ?_
    gcongr
    exact (le_max_left _ _).trans hC
  · rw [not_lt] at hsm
    have hR16 : (0 : ℝ) < R / 16 := by positivity
    obtain ⟨-, hf2⟩ := section5_ts_far_arith hR16
      (by nlinarith [mul_le_mul hsm hsm hR16.le (norm_nonneg _)] :
        (R / 16) ^ 2 ≤ ε + ‖(Q (x - a)).fst‖ ^ 2) hm0 hm1
    have hCk : Lg * max 1 (R / 16)⁻¹ ≤ C := (le_max_right _ _).trans hC
    calc ‖fderiv ℝ V x‖ ≤ Lg * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := hgrad x hx
      _ ≤ Lg * (max 1 (R / 16)⁻¹ * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((m - 1) / 2)) := by gcongr
      _ = Lg * max 1 (R / 16)⁻¹ * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((m - 1) / 2) := by ring
      _ ≤ C * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ ((m - 1) / 2) := by gcongr

/-- The weighted norm of the `G̃₂` forcing at `(σ' − 1, s)`, in both resonance cases (`section5_power_forcing_weight` with
`β` resp. `0`; `1/k₀ + 1/k₁ ≤ 2/k₀`). -/
theorem section5_stepsym_G2_weight {d : ℕ} {R ε μ μγ C₆ k₀ σ' s : ℝ} {β : ℝ≥0}
    {k : Fin 2 → ℝ} (hR : 0 < R) (hε : 0 < ε) (hμ : 0 < μ) (hC₆ : 0 ≤ C₆) (hk₀ : 0 < k₀)
    (hk : ∀ i, k₀ ≤ k i) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (hres1 : μγ ≠ 1 → σ' ≤ (β : ℝ) + 2 * s) (hres2 : μγ = 1 → σ' ≤ 2 * s)
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hG : AEStronglyMeasurable G (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ {0})))
    (h1 : μγ ≠ 1 → ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
      |G t| ≤ μ⁻¹ * C₆ * ‖t‖ ^ (1 + (β : ℝ)))
    (h2 : μγ = 1 → ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
      |G t| ≤ μ⁻¹ * C₆ * (1 / k 0 + 1 / k 1) * ‖t‖) :
    section5WeightedNorm ε hε (σ' - 1) s (Metric.ball 0 R) G ≤
      ENNReal.ofReal (μ⁻¹ * C₆ * (R ^ ((β : ℝ) - σ' + 2 * s) + 2 / k₀ * R ^ (0 - σ' + 2 * s))) := by
  have hμ' : 0 ≤ μ⁻¹ * C₆ := mul_nonneg (inv_pos.2 hμ).le hC₆
  have hA : 0 ≤ R ^ ((β : ℝ) - σ' + 2 * s) := (Real.rpow_pos_of_pos hR _).le
  have hB : 0 ≤ 2 / k₀ * R ^ (0 - σ' + 2 * s) := by
    have := Real.rpow_pos_of_pos hR (0 - σ' + 2 * s)
    positivity
  by_cases hμγ : μγ = 1
  · have hκ : 1 / k 0 + 1 / k 1 ≤ 2 / k₀ := by
      have e0 : 1 / k 0 ≤ 1 / k₀ := one_div_le_one_div_of_le hk₀ (hk 0)
      have e1 : 1 / k 1 ≤ 1 / k₀ := one_div_le_one_div_of_le hk₀ (hk 1)
      have e2 : 2 / k₀ = 1 / k₀ + 1 / k₀ := by ring
      linarith
    have hb : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
        |G t| ≤ μ⁻¹ * C₆ * (2 / k₀) * ‖t‖ ^ (1 + (0 : ℝ)) := by
      filter_upwards [h2 hμγ] with t ht
      rw [add_zero, Real.rpow_one]
      refine ht.trans ?_
      gcongr
    have hw := section5_power_forcing_weight d R ε hR hε 0 σ' s (μ⁻¹ * C₆ * (2 / k₀)) G
      (by positivity) hs0 hs (by linarith [hres2 hμγ]) hG hb
    refine hw.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  · have hw := section5_power_forcing_weight d R ε hR hε (β : ℝ) σ' s (μ⁻¹ * C₆) G hμ' hs0 hs
      (by linarith [hres1 hμγ]) hG (h1 hμγ)
    refine hw.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith

end PaperFormalization.Internal

end
