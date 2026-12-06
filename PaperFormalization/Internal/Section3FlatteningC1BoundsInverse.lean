module

public import PaperFormalization.Internal.Section3FlatteningC1Determinants
public import PaperFormalization.Internal.Section3AffineGeometry
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
@[expose] public section


open scoped Topology

namespace PaperFormalization.Internal

theorem section3C1FlatteningInv_fderiv_norm_le {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (h₀C1 : ContDiffOn ℝ 1 h₀ (Metric.ball 0 R))
    (h₁C1 : ContDiffOn ℝ 1 h₁ (Metric.ball 0 R))
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {x : Section4FlatteningE n} (hx : x ∈ section4FlatteningW a Q ε R h₀ h₁) :
    ‖fderiv ℝ (section4FlatteningInv ε h₀ h₁ a Q) x‖ ≤ 4 * (1 + 3 * c₂) := by
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let lpIso := WithLp.prodContinuousLinearEquiv 2 ℝ (Section4FlatteningE (n - 1)) ℝ
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    lpIso.symm.toContinuousLinearMap
  let t := (Q (x - a)).fst
  let s := (Q (x - a)).snd
  let d := section4FlatteningDelta ε h₀ h₁ t
  let A := s + ε / 2 - h₁ t
  let D₀ := fderiv ℝ h₀ t
  let D₁ := fderiv ℝ h₁ t
  let Dδ := D₀.comp pL - D₁.comp pL
  let DA := qL - D₁.comp pL
  let Di := (ContinuousLinearMap.toSpanSingleton ℝ (-(d ^ 2)⁻¹)).comp Dδ
  let Dfrac := A • Di + d⁻¹ • DA
  let Dv := (2 * ε) • Dfrac
  have hx' := hx
  simp only [section4FlatteningW, PaperFormalization.Section3.section3GapSet,
    section4FlatteningPair_zero, section4FlatteningPair_one, Set.mem_ofPred_eq,
    Set.mem_univ, true_and] at hx'
  rcases hx' with ⟨ht, hlow, hup, _⟩
  have htball : t ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    simpa [t] using ht
  have hdLower : ε ≤ d := (section4FlatteningDelta_lower_bound hε hc₁ h₀ h₁ hgeom htball).1
  have hdpos : 0 < d := (section4FlatteningDelta_lower_bound hε hc₁ h₀ h₁ hgeom htball).2
  have hApos : 0 < A := by dsimp [A, s, t]; linarith
  have hAd : A ≤ d := by
    dsimp [A, s, t, d, section4FlatteningDelta]
    linarith
  have hD₀ : ‖D₀‖ ≤ c₂ := by
    dsimp [D₀]
    have h := section3_graph_deriv_norm_le
      (h := section4FlatteningPair h₀ h₁) hgeom hc₂ (0 : Fin 2) htball
    simpa only [section4FlatteningPair_zero] using h
  have hD₁ : ‖D₁‖ ≤ c₂ := by
    dsimp [D₁]
    have h := section3_graph_deriv_norm_le
      (h := section4FlatteningPair h₀ h₁) hgeom hc₂ (1 : Fin 2) htball
    simpa only [section4FlatteningPair_one] using h
  have hpNorm : ‖pL‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound pL zero_le_one
    intro z
    calc
      ‖pL z‖ = ‖(Q z).fst‖ := by simp [pL]
      _ ≤ ‖Q z‖ := WithLp.norm_fst_le (Section4FlatteningE (n - 1)) (Q z)
      _ = ‖z‖ := Q.norm_map z
      _ = 1 * ‖z‖ := by ring
  have hqNorm : ‖qL‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound qL zero_le_one
    intro z
    calc
      ‖qL z‖ = ‖(Q z).snd‖ := by simp [qL]
      _ ≤ ‖Q z‖ := WithLp.norm_snd_le (Section4FlatteningE (n - 1)) (Q z)
      _ = ‖z‖ := Q.norm_map z
      _ = 1 * ‖z‖ := by ring
  have hlpNorm : ‖lp‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound lp zero_le_two
    intro z
    calc
      ‖lp z‖ = √(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
        have hlpeq : lp z = WithLp.toLp 2 z := by simp [lp, lpIso]
        rw [hlpeq, WithLp.prod_norm_eq_of_L2]
        simp
      _ ≤ ‖z.1‖ + ‖z.2‖ := by
        have hsum : 0 ≤ ‖z.1‖ + ‖z.2‖ := by positivity
        have ha : 0 ≤ ‖z.1‖ := norm_nonneg _
        have hb : 0 ≤ ‖z.2‖ := norm_nonneg _
        have hsqrt := Real.sq_sqrt (show 0 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 by positivity)
        nlinarith [sq_nonneg (‖z.1‖ + ‖z.2‖)]
      _ ≤ 2 * ‖z‖ := by
        have hfst := norm_fst_le z
        have hsnd := norm_snd_le z
        linarith
  have hQsymmNorm : ‖Q.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    calc
      ‖Q.symm z‖ = ‖z‖ := Q.symm.norm_map z
      _ ≤ 1 * ‖z‖ := by simp
  have hD₀p : ‖D₀.comp pL‖ ≤ c₂ := by
    calc
      ‖D₀.comp pL‖ ≤ ‖D₀‖ * ‖pL‖ := D₀.opNorm_comp_le pL
      _ ≤ c₂ := by nlinarith [norm_nonneg D₀, norm_nonneg pL, hpNorm, hD₀]
  have hD₁p : ‖D₁.comp pL‖ ≤ c₂ := by
    calc
      ‖D₁.comp pL‖ ≤ ‖D₁‖ * ‖pL‖ := D₁.opNorm_comp_le pL
      _ ≤ c₂ := by nlinarith [norm_nonneg D₁, norm_nonneg pL, hpNorm, hD₁]
  have hDδ : ‖Dδ‖ ≤ 2 * c₂ := by
    calc
      ‖Dδ‖ ≤ ‖D₀.comp pL‖ + ‖D₁.comp pL‖ := norm_sub_le _ _
      _ ≤ 2 * c₂ := by linarith
  have hDA : ‖DA‖ ≤ 1 + c₂ := by
    calc
      ‖DA‖ ≤ ‖qL‖ + ‖D₁.comp pL‖ := norm_sub_le _ _
      _ ≤ 1 + c₂ := by linarith
  have hDi : ‖Di‖ ≤ 2 * c₂ * (d ^ 2)⁻¹ := by
    calc
      ‖Di‖ ≤ ‖ContinuousLinearMap.toSpanSingleton ℝ (-(d ^ 2)⁻¹)‖ * ‖Dδ‖ :=
        (ContinuousLinearMap.toSpanSingleton ℝ (-(d ^ 2)⁻¹)).opNorm_comp_le Dδ
      _ = (d ^ 2)⁻¹ * ‖Dδ‖ := by
        simp [Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (inv_nonneg.mpr (sq_nonneg d))]
      _ ≤ (d ^ 2)⁻¹ * (2 * c₂) :=
        mul_le_mul_of_nonneg_left hDδ (inv_nonneg.mpr (sq_nonneg d))
      _ = 2 * c₂ * (d ^ 2)⁻¹ := by ring
  have hAfac : A * (d ^ 2)⁻¹ ≤ ε⁻¹ := by
    have hdne : d ≠ 0 := ne_of_gt hdpos
    calc
      A * (d ^ 2)⁻¹ ≤ d * (d ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hAd (inv_nonneg.mpr (sq_nonneg d))
      _ = d⁻¹ := by field_simp [hdne]
      _ ≤ ε⁻¹ := by
        simpa [one_div] using one_div_le_one_div_of_le hε hdLower
  have hADi : ‖A • Di‖ ≤ 2 * c₂ * ε⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hApos]
    calc
      A * ‖Di‖ ≤ A * (2 * c₂ * (d ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hDi hApos.le
      _ = 2 * c₂ * (A * (d ^ 2)⁻¹) := by ring
      _ ≤ 2 * c₂ * ε⁻¹ := mul_le_mul_of_nonneg_left hAfac (by positivity)
  have hInvD : ‖d⁻¹ • DA‖ ≤ ε⁻¹ * (1 + c₂) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hdpos.le)]
    calc
      d⁻¹ * ‖DA‖ ≤ d⁻¹ * (1 + c₂) :=
        mul_le_mul_of_nonneg_left hDA (inv_nonneg.mpr hdpos.le)
      _ ≤ ε⁻¹ * (1 + c₂) :=
        mul_le_mul_of_nonneg_right (by
          simpa [one_div] using one_div_le_one_div_of_le hε hdLower)
          (by positivity)
  have hDfrac : ‖Dfrac‖ ≤ ε⁻¹ * (1 + 3 * c₂) := by
    calc
      ‖Dfrac‖ ≤ ‖A • Di‖ + ‖d⁻¹ • DA‖ := norm_add_le _ _
      _ ≤ 2 * c₂ * ε⁻¹ + ε⁻¹ * (1 + c₂) := add_le_add hADi hInvD
      _ = ε⁻¹ * (1 + 3 * c₂) := by ring
  have hDvNorm : ‖Dv‖ ≤ 2 * (1 + 3 * c₂) := by
    change ‖(2 * ε) • Dfrac‖ ≤ 2 * (1 + 3 * c₂)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * ε)]
    calc
      2 * ε * ‖Dfrac‖ ≤ 2 * ε * (ε⁻¹ * (1 + 3 * c₂)) :=
        mul_le_mul_of_nonneg_left hDfrac (by positivity)
      _ = 2 * (1 + 3 * c₂) := by field_simp
  have hpairNorm : ‖pL.prod Dv‖ ≤ 2 * (1 + 3 * c₂) := by
    calc
      ‖pL.prod Dv‖ = max ‖pL‖ ‖Dv‖ := by simp [ContinuousLinearMap.opNorm_prod]
      _ ≤ max 1 (2 * (1 + 3 * c₂)) := max_le_max hpNorm hDvNorm
      _ ≤ 2 * (1 + 3 * c₂) := by
        simp only [max_le_iff]
        constructor
        · have : 1 ≤ 2 * (1 + 3 * c₂) := by nlinarith [hc₂]
          exact this
        · exact le_rfl
  have hmapNorm :
      ‖Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (lp.comp (pL.prod Dv))‖ ≤ 4 * (1 + 3 * c₂) := by
    calc
      _ ≤ ‖Q.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ *
          ‖lp.comp (pL.prod Dv)‖ :=
        Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.opNorm_comp_le _
      _ ≤ 1 * (2 * ‖pL.prod Dv‖) := by
        apply mul_le_mul
        · exact hQsymmNorm
        · calc
            ‖lp.comp (pL.prod Dv)‖ ≤ ‖lp‖ * ‖pL.prod Dv‖ := lp.opNorm_comp_le _
            _ ≤ 2 * ‖pL.prod Dv‖ := mul_le_mul_of_nonneg_right hlpNorm (norm_nonneg _)
        · positivity
        · positivity
      _ = 2 * ‖pL.prod Dv‖ := by ring
      _ ≤ 4 * (1 + 3 * c₂) := by nlinarith [hpairNorm]
  rw [section3C1FlatteningInv_fderiv hε hc₁ h₀ h₁ h₀C1 h₁C1 hgeom a Q hx]
  simpa [section4FlatteningInvDerivative, pL, qL, lp, t, s, d, A, D₀, D₁,
    Dδ, DA, Di, Dfrac, Dv] using hmapNorm


end PaperFormalization.Internal
