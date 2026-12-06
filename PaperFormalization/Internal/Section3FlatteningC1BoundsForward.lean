module

public import PaperFormalization.Internal.Section3FlatteningC1Determinants
public import PaperFormalization.Internal.Section3AffineGeometry
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
@[expose] public section


open scoped Topology

namespace PaperFormalization.Internal

theorem section3C1FlatteningMap_fderiv_norm_le {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (h₀C1 : ContDiffOn ℝ 1 h₀ (Metric.ball 0 R))
    (h₁C1 : ContDiffOn ℝ 1 h₁ (Metric.ball 0 R))
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {y : Section4FlatteningE n} (hy : y ∈ section4FlatteningY Q ε R) :
    ‖fderiv ℝ (section4FlatteningMap ε h₀ h₁ a Q) y‖ ≤
      2 * (1 + 3 * c₂ + (ε + 2 * c₂ * R ^ 2) / (2 * ε)) := by
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let lpIso := WithLp.prodContinuousLinearEquiv 2 ℝ (Section4FlatteningE (n - 1)) ℝ
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    lpIso.symm.toContinuousLinearMap
  let t := (Q y).fst
  let d := section4FlatteningDelta ε h₀ h₁ t
  let r := ((Q y).snd + ε) / (2 * ε)
  let D₀ := fderiv ℝ h₀ t
  let D₁ := fderiv ℝ h₁ t
  let Dδ := D₀.comp pL - D₁.comp pL
  let Dr := (2 * ε)⁻¹ • qL
  let Dv := D₁.comp pL + (d • Dr + r • Dδ)
  have hy' := hy
  simp only [section4FlatteningY, Set.mem_ofPred_eq] at hy'
  have hz : -ε < (Q y).snd ∧ (Q y).snd < ε := abs_lt.mp hy'.2
  have htball : t ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    simpa [t] using hy'.1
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
  have hval₀ : |h₀ t| ≤ c₂ * ‖t‖ ^ 2 := by
    have h := section3_graph_value_quadratic_bound
      (h := section4FlatteningPair h₀ h₁) hgeom hc₂ (i := 0) htball
    simpa only [section4FlatteningPair_zero] using h
  have hval₁ : |h₁ t| ≤ c₂ * ‖t‖ ^ 2 := by
    have h := section3_graph_value_quadratic_bound
      (h := section4FlatteningPair h₀ h₁) hgeom hc₂ (i := 1) htball
    simpa only [section4FlatteningPair_one] using h
  have htnorm : ‖t‖ ^ 2 ≤ R ^ 2 := by
    have htn : ‖t‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hy'.1
    have hn : 0 ≤ ‖t‖ := norm_nonneg t
    nlinarith [sq_nonneg (‖t‖ - R)]
  have hdpos : 0 < d := by
    dsimp [d]
    exact (section4FlatteningDelta_lower_bound hε hc₁ h₀ h₁ hgeom htball).2
  have hdle : d ≤ ε + 2 * c₂ * R ^ 2 := by
    dsimp [d, section4FlatteningDelta]
    have h₀upper : h₀ t ≤ c₂ * ‖t‖ ^ 2 := le_trans (le_abs_self _) hval₀
    have h₁lower : -h₁ t ≤ c₂ * ‖t‖ ^ 2 := le_trans (neg_le_abs _) hval₁
    nlinarith
  have hr : 0 ≤ r ∧ r ≤ 1 := by
    constructor
    · dsimp [r]
      exact div_nonneg (by linarith [hz.1]) (by positivity)
    · dsimp [r]
      apply (div_le_iff₀ (by positivity : 0 < 2 * ε)).2
      linarith [hz.2]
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
      _ ≤ c₂ := by
        nlinarith [norm_nonneg D₀, norm_nonneg pL, hpNorm, hD₀]
  have hD₁p : ‖D₁.comp pL‖ ≤ c₂ := by
    calc
      ‖D₁.comp pL‖ ≤ ‖D₁‖ * ‖pL‖ := D₁.opNorm_comp_le pL
      _ ≤ c₂ := by nlinarith [norm_nonneg D₁, norm_nonneg pL, hpNorm, hD₁]
  have hDδ : ‖Dδ‖ ≤ 2 * c₂ := by
    calc
      ‖Dδ‖ ≤ ‖D₀.comp pL‖ + ‖D₁.comp pL‖ := norm_sub_le _ _
      _ ≤ 2 * c₂ := by linarith
  have hDr : ‖Dr‖ ≤ (2 * ε)⁻¹ := by
    change ‖(2 * ε)⁻¹ • qL‖ ≤ (2 * ε)⁻¹
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc
      (2 * ε)⁻¹ * ‖qL‖ ≤ (2 * ε)⁻¹ * 1 := mul_le_mul_of_nonneg_left hqNorm
        (inv_nonneg.mpr (show 0 ≤ 2 * ε by positivity))
      _ = (2 * ε)⁻¹ := by ring
  have hdDr : ‖d • Dr‖ ≤ d / (2 * ε) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdpos]
    calc
      d * ‖Dr‖ ≤ d * (2 * ε)⁻¹ := mul_le_mul_of_nonneg_left hDr hdpos.le
      _ = d / (2 * ε) := by rw [div_eq_mul_inv]
  have hrDδ : ‖r • Dδ‖ ≤ 2 * c₂ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    calc
      r * ‖Dδ‖ ≤ 1 * ‖Dδ‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg Dδ)
      _ ≤ 2 * c₂ := by simpa using hDδ
  have hDv : ‖Dv‖ ≤ 3 * c₂ + d / (2 * ε) := by
    calc
      ‖Dv‖ ≤ ‖D₁.comp pL‖ + ‖d • Dr + r • Dδ‖ := norm_add_le _ _
      _ ≤ c₂ + (‖d • Dr‖ + ‖r • Dδ‖) := by
        exact add_le_add hD₁p (norm_add_le _ _)
      _ ≤ c₂ + (d / (2 * ε) + 2 * c₂) := by linarith
      _ = 3 * c₂ + d / (2 * ε) := by ring
  let K := 3 * c₂ + d / (2 * ε)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKle : K ≤ 3 * c₂ + (ε + 2 * c₂ * R ^ 2) / (2 * ε) := by
    dsimp [K]
    exact add_le_add (le_refl _) (div_le_div_of_nonneg_right hdle (by positivity))
  have hDv' : ‖Dv‖ ≤ K := by simpa [K] using hDv
  have hpairNorm : ‖pL.prod Dv‖ ≤ 1 + K := by
    calc
      ‖pL.prod Dv‖ = max ‖pL‖ ‖Dv‖ := by simp [ContinuousLinearMap.opNorm_prod]
      _ ≤ max 1 K := max_le_max hpNorm hDv'
      _ ≤ 1 + K := by simp only [max_le_iff]; constructor <;> linarith [hK]
  have hmapNorm :
      ‖Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (lp.comp (pL.prod Dv))‖ ≤ 2 * (1 + K) := by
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
      _ ≤ 2 * (1 + K) := mul_le_mul_of_nonneg_left hpairNorm (by norm_num)
  rw [section3C1FlatteningMap_fderiv hε hc₁ h₀ h₁ h₀C1 h₁C1 hgeom a Q hy]
  calc
    _ ≤ 2 * (1 + K) := by
      simpa [section4FlatteningMapDerivative, pL, qL, lp, t, d, r, D₀, D₁,
        Dδ, Dr, Dv, K] using hmapNorm
    _ ≤ 2 * (1 + 3 * c₂ + (ε + 2 * c₂ * R ^ 2) / (2 * ε)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      nlinarith [hKle]


end PaperFormalization.Internal
