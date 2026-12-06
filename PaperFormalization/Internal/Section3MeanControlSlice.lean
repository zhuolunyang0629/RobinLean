module

public import PaperFormalization.Internal.Section3MeanControlBump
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

/-! # Section 3 mean control: per-slice integration by parts

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

theorem section3MC_integrableOn_ball {d : ℕ} {ξ : E d} {r : ℝ} {f : E d → ℝ}
    (hf : ContinuousOn f (Metric.ball ξ (2 * r))) (hr : 0 < r) :
    IntegrableOn f (Metric.ball ξ r) := by
  have hsub : Metric.closedBall ξ r ⊆ Metric.ball ξ (2 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  exact ((hf.mono hsub).integrableOn_compact (isCompact_closedBall ξ r)).mono_set
    Metric.ball_subset_closedBall

/-- Integral of a function supported in `closedBall ξ (r/2)` bounded on `ball ξ r`. -/
theorem section3MC_integral_le_of_tsupport {d : ℕ} {ξ : E d} {r : ℝ} (hr : 0 < r)
    {f g : E d → ℝ} (hfs : ∀ t, t ∉ Metric.ball ξ r → f t = 0)
    (hfi : Integrable f) (hgi : IntegrableOn g (Metric.ball ξ r))
    (hfg : ∀ t ∈ Metric.ball ξ r, f t ≤ g t) :
    ∫ t, f t ≤ ∫ t in Metric.ball ξ r, g t := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball ξ r) hfs]
  exact setIntegral_mono_on hfi.integrableOn hgi Metric.isOpen_ball.measurableSet hfg

/-- The per-slice integration by parts bound for the tangential test term. -/
theorem section3MC_abs_integral_le_of_tsupport {d : ℕ} {ξ : E d} {r : ℝ} (hr : 0 < r)
    {F G : E d → ℝ} (hFs : ∀ t, t ∉ Metric.ball ξ r → F t = 0)
    (hFi : Integrable F) (hGi : IntegrableOn G (Metric.ball ξ r))
    (hFG : ∀ t ∈ Metric.ball ξ r, |F t| ≤ G t) :
    |∫ t, F t| ≤ ∫ t in Metric.ball ξ r, G t :=
  (abs_integral_le_integral_abs).trans
    (section3MC_integral_le_of_tsupport hr (fun t ht => by simp [hFs t ht]) hFi.abs hGi hFG)

theorem section3MC_slice_bound {d : ℕ} {ξ : E d} {r : ℝ} (hr : 0 < r)
    {φ ρ V : E d → ℝ} {c : Fin d → E d → ℝ} {m M₁ M₂ P P' K : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.closedBall ξ (r / 2))
    (hM₁ : ∀ t w, |fderiv ℝ φ t w| ≤ M₁ / r * ‖w‖)
    (hM₂ : ∀ t w, |fderiv ℝ (fun t => fderiv ℝ φ t w) t w| ≤ M₂ / r ^ 2 * ‖w‖ ^ 2)
    (hρ : ContDiffOn ℝ 1 ρ (Metric.ball ξ (2 * r)))
    (hV : ContDiffOn ℝ 1 V (Metric.ball ξ (2 * r)))
    (hc : ∀ j, ContinuousOn (c j) (Metric.ball ξ (2 * r)))
    (hρb : ∀ t ∈ Metric.ball ξ r, 0 ≤ ρ t ∧ ρ t ≤ P)
    (hρ' : ∀ t ∈ Metric.ball ξ r, ∀ w, |fderiv ℝ ρ t w| ≤ P' * ‖w‖)
    (hcb : ∀ j, ∀ t ∈ Metric.ball ξ r, |c j t| ≤ K) :
    |∫ t, ρ t * ∑ j, fderiv ℝ φ t (EuclideanSpace.single j 1) *
        (fderiv ℝ V t (EuclideanSpace.single j 1) - c j t)| ≤
      d * (M₂ / r ^ 2 * P + M₁ / r * P') * (∫ t in Metric.ball ξ r, |V t - m|) +
        d * (M₁ / r * P * K) * (volume (Metric.ball ξ r)).toReal := by
  set B := Metric.ball ξ r with hB
  set U := Metric.ball ξ (2 * r) with hU
  have hUo : IsOpen U := Metric.isOpen_ball
  have hBU : Metric.closedBall ξ (r / 2) ⊆ U := Metric.closedBall_subset_ball (by linarith)
  have hsB : Metric.closedBall ξ (r / 2) ⊆ B := Metric.closedBall_subset_ball (by linarith)
  have hBU' : B ⊆ U := Metric.ball_subset_ball (by linarith)
  let e : Fin d → E d := fun j => EuclideanSpace.single j 1
  have he (j : Fin d) : ‖e j‖ = 1 := by simp [e]
  -- directional derivatives of the bump
  let f : Fin d → E d → ℝ := fun j t => fderiv ℝ φ t (e j)
  have hf2 (j : Fin d) : ContDiff ℝ 2 (f j) :=
    ((hφ.fderiv_right (m := 2) (by simp)).clm_apply contDiff_const)
  have hfc (j : Fin d) : HasCompactSupport (f j) := hφc.fderiv_apply (𝕜 := ℝ) (e j)
  have hfs (j : Fin d) : tsupport (f j) ⊆ Metric.closedBall ξ (r / 2) :=
    (tsupport_fderiv_apply_subset ℝ (e j)).trans hφs
  have hfzero (j : Fin d) (t : E d) (ht : t ∉ B) : f j t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (hsB (hfs j h)))
  have hf'zero (j : Fin d) (t : E d) (ht : t ∉ B) : fderiv ℝ (f j) t (e j) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun t => fderiv ℝ (f j) t (e j))
      (fun h => ht (hsB (hfs j ((tsupport_fderiv_apply_subset ℝ (e j)) h))))
  -- the product g = ρ (V - m)
  let g : E d → ℝ := fun t => ρ t * (V t - m)
  have hg : ContDiffOn ℝ 1 g U := hρ.mul (hV.sub contDiffOn_const)
  have hgd (t : E d) (ht : t ∈ U) (w : E d) :
      fderiv ℝ g t w = fderiv ℝ ρ t w * (V t - m) + ρ t * fderiv ℝ V t w := by
    have hρd : DifferentiableAt ℝ ρ t :=
      (hρ.differentiableOn one_ne_zero t ht).differentiableAt (hUo.mem_nhds ht)
    have hVd : DifferentiableAt ℝ V t :=
      (hV.differentiableOn one_ne_zero t ht).differentiableAt (hUo.mem_nhds ht)
    have hd : HasFDerivAt (fun y => ρ y * (V y - m))
        (ρ t • fderiv ℝ V t + (V t - m) • fderiv ℝ ρ t) t :=
      hρd.hasFDerivAt.mul (hVd.hasFDerivAt.sub_const m)
    change fderiv ℝ (fun y => ρ y * (V y - m)) t w = _
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hρc : ContinuousOn ρ U := hρ.continuousOn
  have hVc : ContinuousOn V U := hV.continuousOn
  have hdV (j : Fin d) : ContinuousOn (fun t => fderiv ℝ V t (e j)) U :=
    (hV.continuousOn_fderiv_of_isOpen hUo le_rfl).clm_apply continuousOn_const
  have hdρ (j : Fin d) : ContinuousOn (fun t => fderiv ℝ ρ t (e j)) U :=
    (hρ.continuousOn_fderiv_of_isOpen hUo le_rfl).clm_apply continuousOn_const
  have hfU (j : Fin d) : tsupport (f j) ⊆ U := (hfs j).trans hBU
  have hfcont (j : Fin d) : Continuous (f j) := (hf2 j).continuous
  have hI1 (j : Fin d) : Integrable (fun t => f j t * (ρ t * fderiv ℝ V t (e j))) :=
    section3MC_integrable_mul_of_tsupport hUo (hfcont j) (hfc j) (hfU j) (hρc.mul (hdV j))
  have hI2 (j : Fin d) : Integrable (fun t => f j t * (ρ t * c j t)) :=
    section3MC_integrable_mul_of_tsupport hUo (hfcont j) (hfc j) (hfU j) (hρc.mul (hc j))
  have hI3 (j : Fin d) : Integrable (fun t => f j t * (fderiv ℝ ρ t (e j) * (V t - m))) :=
    section3MC_integrable_mul_of_tsupport hUo (hfcont j) (hfc j) (hfU j)
      ((hdρ j).mul (hVc.sub continuousOn_const))
  have hI4 (j : Fin d) : Integrable (fun t => f j t * fderiv ℝ g t (e j)) :=
    section3MC_integrable_mul_of_tsupport hUo (hfcont j) (hfc j) (hfU j)
      ((hg.continuousOn_fderiv_of_isOpen hUo le_rfl).clm_apply continuousOn_const)
  have hDf (j : Fin d) : Continuous (fun t => fderiv ℝ (f j) t (e j)) :=
    ((hf2 j).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDfc (j : Fin d) : HasCompactSupport (fun t => fderiv ℝ (f j) t (e j)) :=
    (hfc j).fderiv_apply (𝕜 := ℝ) (e j)
  have hDfU (j : Fin d) : tsupport (fun t => fderiv ℝ (f j) t (e j)) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (e j)).trans (hfU j)
  have hI5 (j : Fin d) : Integrable (fun t => fderiv ℝ (f j) t (e j) * g t) :=
    section3MC_integrable_mul_of_tsupport hUo (hDf j) (hDfc j) (hDfU j)
      (hρc.mul (hVc.sub continuousOn_const))
  -- pointwise rewriting of the integrand
  have hpt (t : E d) : ρ t * ∑ j, fderiv ℝ φ t (e j) * (fderiv ℝ V t (e j) - c j t) =
      ∑ j, ((f j t * fderiv ℝ g t (e j) - f j t * (fderiv ℝ ρ t (e j) * (V t - m))) -
        f j t * (ρ t * c j t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ht : t ∈ U
    · rw [hgd t ht]
      simp only [f]
      ring
    · have hz : f j t = 0 := hfzero j t (fun hb => ht (hBU' hb))
      have hz' : fderiv ℝ φ t (e j) = 0 := hz
      rw [hz', hz]
      ring
  have hint : ∫ t, ρ t * ∑ j, fderiv ℝ φ t (e j) * (fderiv ℝ V t (e j) - c j t) =
      ∑ j, (((-∫ t, fderiv ℝ (f j) t (e j) * g t) -
        ∫ t, f j t * (fderiv ℝ ρ t (e j) * (V t - m))) - ∫ t, f j t * (ρ t * c j t)) := by
    simp_rw [hpt]
    have hI43 (j : Fin d) : Integrable (fun t => f j t * fderiv ℝ g t (e j) -
        f j t * (fderiv ℝ ρ t (e j) * (V t - m))) := (hI4 j).sub (hI3 j)
    have hI432 (j : Fin d) : Integrable (fun t => f j t * fderiv ℝ g t (e j) -
        f j t * (fderiv ℝ ρ t (e j) * (V t - m)) - f j t * (ρ t * c j t)) :=
      (hI43 j).sub (hI2 j)
    rw [integral_finsetSum Finset.univ (fun j _ => hI432 j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_sub (hI43 j) (hI2 j), integral_sub (hI4 j) (hI3 j),
      section3MC_ibp_of_tsupport hUo (hf2 j) (hfc j) (hfU j) hg (e j)]
  have hVi : IntegrableOn (fun t => |V t - m|) B :=
    section3MC_integrableOn_ball ((hVc.sub continuousOn_const).abs) hr
  have hb1 (j : Fin d) : |∫ t, fderiv ℝ (f j) t (e j) * g t| ≤
      ∫ t in B, M₂ / r ^ 2 * P * |V t - m| := by
    refine section3MC_abs_integral_le_of_tsupport hr (fun t ht => by simp [hf'zero j t ht]) (hI5 j)
      (hVi.const_mul _) fun t ht => ?_
    have h1 := hM₂ t (e j)
    rw [he, one_pow, mul_one] at h1
    obtain ⟨hρ0, hρP⟩ := hρb t ht
    rw [abs_mul]
    simp only [g, abs_mul, abs_of_nonneg hρ0]
    calc |fderiv ℝ (f j) t (e j)| * (ρ t * |V t - m|) ≤ M₂ / r ^ 2 * (P * |V t - m|) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right hρP (abs_nonneg _))
            (mul_nonneg hρ0 (abs_nonneg _)) ((abs_nonneg _).trans h1)
      _ = M₂ / r ^ 2 * P * |V t - m| := by ring
  have hb2 (j : Fin d) : |∫ t, f j t * (fderiv ℝ ρ t (e j) * (V t - m))| ≤
      ∫ t in B, M₁ / r * P' * |V t - m| := by
    refine section3MC_abs_integral_le_of_tsupport hr (fun t ht => by simp [hfzero j t ht]) (hI3 j)
      (hVi.const_mul _) fun t ht => ?_
    have h1 := hM₁ t (e j)
    have h2 := hρ' t ht (e j)
    rw [he, mul_one] at h1 h2
    rw [abs_mul, abs_mul]
    calc |f j t| * (|fderiv ℝ ρ t (e j)| * |V t - m|) ≤ M₁ / r * (P' * |V t - m|) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans h1)
      _ = M₁ / r * P' * |V t - m| := by ring
  have hb3 (j : Fin d) : |∫ t, f j t * (ρ t * c j t)| ≤ ∫ t in B, M₁ / r * P * K := by
    refine section3MC_abs_integral_le_of_tsupport hr (fun t ht => by simp [hfzero j t ht]) (hI2 j)
      (integrableOn_const (measure_ball_lt_top).ne) fun t ht => ?_
    have h1 := hM₁ t (e j)
    rw [he, mul_one] at h1
    obtain ⟨hρ0, hρP⟩ := hρb t ht
    rw [abs_mul, abs_mul, abs_of_nonneg hρ0]
    calc |f j t| * (ρ t * |c j t|) ≤ M₁ / r * (P * K) :=
          mul_le_mul h1 (mul_le_mul hρP (hcb j t ht) (abs_nonneg _) (hρ0.trans hρP))
            (mul_nonneg hρ0 (abs_nonneg _)) ((abs_nonneg _).trans h1)
      _ = M₁ / r * P * K := by ring
  have hconst : ∫ t in B, M₁ / r * P * K = M₁ / r * P * K * (volume B).toReal := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
  rw [hint]
  calc |∑ j, (((-∫ t, fderiv ℝ (f j) t (e j) * g t) -
        ∫ t, f j t * (fderiv ℝ ρ t (e j) * (V t - m))) - ∫ t, f j t * (ρ t * c j t))|
      ≤ ∑ j, |((-∫ t, fderiv ℝ (f j) t (e j) * g t) -
        ∫ t, f j t * (fderiv ℝ ρ t (e j) * (V t - m))) - ∫ t, f j t * (ρ t * c j t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, (((M₂ / r ^ 2 * P + M₁ / r * P') * ∫ t in B, |V t - m|) +
          M₁ / r * P * K * (volume B).toReal) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have e1 := hb1 j
        have e2 := hb2 j
        have e3 := hb3 j
        rw [integral_const_mul] at e1 e2
        rw [hconst] at e3
        set A1 := ∫ t, fderiv ℝ (f j) t (e j) * g t
        set A2 := ∫ t, f j t * (fderiv ℝ ρ t (e j) * (V t - m))
        set A3 := ∫ t, f j t * (ρ t * c j t)
        set I := ∫ t in B, |V t - m|
        have hsum : |(-A1 - A2) - A3| ≤ |A1| + |A2| + |A3| := by
          rw [abs_le]
          constructor <;> linarith [le_abs_self A1, neg_abs_le A1, le_abs_self A2, neg_abs_le A2,
            le_abs_self A3, neg_abs_le A3]
        calc |(-A1 - A2) - A3| ≤ |A1| + |A2| + |A3| := hsum
          _ ≤ M₂ / r ^ 2 * P * I + M₁ / r * P' * I + M₁ / r * P * K * (volume B).toReal := by
            linarith
          _ = (M₂ / r ^ 2 * P + M₁ / r * P') * I + M₁ / r * P * K * (volume B).toReal := by
            ring
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end PaperFormalization.Internal
