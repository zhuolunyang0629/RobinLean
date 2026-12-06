module

public import PaperFormalization.Internal.Section3MeanControlVolume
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

/-! # Section 3 mean control: per-slice bound of the test term

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Per-slice bound for the tangential test term (fixed vertical coordinate `z`). -/
theorem section3MC_volume_slice {n : ℕ} {ε R c₁ c₂ r κ₂ M₁ M₂ S m z : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hc₂ : 0 < c₂) (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) {ξ : E (n - 1)}
    (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hnorm : ∀ t ∈ Metric.ball ξ r, ‖t‖ ≤ 5 * r)
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      0 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2)
    {φ : E (n - 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.closedBall ξ (r / 2))
    (hM₁ : ∀ t w, |fderiv ℝ φ t w| ≤ M₁ / r * ‖w‖)
    (hM₂ : ∀ t w, |fderiv ℝ (fun t => fderiv ℝ φ t w) t w| ≤ M₂ / r ^ 2 * ‖w‖ ^ 2)
    {N₂ : Set (E n)} (hN₂o : IsOpen N₂) {v : E n → ℝ} (hv : ContDiffOn ℝ 1 v N₂)
    (hXN : ∀ z ∈ Ioo (-ε) ε, ∀ t ∈ Metric.ball ξ (2 * r), a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))) ∈ N₂)
    (hS : ∀ x ∈ N₂, |fderiv ℝ v x (Q.symm (WithLp.toLp 2 (0, 1)))| ≤ S)
    (hz : z ∈ Ioo (-ε) ε) :
    let Xc : ℝ → E (n - 1) → E n := fun z t =>
      a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))
    let F : E (n - 1) × ℝ → ℝ := fun p =>
      (ε + h 0 p.1 - h 1 p.1) / (2 * ε) * ∑ j, fderiv ℝ φ p.1 (EuclideanSpace.single j 1) *
        (fderiv ℝ (fun t => v (Xc p.2 t)) p.1 (EuclideanSpace.single j 1) -
          (fderiv ℝ (h 1) p.1 (EuclideanSpace.single j 1) +
            (fderiv ℝ (h 0) p.1 (EuclideanSpace.single j 1) -
              fderiv ℝ (h 1) p.1 (EuclideanSpace.single j 1)) * ((p.2 + ε) / (2 * ε))) *
            fderiv ℝ v (Xc p.2 p.1) (Q.symm (WithLp.toLp 2 (0, 1))))
    |∫ t, F (t, z) ∂(volume.restrict (Metric.ball 0 R))| ≤
      ((n - 1 : ℕ) : ℝ) * (M₂ / r ^ 2 * (κ₂ * r ^ 2 / (2 * ε)) +
          M₁ / r * (2 * c₂ * (5 * r) / (2 * ε))) *
        (∫ t in Metric.ball ξ r, |v (Xc z t) - m|) +
      ((n - 1 : ℕ) : ℝ) * (M₁ / r * (κ₂ * r ^ 2 / (2 * ε)) * (3 * c₂ * (5 * r) * S)) *
        (volume (Metric.ball ξ r)).toReal := by
  intro Xc F
  have hC1 := section3C1_graph_contDiffOn h hgeom
  set B := Metric.ball ξ r with hB
  set I := Ioo (-ε) ε with hI
  have hBU : B ⊆ Metric.ball ξ (2 * r) := Metric.ball_subset_ball (by linarith)
  set P : ℝ := κ₂ * r ^ 2 / (2 * ε) with hP
  set P' : ℝ := 2 * c₂ * (5 * r) / (2 * ε) with hP'
  set K : ℝ := 3 * c₂ * (5 * r) * S with hK
  have hzero : ∀ t, t ∉ Metric.ball 0 R → F (t, z) = 0 := by
    intro t ht
    have hnt : t ∉ tsupport φ := fun h' => ht (hball (hBU
      (Metric.closedBall_subset_ball (by linarith) (hφs h'))))
    have hz0 : fderiv ℝ φ t = 0 := fderiv_of_notMem_tsupport ℝ hnt
    simp [F, hz0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hVc : ContDiffOn ℝ 1 (fun t => v (Xc z t)) (Metric.ball ξ (2 * r)) :=
    hv.comp ((section3MC_fibre_contDiffOn z h hgeom a Q).mono hball)
      (fun t ht => hXN z hz t ht)
  have hρc : ContDiffOn ℝ 1 (fun t => (ε + h 0 t - h 1 t) / (2 * ε)) (Metric.ball ξ (2 * r)) :=
    (((contDiffOn_const.add hC1.1).sub hC1.2).div_const _).mono hball
  have hD0 : ContinuousOn (fderiv ℝ (h 0)) (Metric.ball 0 R) :=
    hC1.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hD1 : ContinuousOn (fderiv ℝ (h 1)) (Metric.ball 0 R) :=
    hC1.2.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hDv : ContinuousOn (fun t => fderiv ℝ v (Xc z t) (Q.symm (WithLp.toLp 2 (0, 1))))
      (Metric.ball ξ (2 * r)) :=
    ((hv.continuousOn_fderiv_of_isOpen hN₂o le_rfl).comp
      ((section3MC_fibre_contDiffOn z h hgeom a Q).continuousOn.mono hball)
      (fun t ht => hXN z hz t ht)).clm_apply continuousOn_const
  have hcj : ∀ j : Fin (n - 1), ContinuousOn (fun t =>
      (fderiv ℝ (h 1) t (EuclideanSpace.single j 1) +
        (fderiv ℝ (h 0) t (EuclideanSpace.single j 1) -
          fderiv ℝ (h 1) t (EuclideanSpace.single j 1)) * ((z + ε) / (2 * ε))) *
        fderiv ℝ v (Xc z t) (Q.symm (WithLp.toLp 2 (0, 1)))) (Metric.ball ξ (2 * r)) := by
    intro j
    exact ((((hD1.mono hball).clm_apply continuousOn_const).add
      ((((hD0.mono hball).clm_apply continuousOn_const).sub
        ((hD1.mono hball).clm_apply continuousOn_const)).mul continuousOn_const)).mul hDv)
  have hρb : ∀ t ∈ Metric.ball ξ r, 0 ≤ (ε + h 0 t - h 1 t) / (2 * ε) ∧
      (ε + h 0 t - h 1 t) / (2 * ε) ≤ P := by
    intro t ht
    obtain ⟨h0, h1⟩ := hthick t (hBU ht)
    exact ⟨div_nonneg h0 (by linarith), div_le_div_of_nonneg_right h1 (by linarith)⟩
  have hρ' : ∀ t ∈ Metric.ball ξ r, ∀ w,
      |fderiv ℝ (fun t => (ε + h 0 t - h 1 t) / (2 * ε)) t w| ≤ P' * ‖w‖ := by
    intro t ht w
    have ht0 : t ∈ Metric.ball 0 R := hball (hBU ht)
    have h0d := (hC1.1.differentiableOn one_ne_zero t ht0).differentiableAt
      (Metric.isOpen_ball.mem_nhds ht0)
    have h1d := (hC1.2.differentiableOn one_ne_zero t ht0).differentiableAt
      (Metric.isOpen_ball.mem_nhds ht0)
    have hd : fderiv ℝ (fun t => (ε + h 0 t - h 1 t) / (2 * ε)) t w =
        (fderiv ℝ (h 0) t w - fderiv ℝ (h 1) t w) / (2 * ε) := by
      have hfun : (fun t => (ε + h 0 t - h 1 t) / (2 * ε)) =
          fun t => (ε + h 0 t - h 1 t) * (2 * ε)⁻¹ := by
        funext t
        ring
      have hfd : HasFDerivAt (fun t => (ε + h 0 t - h 1 t) * (2 * ε)⁻¹)
          ((2 * ε)⁻¹ • (fderiv ℝ (h 0) t - fderiv ℝ (h 1) t)) t :=
        HasFDerivAt.mul_const (HasFDerivAt.sub (h0d.hasFDerivAt.const_add ε)
          h1d.hasFDerivAt) (2 * ε)⁻¹
      rw [hfun, hfd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
      ring
    rw [hd, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)]
    have e0 := (fderiv ℝ (h 0) t).le_opNorm w
    have e1 := (fderiv ℝ (h 1) t).le_opNorm w
    have b0 := section3_graph_deriv_at_le hgeom hc₂ 0 ht0
    have b1 := section3_graph_deriv_at_le hgeom hc₂ 1 ht0
    have hn5 := hnorm t ht
    rw [hP', div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    rw [Real.norm_eq_abs] at e0 e1
    calc |fderiv ℝ (h 0) t w - fderiv ℝ (h 1) t w|
        ≤ |fderiv ℝ (h 0) t w| + |fderiv ℝ (h 1) t w| := abs_sub_le_iff.mpr
          ⟨by linarith [le_abs_self (fderiv ℝ (h 0) t w), neg_abs_le (fderiv ℝ (h 1) t w)],
           by linarith [neg_abs_le (fderiv ℝ (h 0) t w), le_abs_self (fderiv ℝ (h 1) t w)]⟩
      _ ≤ ‖fderiv ℝ (h 0) t‖ * ‖w‖ + ‖fderiv ℝ (h 1) t‖ * ‖w‖ := add_le_add e0 e1
      _ ≤ c₂ * ‖t‖ * ‖w‖ + c₂ * ‖t‖ * ‖w‖ := by gcongr
      _ ≤ c₂ * (5 * r) * ‖w‖ + c₂ * (5 * r) * ‖w‖ := by gcongr
      _ = 2 * c₂ * (5 * r) * ‖w‖ := by ring
  have hcb : ∀ j : Fin (n - 1), ∀ t ∈ Metric.ball ξ r,
      |(fderiv ℝ (h 1) t (EuclideanSpace.single j 1) +
        (fderiv ℝ (h 0) t (EuclideanSpace.single j 1) -
          fderiv ℝ (h 1) t (EuclideanSpace.single j 1)) * ((z + ε) / (2 * ε))) *
        fderiv ℝ v (Xc z t) (Q.symm (WithLp.toLp 2 (0, 1)))| ≤ K := by
    intro j t ht
    have ht0 : t ∈ Metric.ball 0 R := hball (hBU ht)
    have hσ0 : 0 ≤ (z + ε) / (2 * ε) := div_nonneg (by linarith [hz.1]) (by linarith)
    have hσ1 : (z + ε) / (2 * ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hz.2])
    have hn5 := hnorm t ht
    have hej : ‖(EuclideanSpace.single j (1 : ℝ) : E (n - 1))‖ = 1 := by simp
    have e0 := (fderiv ℝ (h 0) t).le_opNorm (EuclideanSpace.single j 1)
    have e1 := (fderiv ℝ (h 1) t).le_opNorm (EuclideanSpace.single j 1)
    rw [hej, mul_one, Real.norm_eq_abs] at e0 e1
    have b0 := section3_graph_deriv_at_le hgeom hc₂ 0 ht0
    have b1 := section3_graph_deriv_at_le hgeom hc₂ 1 ht0
    have hA0 : |fderiv ℝ (h 0) t (EuclideanSpace.single j 1)| ≤ c₂ * (5 * r) :=
      e0.trans (b0.trans (by gcongr))
    have hA1 : |fderiv ℝ (h 1) t (EuclideanSpace.single j 1)| ≤ c₂ * (5 * r) :=
      e1.trans (b1.trans (by gcongr))
    have hDvS := hS _ (hXN z hz t (hBU ht))
    rw [abs_mul, hK]
    have hζ : |fderiv ℝ (h 1) t (EuclideanSpace.single j 1) +
        (fderiv ℝ (h 0) t (EuclideanSpace.single j 1) -
          fderiv ℝ (h 1) t (EuclideanSpace.single j 1)) * ((z + ε) / (2 * ε))| ≤
        3 * c₂ * (5 * r) := by
      set x0 := fderiv ℝ (h 0) t (EuclideanSpace.single j 1)
      set x1 := fderiv ℝ (h 1) t (EuclideanSpace.single j 1)
      set σ := (z + ε) / (2 * ε)
      have hprod : |(x0 - x1) * σ| ≤ |x0 - x1| := by
        rw [abs_mul, abs_of_nonneg hσ0]
        exact mul_le_of_le_one_right (abs_nonneg _) hσ1
      have hdiff : |x0 - x1| ≤ |x0| + |x1| := abs_sub_le_iff.mpr
        ⟨by linarith [le_abs_self x0, neg_abs_le x1], by linarith [neg_abs_le x0, le_abs_self x1]⟩
      calc |x1 + (x0 - x1) * σ| ≤ |x1| + |(x0 - x1) * σ| := abs_add_le _ _
        _ ≤ 3 * c₂ * (5 * r) := by linarith
    exact mul_le_mul hζ hDvS (abs_nonneg _) (by positivity)
  exact section3MC_slice_bound (ρ := fun t => (ε + h 0 t - h 1 t) / (2 * ε))
    (V := fun t => v (Xc z t)) (m := m) hr hφ hφc hφs hM₁ hM₂ hρc hVc hcj hρb hρ' hcb

end PaperFormalization.Internal
