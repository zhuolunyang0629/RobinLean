module

public import PaperFormalization.Internal.Section3SlabRegularityLocal
public import PaperFormalization.Internal.Section3SlabRegularityL2
public import PaperFormalization.Internal.Section3C1Representative
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # X2 on the slab boxes from the bundled hypotheses -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabBound

open PaperFormalization PaperFormalization.Section3

/-- X2 on the slab boxes, from the bundled hypotheses `Section3SlabHyp` (real data size). -/
theorem section3_slab_bound (hX1 : section3_dong_ball_statement)
    (hD0b : ∀ (d : ℕ) (F : Type) [NormedAddCommGroup F] (β : ℝ≥0), 0 < β → β ≤ 1 →
      ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → F)
        (δ M K : ℝ), 0 < δ → 0 ≤ M → 0 ≤ K →
        (∀ x ∈ S, ‖f x‖ ≤ K) →
        (∀ x ∈ S, ∀ y ∈ S, dist x y < δ → ‖f x - f y‖ ≤ M * dist x y ^ (β : ℝ)) →
        section3HolderSeminorm β S f ≤ ENNReal.ofReal (M + 2 * K * δ ^ (-(β : ℝ)))) {n : ℕ} (hn : 2 ≤ n)
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {ν K R : ℝ} (hν : 0 < ν) (hK : 0 < K) (hR : 0 < R) :
    ∃ N : ℝ, 0 < N ∧
    ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (r : ℝ), 0 < r → r ≤ R / 2 →
    ∀ (Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
      (Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (B b F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (c f : EuclideanSpace ℝ (Fin n) → ℝ) (D : ℝ≥0∞), D ≠ ⊤ →
    Section3SlabHyp Q β ν K r D.toReal Pₒ w Dw A B b F c f →
    ∃ wt : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 wt (section3ReflBox Q 2 0 r) ∧
      wt =ᵐ[volume.restrict (section3ReflBox Q 2 0 r)] w ∧
      (fun z => gradient wt z) =ᵐ[volume.restrict (section3ReflBox Q 2 0 r)] Dw ∧
      section3SupNorm (section3ReflBox Q 1 0 r) (fderiv ℝ wt) +
          section3HolderSeminorm β (section3ReflBox Q 1 0 r) (fderiv ℝ wt) ≤
        ENNReal.ofReal N * (D + section3AverageL2 (section3ReflBox Q 2 0 r) w) := by
  obtain ⟨N₁, hN₁, hloc⟩ := section3_slab_local_rep hX1 hn hβ0 hβ1 hν hK (ρ₀ := 1) one_pos le_rfl
  set VR := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 + 4 * R))).toReal with hVR
  set CL := max 1 VR with hCL
  set c2 := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))).toReal with hc2
  set Cw := max 1 c2⁻¹ with hCw
  have hCL1 : 1 ≤ CL := le_max_left _ _
  have hCw1 : 1 ≤ Cw := le_max_left _ _
  set T := N₁ * (3 * K + CL) with hT
  set Wc := T + Cw * CL with hWc
  set Hc := T + (T + 4 * K * T + K * Wc + K) / ν + T * K / ν with hHc
  have hT0 : 0 ≤ T := by positivity
  have hWc0 : 0 ≤ Wc := by positivity
  have hHc0 : 0 ≤ Hc := by positivity
  refine ⟨T + Hc + 4 * T + 1, by positivity, ?_⟩
  intro Q r hr hrR Pₒ w Dw A B b F c f D hDt h
  have hD0 : 0 ≤ D.toReal := ENNReal.toReal_nonneg
  obtain ⟨G, hGc, hGae, hGeq⟩ := section3_slab_glued hX1 hn hβ0 hβ1 hν hK Q hr hD0 h
  have hPo : (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = section3ReflBox Q 2 0 r := h.hP
  have hGae' : Dw =ᵐ[volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))] G := by
    rw [hPo]; exact hGae.symm
  obtain ⟨v, hv1, hvae, hvd⟩ := section3_c1_representative n Pₒ w G
    ((has_weak_gradient_on_congr_ae Filter.EventuallyEq.rfl hGae').1 h.weak)
    (by rw [hPo]; exact hGc)
  have hfd : ∀ x ∈ section3ReflBox Q 2 0 r,
      fderiv ℝ v x = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (G x) := by
    intro x hx
    ext1 e
    rw [hvd x (by rw [hPo]; exact hx) e, InnerProductSpace.toDual_apply_apply]
  have hgrad : ∀ x ∈ section3ReflBox Q 2 0 r, gradient v x = G x := by
    intro x hx
    rw [gradient, hfd x hx, LinearIsometryEquiv.symm_apply_apply]
  have hPm : MeasurableSet (section3ReflBox Q 2 0 r) :=
    (section3_refl_isOpen_box Q 2 0 r).measurableSet
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · rw [← hPo]; exact hv1
  · rw [← hPo]; exact hvae
  · filter_upwards [hGae, ae_restrict_mem hPm] with x hx hxP
    rw [hgrad x hxP]
    exact hx
  -- the quantitative bound on `(section3ReflBox Q 1 0 r)`
  set a := (section3AverageL2 (section3ReflBox Q 2 0 r) w).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  set S := D.toReal + a with hS
  have hS0 : 0 ≤ S := by positivity
  have hP0 : volume (section3ReflBox Q 2 0 r) ≠ 0 := by
    refine (section3_refl_isOpen_box Q 2 0 r).measure_ne_zero volume ⟨0, ?_⟩
    show ‖(Q 0).fst‖ < 2 ∧ |(Q 0).snd - 0| < r
    simp [hr]
  have hat : section3AverageL2 (section3ReflBox Q 2 0 r) w ≠ ⊤ :=
    (h.w_L2.smul_measure (ENNReal.inv_ne_top.2 hP0)).eLpNorm_ne_top
  have hP1P : ∀ x ∈ section3ReflBox Q 1 0 r, x ∈ section3ReflBox Q 2 0 r := fun x hx =>
    ⟨hx.1.trans one_lt_two, hx.2⟩
  have hlocal : ∀ x ∈ section3ReflBox Q 1 0 r,
      (∀ y ∈ Metric.ball x (1 / 2) ∩ section3ReflBox Q 2 0 r, ‖G y‖ ≤ T * S) ∧
      ∀ y ∈ Metric.ball x (1 / 2) ∩ section3ReflBox Q 2 0 r,
        dist x y ≤ 1 → ‖G x - G y‖ ≤ Hc * S * dist x y ^ (β : ℝ) := by
    intro x hx
    have hxb := hP1P x hx
    have hball : Metric.ball x 1 ⊆ section3ReflBox Q 2 0 (r + 1) :=
      section3_slab_ball_subset_column Q hxb le_rfl (by linarith [hx.1])
    obtain ⟨Gx, hwBx, hGxc, hGxae, hGxb, hGxh⟩ :=
      hloc Q r D.toReal hr hD0 Pₒ w Dw A B b F c f h x 1 le_rfl le_rfl hball
    have hEq : EqOn G Gx (Metric.ball x (1 / 2) ∩ section3ReflBox Q 2 0 r) :=
      hGeq _ (Metric.isOpen_ball.inter (section3_refl_isOpen_box Q 2 0 r)) inter_subset_right
        Gx (by simpa using hGxc) (by simpa using hGxae)
    have hEx := section3_slab_l2_ball Q hr hrR h.w_L2 hball hwBx
    have hEx' : (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
        (volume.restrict (Metric.ball x 1))).toReal ≤ CL * a := by
      rw [ha]; exact hEx
    have hMr : N₁ * (K * D.toReal + K * D.toReal + K * D.toReal +
        (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
          (volume.restrict (Metric.ball x 1))).toReal) ≤ T * S := by
      rw [hT, hS, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hN₁.le
      nlinarith [mul_nonneg hK.le ha0, mul_nonneg (zero_le_one.trans hCL1) hD0]
    have hEhalf : (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
        (volume.restrict (Metric.ball x (1 / 2)))).toReal ≤ CL * a := by
      refine le_trans (ENNReal.toReal_mono hwBx.eLpNorm_ne_top
        (eLpNorm_mono_measure _ (Measure.restrict_mono
          (Metric.ball_subset_ball (by norm_num)) le_rfl))) hEx'
    have hvol : (volume (Metric.ball x (1 / 2))).toReal = c2 := by
      rw [hc2, Measure.addHaar_ball_center]
    have hDS : D.toReal ≤ S := by rw [hS]; linarith
    have haS : a ≤ S := by rw [hS]; linarith
    have hxO : x ∈ Metric.ball x (1 / 2) ∩ section3ReflBox Q 2 0 r :=
      ⟨Metric.mem_ball_self (by norm_num), hxb⟩
    set Mr := N₁ * (K * D.toReal + K * D.toReal + K * D.toReal +
        (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
          (volume.restrict (Metric.ball x 1))).toReal) with hMrdef
    have hMr0 : 0 ≤ Mr := (norm_nonneg _).trans (hGxb x hxO)
    set W := 2 * Mr * (1 / 2) + max 1 ((volume (Metric.ball x (1 / 2))).toReal)⁻¹ *
        (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
          (volume.restrict (Metric.ball x (1 / 2)))).toReal with hWdef
    have hW : W ≤ Wc * S := by
      rw [hWdef, hvol, ← hCw, hWc]
      have h1 : Cw * (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
          (volume.restrict (Metric.ball x (1 / 2)))).toReal ≤ Cw * (CL * S) :=
        mul_le_mul_of_nonneg_left (hEhalf.trans (mul_le_mul_of_nonneg_left haS
          (zero_le_one.trans hCL1))) (zero_le_one.trans hCw1)
      linarith [h1, hMr]
    refine ⟨fun y hy => ?_, fun y hy hxy => ?_⟩
    · rw [hEq hy]
      exact (hGxb y hy).trans hMr
    · rw [hEq hxO, hEq hy]
      refine (hGxh x hxO y hy hxy).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      calc Mr + (Mr + 4 * K * Mr + K * W + K * D.toReal) / ν + Mr * K / ν
          ≤ T * S + (T * S + 4 * K * (T * S) + K * (Wc * S) + K * S) / ν + T * S * K / ν := by
            gcongr
        _ = Hc * S := by
            rw [hHc]
            field_simp
  have hfdn : ∀ x ∈ (section3ReflBox Q 1 0 r), ‖fderiv ℝ v x‖ = ‖G x‖ := fun x hx => by
    rw [hfd x (hP1P x hx), LinearIsometryEquiv.norm_map]
  have hsup : section3SupNorm (section3ReflBox Q 1 0 r) (fderiv ℝ v) ≤ ENNReal.ofReal (T * S) := by
    rw [section3SupNorm_le_iff _ _ _ (by positivity)]
    intro x hx
    rw [hfdn x hx]
    exact (hlocal x hx).1 x ⟨Metric.mem_ball_self (by norm_num), hP1P x hx⟩
  have hhol : section3HolderSeminorm β (section3ReflBox Q 1 0 r) (fderiv ℝ v) ≤
      ENNReal.ofReal (Hc * S + 2 * (T * S) * (1 / 2) ^ (-(β : ℝ))) := by
    refine hD0b n (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) β hβ0 hβ1.le (section3ReflBox Q 1 0 r) (fderiv ℝ v) (1 / 2)
      (Hc * S) (T * S) (by norm_num) (by positivity) (by positivity) ?_ ?_
    · intro x hx
      rw [hfdn x hx]
      exact (hlocal x hx).1 x ⟨Metric.mem_ball_self (by norm_num), hP1P x hx⟩
    · intro x hx y hy hxy
      rw [hfd x (hP1P x hx), hfd y (hP1P y hy), ← map_sub, LinearIsometryEquiv.norm_map]
      exact (hlocal x hx).2 y ⟨by rw [Metric.mem_ball, dist_comm]; exact hxy, hP1P y hy⟩
        (by linarith)
  have h2β : (1 / 2 : ℝ) ^ (-(β : ℝ)) ≤ 2 := by
    rw [one_div, Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
    calc (2 : ℝ) ^ (β : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hβ1.le)
      _ = 2 := Real.rpow_one 2
  have hTS : 0 ≤ T * S := by positivity
  have hq : 2 * (T * S) * (1 / 2 : ℝ) ^ (-(β : ℝ)) ≤ 2 * (T * S) * 2 :=
    mul_le_mul_of_nonneg_left h2β (by positivity)
  calc section3SupNorm (section3ReflBox Q 1 0 r) (fderiv ℝ v) + section3HolderSeminorm β (section3ReflBox Q 1 0 r) (fderiv ℝ v)
      ≤ ENNReal.ofReal (T * S) +
          ENNReal.ofReal (Hc * S + 2 * (T * S) * (1 / 2) ^ (-(β : ℝ))) := add_le_add hsup hhol
    _ = ENNReal.ofReal (T * S + (Hc * S + 2 * (T * S) * (1 / 2) ^ (-(β : ℝ)))) :=
        (ENNReal.ofReal_add hTS (by positivity)).symm
    _ ≤ ENNReal.ofReal ((T + Hc + 4 * T + 1) * S) := by
        apply ENNReal.ofReal_le_ofReal
        linarith [hq, hS0]
    _ = ENNReal.ofReal (T + Hc + 4 * T + 1) * (D + section3AverageL2 (section3ReflBox Q 2 0 r) w) := by
        rw [ENNReal.ofReal_mul (by positivity), hS, ENNReal.ofReal_add hD0 ha0,
          ENNReal.ofReal_toReal hDt, ha, ENNReal.ofReal_toReal hat]

end SlabBound

end PaperFormalization.Internal

end
