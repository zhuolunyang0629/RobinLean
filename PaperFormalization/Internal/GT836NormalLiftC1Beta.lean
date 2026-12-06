module

public import PaperFormalization.Internal.GT836NormalLiftChart
public import PaperFormalization.Internal.GT836NormalLiftExtension
public import PaperFormalization.Frozen.Section2C1BetaNorm
import Mathlib.Tactic.Linarith

/-! # The local normal lift (`gt836_normal_lift`) -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal Topology ContDiff Convolution

namespace PaperFormalization.Internal

/-- The `C¹,β` quantity of the ambient lift is linear in the datum norm. -/
theorem gt836_globalNormalLift_c1beta_le {n : ℕ} (j : Fin n)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ z, 0 ≤ ρ z) (hs : ∀ z, ρ z ≠ 0 → ‖z‖ ≤ 1)
    (hm : (∫ z, ρ z) = 1)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β ≤ 1) {r : ℝ} (hr : 0 < r)
    {N : ℝ≥0∞} (hN : N ≠ ⊤)
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH : HolderWith N.toNNReal β H)
    (hB : ∀ x, |H x| ≤ N.toReal)
    (hw : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      DifferentiableAt ℝ (gt836_globalNormalLift j ρ H) x) :
    PaperFormalization.Section2.section2C1BetaNorm β
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
        ⟨gt836_globalNormalLift j ρ H, hw⟩ ≤
      ENNReal.ofReal (r + 3 * gt836_normalFieldMass ρ + 1) * N := by
  set S := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  set w := gt836_globalNormalLift j ρ H
  set m := gt836_normalFieldMass ρ
  set Nr := N.toReal
  have hm0 : 0 ≤ m := gt836_normalFieldMass_nonneg ρ
  have hNr : 0 ≤ Nr := ENNReal.toReal_nonneg
  have hD1 := gt836_globalNormalLift_fderiv_norm_le j hρ hc hn hs hm hβ hH hB
  have hD2 := gt836_globalNormalLift_fderiv_holder_bound j hρ hc hn hs hm hβ hβ1 hH
  have hval := gt836_globalNormalLift_abs_le j hρ.continuous hc hn hm (hH.continuous hβ) hB hr
  have h1 : PaperFormalization.Section3.section3SupNorm S w ≤ ENNReal.ofReal (r * Nr) := by
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    simpa only [Real.norm_eq_abs] using hval x x.2
  have h2 : PaperFormalization.Section3.section3SupNorm S (fderiv ℝ w) ≤
      ENNReal.ofReal (Nr * m) :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (hD1 x)
  let C : ℝ≥0 := N.toNNReal * (2 * m).toNNReal
  have hC : (C : ℝ) = Nr * (2 * m) := by
    simp only [C, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg zero_le_two hm0),
      ENNReal.coe_toNNReal_eq_toReal, Nr]
  have hW : HolderWith C β (fderiv ℝ w) := by
    apply gt836_holderWith_of_norm_le
    intro x y
    have hxy := hD2 x y
    rw [ENNReal.coe_toNNReal_eq_toReal] at hxy
    rw [hC]
    exact hxy
  have h3 : PaperFormalization.Section3.section3HolderSeminorm β S (fderiv ℝ w) ≤
      ENNReal.ofReal (Nr * (2 * m)) := by
    have hWS : HolderWith C β (fun x : S => fderiv ℝ w x) :=
      HolderWith.restrict_iff.mpr (hW.holderOnWith S)
    refine hWS.eHolderNorm_le.trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, hC]
  have hsum : PaperFormalization.Section2.section2C1BetaNorm β S ⟨w, hw⟩ ≤
      ENNReal.ofReal (r * Nr) + ENNReal.ofReal (Nr * m) + ENNReal.ofReal (Nr * (2 * m)) :=
    add_le_add (add_le_add h1 h2) h3
  refine hsum.trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hr.le hNr) (mul_nonneg hNr hm0),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hr.le hNr) (mul_nonneg hNr hm0))
      (mul_nonneg hNr (mul_nonneg zero_le_two hm0))]
  calc
    ENNReal.ofReal (r * Nr + Nr * m + Nr * (2 * m)) ≤
        ENNReal.ofReal ((r + 3 * m + 1) * Nr) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith
    _ = ENNReal.ofReal (r + 3 * m + 1) * N := by
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hN]

/-- The local normal lift. -/
theorem gt836_normal_lift :
    ∀ (n : ℕ) (j : Fin n) (β : ℝ≥0), 0 < β → β < 1 →
    ∀ r : ℝ, 0 < r →
    ∃ C : ℝ, 0 < C ∧
    let E := EuclideanSpace ℝ (Fin n)
    let T : Set E := {x ∈ Metric.ball (0 : E) (2 * r) | x j = 0}
    ∀ h : E → ℝ,
    ContinuousOn h T →
    let N := (⨆ x : T, ENNReal.ofReal |h x|) + eHolderNorm β (fun x : T => h x)
    N < ⊤ →
    ∃ (w : E → ℝ) (hw : ∀ x ∈ Metric.ball (0 : E) r, DifferentiableAt ℝ w x),
      ContDiffOn ℝ 1 w (Metric.ball (0 : E) r) ∧
      (∀ x ∈ Metric.ball (0 : E) r, x j = 0 →
        w x = 0 ∧ ∀ i : Fin n,
          (fderiv ℝ w x) (PiLp.single 2 i (1 : ℝ)) = if i = j then h x else 0) ∧
      PaperFormalization.Section2.section2C1BetaNorm β (Metric.ball (0 : E) r) ⟨w, hw⟩ ≤
        ENNReal.ofReal C * N := by
  intro n j β hβ hβ1 r hr
  rcases gt836_exists_kernel n with ⟨ρ, hρ, hc, hn, hs, hm⟩
  have hm0 := gt836_normalFieldMass_nonneg ρ
  refine ⟨r + 3 * gt836_normalFieldMass ρ + 1, by linarith, ?_⟩
  dsimp only
  intro h hcont hfinite
  obtain ⟨H, hH, hHB, -, hHeq⟩ :=
    gt836_local_datum_extension n j β r hβ hβ1 hr h hcont hfinite
  have hdiff := gt836_globalNormalLift_differentiable j hρ hc hn hs hm hβ hH
  have hcont1 := gt836_globalNormalLift_contDiff_one j hρ hc hn hs hm hβ hβ1.le hH
  refine ⟨gt836_globalNormalLift j ρ H, fun x _ => hdiff x, hcont1.contDiffOn, ?_, ?_⟩
  · intro x hx hxj
    have hj := gt836_globalNormalLift_exact_jet j hρ.continuous hc hn hs hm hβ hH x hxj
    rw [hHeq x hx hxj] at hj
    exact hj
  · exact gt836_globalNormalLift_c1beta_le j hρ hc hn hs hm hβ hβ1.le hr hfinite.ne hH hHB _

end PaperFormalization.Internal

end
