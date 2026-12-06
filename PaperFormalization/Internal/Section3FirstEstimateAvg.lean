module

public import PaperFormalization.Frozen.Section3AverageL2
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Set

/-! # Section 3 first estimate: averaged L² norms under the chart, and constant bookkeeping

Change of variables with two-sided Jacobian bounds, comparison and shift of the frozen averaged L²
norm, and the final `ℝ≥0∞` constant bookkeeping of the first estimate. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- Change of variables with two-sided Jacobian bounds (lower integrals). -/
theorem section3_first_estimate_cov {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : MeasurableSet P) {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ∀ z ∈ P, HasFDerivWithinAt Ψ (fderiv ℝ Ψ z) P z) (hinj : Set.InjOn Ψ P)
    {κ' K' : ℝ}
    (hdet : ∀ z ∈ P, κ' ≤ |(fderiv ℝ Ψ z).det| ∧ |(fderiv ℝ Ψ z).det| ≤ K')
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ENNReal.ofReal κ' * ∫⁻ z in P, g (Ψ z) ≤ ∫⁻ x in Ψ '' P, g x ∧
      ∫⁻ x in Ψ '' P, g x ≤ ENNReal.ofReal K' * ∫⁻ z in P, g (Ψ z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hP hΨ hinj g]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_iff' hP).2 (Filter.Eventually.of_forall ?_))
    intro z hz
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hdet z hz).1) zero_le
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_iff' hP).2 (Filter.Eventually.of_forall ?_))
    intro z hz
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hdet z hz).2) zero_le

/-- The frozen averaged L² norm as a normalized lower integral. -/
theorem section3_first_estimate_averageL2_eq {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : AEStronglyMeasurable f (volume.restrict S)) :
    section3AverageL2 S f =
      ((volume S)⁻¹ * ∫⁻ x in S, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  unfold section3AverageL2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (hf.smul_measure _), lintegral_smul_measure]
  simp only [ENNReal.toReal_ofNat, smul_eq_mul]

/-- Comparison of averaged L² norms from a comparison of normalized integrals. -/
theorem section3_first_estimate_averageL2_le {n : ℕ} (P N : Set (EuclideanSpace ℝ (Fin n)))
    (w f : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℝ≥0∞)
    (hw : AEStronglyMeasurable w (volume.restrict P))
    (hf : AEStronglyMeasurable f (volume.restrict N))
    (h : (volume P)⁻¹ * ∫⁻ z in P, ‖w z‖ₑ ^ (2 : ℝ) ≤
      k * ((volume N)⁻¹ * ∫⁻ x in N, ‖f x‖ₑ ^ (2 : ℝ))) :
    section3AverageL2 P w ≤ k ^ (1 / 2 : ℝ) * section3AverageL2 N f := by
  rw [section3_first_estimate_averageL2_eq P w hw, section3_first_estimate_averageL2_eq N f hf,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow h (by norm_num)

/-- Subtracting a function bounded by `b` on `N` changes the averaged L² norm by at most `b`. -/
theorem section3_first_estimate_averageL2_sub_le {n : ℕ} (N : Set (EuclideanSpace ℝ (Fin n)))
    (hpos : volume N ≠ 0) (hfin : volume N ≠ ⊤)
    (f g φ : EuclideanSpace ℝ (Fin n) → ℝ) (b : ℝ)
    (hφ : AEStronglyMeasurable φ (volume.restrict N))
    (hfg : ∀ᵐ x ∂volume.restrict N, f x = g x - φ x)
    (hb : ∀ᵐ x ∂volume.restrict N, |φ x| ≤ b) :
    section3AverageL2 N f ≤ section3AverageL2 N g + ENNReal.ofReal b := by
  unfold section3AverageL2
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := (volume N)⁻¹ • volume.restrict N with hμ
  have huniv : μ Set.univ = 1 := by
    rw [hμ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos hfin
  have hfg' : f =ᵐ[μ] g - φ := Measure.ae_smul_measure hfg _
  rw [eLpNorm_congr_ae hfg']
  refine (eLpNorm_sub_le (by norm_num)).trans ?_
  gcongr
  have hb' : ∀ᵐ x ∂μ, ‖φ x‖ ≤ b := Measure.ae_smul_measure (hb.mono fun x hx => by
    rwa [Real.norm_eq_abs]) _
  refine (eLpNorm_le_of_ae_bound (hφ.smul_measure _) hb').trans ?_
  rw [huniv, ENNReal.one_rpow, one_mul]

/-- First-estimate constant bookkeeping in `ℝ≥0∞`. -/
theorem section3_first_estimate_combine {LHS X D aP aN a0 Jt Gt rD mm b : ℝ≥0∞}
    {CK Nn CA k c₄ c₃ rA : ℝ} (hCK : 0 ≤ CK) (hNn : 0 ≤ Nn) (hCA : 0 ≤ CA) (hk : 0 ≤ k)
    (hc₄ : 0 ≤ c₄) (hc₃ : 0 ≤ c₃) (hrA0 : 0 ≤ rA) (hXtop : X ≠ ⊤)
    (hL : LHS ≤ ENNReal.ofReal (X.toReal * CK + 3 * rA))
    (hX : X = ENNReal.ofReal Nn * (D + aP))
    (hD : D ≤ ENNReal.ofReal CA * (Gt + Jt) + ENNReal.ofReal CA * (Gt + Jt))
    (hP : aP ≤ ENNReal.ofReal k * aN)
    (hN : aN ≤ a0 + b)
    (hb : b ≤ ENNReal.ofReal c₄ * rD + mm)
    (hrD : rD ≤ ENNReal.ofReal CA * (Jt + Gt))
    (hmm : mm ≤ ENNReal.ofReal CA * Gt)
    (hrA : ENNReal.ofReal rA ≤ ENNReal.ofReal c₃ * rD) :
    LHS ≤ ENNReal.ofReal (CK * (Nn * (2 * CA + k * (1 + c₄ * CA + CA))) + 3 * (c₃ * CA)) *
      (a0 + Jt + Gt) := by
  set Y := a0 + Jt + Gt with hY
  have hY1 : Gt + Jt ≤ Y := by rw [hY, add_comm Gt Jt, add_assoc]; exact le_add_self
  have hY2 : Jt + Gt ≤ Y := by rw [hY, add_assoc]; exact le_add_self
  have hY3 : Gt ≤ Y := le_add_self
  have hY4 : a0 ≤ Y := by rw [hY, add_assoc]; exact le_self_add
  have h1 : rD ≤ ENNReal.ofReal CA * Y := hrD.trans (by gcongr)
  have h2 : mm ≤ ENNReal.ofReal CA * Y := hmm.trans (by gcongr)
  have h3 : aN ≤ Y + (ENNReal.ofReal c₄ * (ENNReal.ofReal CA * Y) + ENNReal.ofReal CA * Y) :=
    hN.trans (add_le_add hY4 (hb.trans (add_le_add (by gcongr) h2)))
  have h4 : D ≤ ENNReal.ofReal CA * Y + ENNReal.ofReal CA * Y :=
    hD.trans (add_le_add (by gcongr) (by gcongr))
  have h5 : X ≤ ENNReal.ofReal Nn * ((ENNReal.ofReal CA * Y + ENNReal.ofReal CA * Y) +
      ENNReal.ofReal k *
        (Y + (ENNReal.ofReal c₄ * (ENNReal.ofReal CA * Y) + ENNReal.ofReal CA * Y))) := by
    rw [hX]
    gcongr
    exact hP.trans (by gcongr)
  have h6 : ENNReal.ofReal rA ≤ ENNReal.ofReal c₃ * (ENNReal.ofReal CA * Y) :=
    hrA.trans (by gcongr)
  have hL' : LHS ≤ ENNReal.ofReal CK * X + 3 * ENNReal.ofReal rA := by
    refine hL.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hXtop, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm X]
  have e7 : 0 ≤ c₄ * CA := by positivity
  have q2 : ENNReal.ofReal (1 + c₄ * CA + CA) =
      1 + ENNReal.ofReal c₄ * ENNReal.ofReal CA + ENNReal.ofReal CA := by
    rw [ENNReal.ofReal_add (by positivity) hCA, ENNReal.ofReal_add zero_le_one e7,
      ENNReal.ofReal_one, ENNReal.ofReal_mul hc₄]
  have q4 : ENNReal.ofReal (2 * CA) = 2 * ENNReal.ofReal CA := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have q5 : ENNReal.ofReal (2 * CA + k * (1 + c₄ * CA + CA)) =
      2 * ENNReal.ofReal CA + ENNReal.ofReal k *
        (1 + ENNReal.ofReal c₄ * ENNReal.ofReal CA + ENNReal.ofReal CA) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), q4, ENNReal.ofReal_mul hk, q2]
  have q8 : ENNReal.ofReal (3 * (c₃ * CA)) = 3 * (ENNReal.ofReal c₃ * ENNReal.ofReal CA) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hc₃, ENNReal.ofReal_ofNat]
  have q9 : ENNReal.ofReal (CK * (Nn * (2 * CA + k * (1 + c₄ * CA + CA))) + 3 * (c₃ * CA)) =
      ENNReal.ofReal CK * (ENNReal.ofReal Nn * (2 * ENNReal.ofReal CA + ENNReal.ofReal k *
        (1 + ENNReal.ofReal c₄ * ENNReal.ofReal CA + ENNReal.ofReal CA))) +
      3 * (ENNReal.ofReal c₃ * ENNReal.ofReal CA) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hCK,
      ENNReal.ofReal_mul hNn, q5, q8]
  calc LHS ≤ ENNReal.ofReal CK * X + 3 * ENNReal.ofReal rA := hL'
    _ ≤ ENNReal.ofReal CK * (ENNReal.ofReal Nn * ((ENNReal.ofReal CA * Y + ENNReal.ofReal CA * Y) +
        ENNReal.ofReal k *
          (Y + (ENNReal.ofReal c₄ * (ENNReal.ofReal CA * Y) + ENNReal.ofReal CA * Y)))) +
        3 * (ENNReal.ofReal c₃ * (ENNReal.ofReal CA * Y)) := by
      gcongr
    _ = ENNReal.ofReal (CK * (Nn * (2 * CA + k * (1 + c₄ * CA + CA))) + 3 * (c₃ * CA)) * Y := by
      rw [q9]
      ring

/-- Averaged L² norms under the chart: the pull-back to the slab costs at most `K/κ`. -/
theorem section3_first_estimate_avg_chart {n : ℕ} {κ KL r : ℝ} (hκ : 0 < κ) (hκKL : κ ≤ KL)
    (hr : 0 < r) {P N₂ : Set (EuclideanSpace ℝ (Fin n))} (hPo : IsOpen P)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbij : Set.BijOn Ψ P N₂) (hΨc : ContDiffOn ℝ 1 Ψ P)
    (hdet : ∀ z ∈ P, κ * r ^ n ≤ |LinearMap.det (fderiv ℝ Ψ z).toLinearMap| ∧
      |LinearMap.det (fderiv ℝ Ψ z).toLinearMap| ≤ KL * r ^ n)
    (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : AEStronglyMeasurable (fun z => F (Ψ z)) (volume.restrict P))
    (hF : AEStronglyMeasurable F (volume.restrict N₂)) :
    section3AverageL2 P (fun z => F (Ψ z)) ≤
      ENNReal.ofReal (KL / κ) * section3AverageL2 N₂ F := by
  have hKL : 0 < KL := hκ.trans_le hκKL
  have hPm : MeasurableSet P := hPo.measurableSet
  have hΨfd : ∀ z ∈ P, HasFDerivWithinAt Ψ (fderiv ℝ Ψ z) P z := fun z hz =>
    ((hΨc.differentiableOn (by norm_num) z hz).differentiableAt
      (hPo.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt
  have hdet' : ∀ z ∈ P, κ * r ^ n ≤ |(fderiv ℝ Ψ z).det| ∧ |(fderiv ℝ Ψ z).det| ≤ KL * r ^ n :=
    hdet
  have himage : Ψ '' P = N₂ := hbij.image_eq
  have hcov := (section3_first_estimate_cov hPm hΨfd hbij.injOn hdet'
    (fun x => ‖F x‖ₑ ^ (2 : ℝ))).1
  have hcov1 := (section3_first_estimate_cov hPm hΨfd hbij.injOn hdet' (fun _ => 1)).2
  rw [himage] at hcov hcov1
  simp only [setLIntegral_const, one_mul] at hcov1
  have ha₁0 : ENNReal.ofReal (κ * r ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hb₁0 : ENNReal.ofReal (KL * r ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hIP : ∫⁻ z in P, ‖F (Ψ z)‖ₑ ^ (2 : ℝ) ≤
      (ENNReal.ofReal (κ * r ^ n))⁻¹ * ∫⁻ x in N₂, ‖F x‖ₑ ^ (2 : ℝ) := by
    calc ∫⁻ z in P, ‖F (Ψ z)‖ₑ ^ (2 : ℝ) =
        (ENNReal.ofReal (κ * r ^ n))⁻¹ *
          (ENNReal.ofReal (κ * r ^ n) * ∫⁻ z in P, ‖F (Ψ z)‖ₑ ^ (2 : ℝ)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ha₁0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (κ * r ^ n))⁻¹ * ∫⁻ x in N₂, ‖F x‖ₑ ^ (2 : ℝ) := by
          gcongr
  have hkab : ENNReal.ofReal (KL / κ) * (ENNReal.ofReal (KL * r ^ n))⁻¹ =
      (ENNReal.ofReal (κ * r ^ n))⁻¹ := by
    have h1 : 0 < KL * r ^ n := by positivity
    have h2 : 0 < κ * r ^ n := by positivity
    rw [← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_inv_of_pos h2,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    first | (field_simp; ring) | field_simp
  have hcomp : (volume P)⁻¹ * ∫⁻ z in P, ‖F (Ψ z)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (KL / κ) * ((volume N₂)⁻¹ * ∫⁻ x in N₂, ‖F x‖ₑ ^ (2 : ℝ)) := by
    have hinv : (ENNReal.ofReal (KL * r ^ n))⁻¹ * (volume P)⁻¹ ≤ (volume N₂)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl hb₁0) (Or.inl ENNReal.ofReal_ne_top)]
      exact ENNReal.inv_le_inv.2 hcov1
    calc (volume P)⁻¹ * ∫⁻ z in P, ‖F (Ψ z)‖ₑ ^ (2 : ℝ)
        ≤ (volume P)⁻¹ * ((ENNReal.ofReal (κ * r ^ n))⁻¹ * ∫⁻ x in N₂, ‖F x‖ₑ ^ (2 : ℝ)) := by
          gcongr
      _ = ENNReal.ofReal (KL / κ) * (((ENNReal.ofReal (KL * r ^ n))⁻¹ * (volume P)⁻¹) *
            ∫⁻ x in N₂, ‖F x‖ₑ ^ (2 : ℝ)) := by
          rw [← hkab]
          ring
      _ ≤ ENNReal.ofReal (KL / κ) * ((volume N₂)⁻¹ * ∫⁻ x in N₂, ‖F x‖ₑ ^ (2 : ℝ)) := by
          gcongr
  have havg1 := section3_first_estimate_averageL2_le P N₂ (fun z => F (Ψ z)) F _ hw hF hcomp
  have hk1 : 1 ≤ ENNReal.ofReal (KL / κ) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hκ).2 hκKL)
  refine havg1.trans ?_
  gcongr
  exact (ENNReal.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
    (ENNReal.rpow_one _)

end PaperFormalization.Internal

end
