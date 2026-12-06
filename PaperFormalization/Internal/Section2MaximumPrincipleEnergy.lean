module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Vanishing of the maximum-principle test energy -/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

theorem section2_energy_vanishing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Type*} [MeasurableSpace X]
    (μU : Measure X) (μ σ : Fin 2 → Measure X) (γ : ℝ) (hγ : 0 < γ)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (gu gw hu hw : X → E) (a b a' b' : X → ℝ)
    (hpair : ∀ᵐ x ∂μU, inner ℝ (gu x) (gw x) = ‖gw x‖ ^ 2)
    (hpair' : ∀ i, ∀ᵐ x ∂μ i, inner ℝ (hu x) (hw x) = ‖hw x‖ ^ 2)
    (hjump : ∀ i, ∀ᵐ x ∂σ i, (a' x - b' x) ^ 2 ≤ (a x - b x) * (a' x - b' x))
    (hI1 : Integrable (fun x => inner ℝ (gu x) (gw x)) μU)
    (hI2 : ∀ i, Integrable (fun x => k i * inner ℝ (hu x) (hw x)) (μ i))
    (hI3 : ∀ i, Integrable (fun x => (a x - b x) * a' x) (σ i))
    (hI4 : ∀ i, Integrable (fun x => (a x - b x) * b' x) (σ i))
    (h2 : (∫ x, inner ℝ (gu x) (gw x) ∂μU) +
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (a x - b x) * a' x ∂σ i ≤ 0)
    (h3 : (∑ i : Fin 2, ∫ x, k i * inner ℝ (hu x) (hw x) ∂μ i) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (a x - b x) * b' x ∂σ i ≤ 0) :
    gw =ᵐ[μU] 0 ∧ (∀ i, hw =ᵐ[μ i] 0) ∧ ∀ i, a' =ᵐ[σ i] b' := by
  have hI1' : Integrable (fun x => ‖gw x‖ ^ 2) μU := hI1.congr hpair
  have hT1 : (∫ x, inner ℝ (gu x) (gw x) ∂μU) = ∫ x, ‖gw x‖ ^ 2 ∂μU :=
    integral_congr_ae hpair
  have hIB : ∀ i, Integrable (fun x => k i * ‖hw x‖ ^ 2) (μ i) := fun i =>
    (hI2 i).congr ((hpair' i).mono fun x hx => congrArg (fun t : ℝ => k i * t) hx)
  have hB : ∀ i, (∫ x, k i * inner ℝ (hu x) (hw x) ∂μ i) = ∫ x, k i * ‖hw x‖ ^ 2 ∂μ i :=
    fun i => integral_congr_ae ((hpair' i).mono fun x hx => congrArg (fun t : ℝ => k i * t) hx)
  have hIF : ∀ i, Integrable (fun x => (a x - b x) * (a' x - b' x)) (σ i) := fun i =>
    ((hI3 i).sub (hI4 i)).congr (Filter.Eventually.of_forall fun x => by simp [mul_sub])
  have hF : ∀ i, (∫ x, (a x - b x) * a' x ∂σ i) - (∫ x, (a x - b x) * b' x ∂σ i) =
      ∫ x, (a x - b x) * (a' x - b' x) ∂σ i := fun i => by
    rw [← integral_sub (hI3 i) (hI4 i)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_sub])
  have hT1nn : 0 ≤ ∫ x, ‖gw x‖ ^ 2 ∂μU := integral_nonneg fun x => sq_nonneg _
  have hBnn : ∀ i, 0 ≤ ∫ x, k i * ‖hw x‖ ^ 2 ∂μ i := fun i =>
    integral_nonneg fun x => mul_nonneg (hk i).le (sq_nonneg _)
  have hFnn : ∀ i, 0 ≤ ∫ x, (a x - b x) * (a' x - b' x) ∂σ i := fun i =>
    integral_nonneg_of_ae ((hjump i).mono fun x hx => (sq_nonneg _).trans hx)
  have hγi : 0 < γ⁻¹ := inv_pos.mpr hγ
  simp only [Fin.sum_univ_two] at h2 h3
  rw [hB 0, hB 1] at h3
  rw [hT1] at h2
  have e0 := hF 0
  have e1 := hF 1
  have g0 := mul_nonneg hγi.le (hFnn 0)
  have g1 := mul_nonneg hγi.le (hFnn 1)
  have hsum : γ⁻¹ * (∫ x, (a x - b x) * a' x ∂σ 0) - γ⁻¹ * (∫ x, (a x - b x) * b' x ∂σ 0) =
      γ⁻¹ * ∫ x, (a x - b x) * (a' x - b' x) ∂σ 0 := by rw [← e0]; ring
  have hsum1 : γ⁻¹ * (∫ x, (a x - b x) * a' x ∂σ 1) - γ⁻¹ * (∫ x, (a x - b x) * b' x ∂σ 1) =
      γ⁻¹ * ∫ x, (a x - b x) * (a' x - b' x) ∂σ 1 := by rw [← e1]; ring
  have hB0 := hBnn 0
  have hB1 := hBnn 1
  have z1 : ∫ x, ‖gw x‖ ^ 2 ∂μU = 0 := by linarith only [h2, h3, hT1nn, hB0, hB1, g0, g1, hsum, hsum1]
  have zB0 : ∫ x, k 0 * ‖hw x‖ ^ 2 ∂μ 0 = 0 := by linarith only [h2, h3, hT1nn, hB0, hB1, g0, g1, hsum, hsum1]
  have zB1 : ∫ x, k 1 * ‖hw x‖ ^ 2 ∂μ 1 = 0 := by linarith only [h2, h3, hT1nn, hB0, hB1, g0, g1, hsum, hsum1]
  have zF0 : γ⁻¹ * ∫ x, (a x - b x) * (a' x - b' x) ∂σ 0 = 0 := by linarith only [h2, h3, hT1nn, hB0, hB1, g0, g1, hsum, hsum1]
  have zF1 : γ⁻¹ * ∫ x, (a x - b x) * (a' x - b' x) ∂σ 1 = 0 := by linarith only [h2, h3, hT1nn, hB0, hB1, g0, g1, hsum, hsum1]
  have zB : ∀ i, ∫ x, k i * ‖hw x‖ ^ 2 ∂μ i = 0 := Fin.forall_fin_two.mpr ⟨zB0, zB1⟩
  have zF : ∀ i, ∫ x, (a x - b x) * (a' x - b' x) ∂σ i = 0 := fun i => by
    have : γ⁻¹ * ∫ x, (a x - b x) * (a' x - b' x) ∂σ i = 0 :=
      (Fin.forall_fin_two (p := fun i => γ⁻¹ * ∫ x, (a x - b x) * (a' x - b' x) ∂σ i = 0)).mpr
        ⟨zF0, zF1⟩ i
    exact (mul_eq_zero.mp this).resolve_left hγi.ne'
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hI1').mp z1
    exact this.mono fun x hx => by simpa using hx
  · have := (integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (hk i).le (sq_nonneg _)) (hIB i)).mp (zB i)
    refine this.mono fun x hx => ?_
    have hx' : k i * ‖hw x‖ ^ 2 = 0 := hx
    have := (mul_eq_zero.mp hx').resolve_left (hk i).ne'
    simpa using this
  · have h0 := (integral_eq_zero_iff_of_nonneg_ae
      ((hjump i).mono fun x hx => (sq_nonneg _).trans hx) (hIF i)).mp (zF i)
    filter_upwards [hjump i, h0] with x hx hx0
    have hx0' : (a x - b x) * (a' x - b' x) = 0 := hx0
    have : (a' x - b' x) ^ 2 ≤ 0 := hx0' ▸ hx
    have := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
    linarith

end PaperFormalization.Internal

end
