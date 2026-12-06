module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 7, Lemma 7.3: the energy inequalities

Abstract integral bookkeeping for the comparison argument. For the comparison function `v` (`∇v₊ = e_j`,
`∇v₋ = bᵢ e_j` on `Dᵢ`, traces `x_j` and `bᵢ x_j` on `∂Dᵢ`) and a test function `ψ` (outer trace zero,
`x_j Tr ψ₊ ≥ 0`), the Green identities give `E₂(v, ψ) ≤ 0` (using `γ⁻¹ (1 - bᵢ) ≤ 1`) and `E₃(v, ψ) = 0` (using
`kᵢ bᵢ = γ⁻¹ (1 - bᵢ)`). Subtracting the weak form of `u` gives the same inequalities for `w = v - u`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter

namespace PaperFormalization.Internal

/-- Exterior energy of a difference. -/
theorem section7_linear_energy_ext {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure α) (σ : Fin 2 → Measure α) (γ : ℝ)
    (Gu Gv Gw Gψ : α → E) (au bu av bv aw bw t : α → ℝ)
    (hGw : Gw =ᵐ[μ] fun x => Gv x - Gu x)
    (haw : ∀ i, aw =ᵐ[σ i] fun x => av x - au x) (hbw : ∀ i, bw =ᵐ[σ i] fun x => bv x - bu x)
    (hIu : Integrable (fun x => inner ℝ (Gu x) (Gψ x)) μ)
    (hIv : Integrable (fun x => inner ℝ (Gv x) (Gψ x)) μ)
    (hJu : ∀ i, Integrable (fun x => (au x - bu x) * t x) (σ i))
    (hJv : ∀ i, Integrable (fun x => (av x - bv x) * t x) (σ i))
    (hu : (∫ x, inner ℝ (Gu x) (Gψ x) ∂μ) + ∑ i : Fin 2, γ⁻¹ * ∫ x, (au x - bu x) * t x ∂σ i = 0)
    (hv : (∫ x, inner ℝ (Gv x) (Gψ x) ∂μ) + ∑ i : Fin 2, γ⁻¹ * ∫ x, (av x - bv x) * t x ∂σ i ≤ 0) :
    (∫ x, inner ℝ (Gw x) (Gψ x) ∂μ) + ∑ i : Fin 2, γ⁻¹ * ∫ x, (aw x - bw x) * t x ∂σ i ≤ 0 := by
  have e1 : ∫ x, inner ℝ (Gw x) (Gψ x) ∂μ =
      (∫ x, inner ℝ (Gv x) (Gψ x) ∂μ) - ∫ x, inner ℝ (Gu x) (Gψ x) ∂μ := by
    rw [← integral_sub hIv hIu]
    refine integral_congr_ae (hGw.mono fun x hx => ?_)
    simp only [hx, inner_sub_left]
  have e2 : ∀ i, ∫ x, (aw x - bw x) * t x ∂σ i =
      (∫ x, (av x - bv x) * t x ∂σ i) - ∫ x, (au x - bu x) * t x ∂σ i := by
    intro i
    rw [← integral_sub (hJv i) (hJu i)]
    refine integral_congr_ae ((haw i).mp ((hbw i).mono fun x h2 h1 => ?_))
    simp only [h1, h2]
    ring
  simp only [Fin.sum_univ_two] at hu hv ⊢
  rw [e1, e2 0, e2 1, mul_sub, mul_sub]
  linarith

/-- Interior energy of a difference. -/
theorem section7_linear_energy_int {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ σ : Fin 2 → Measure α) (γ : ℝ) (k : Fin 2 → ℝ)
    (Hu Hv Hw Hψ : α → E) (au bu av bv aw bw t : α → ℝ)
    (hHw : ∀ i, Hw =ᵐ[μ i] fun x => Hv x - Hu x)
    (haw : ∀ i, aw =ᵐ[σ i] fun x => av x - au x) (hbw : ∀ i, bw =ᵐ[σ i] fun x => bv x - bu x)
    (hIu : ∀ i, Integrable (fun x => k i * inner ℝ (Hu x) (Hψ x)) (μ i))
    (hIv : ∀ i, Integrable (fun x => k i * inner ℝ (Hv x) (Hψ x)) (μ i))
    (hJu : ∀ i, Integrable (fun x => (au x - bu x) * t x) (σ i))
    (hJv : ∀ i, Integrable (fun x => (av x - bv x) * t x) (σ i))
    (hu : (∑ i : Fin 2, ∫ x, k i * inner ℝ (Hu x) (Hψ x) ∂μ i) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (au x - bu x) * t x ∂σ i = 0)
    (hv : (∑ i : Fin 2, ∫ x, k i * inner ℝ (Hv x) (Hψ x) ∂μ i) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (av x - bv x) * t x ∂σ i ≤ 0) :
    (∑ i : Fin 2, ∫ x, k i * inner ℝ (Hw x) (Hψ x) ∂μ i) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (aw x - bw x) * t x ∂σ i ≤ 0 := by
  have e1 : ∀ i, ∫ x, k i * inner ℝ (Hw x) (Hψ x) ∂μ i =
      (∫ x, k i * inner ℝ (Hv x) (Hψ x) ∂μ i) - ∫ x, k i * inner ℝ (Hu x) (Hψ x) ∂μ i := by
    intro i
    rw [← integral_sub (hIv i) (hIu i)]
    refine integral_congr_ae ((hHw i).mono fun x hx => ?_)
    simp only [hx, inner_sub_left]
    ring
  have e2 : ∀ i, ∫ x, (aw x - bw x) * t x ∂σ i =
      (∫ x, (av x - bv x) * t x ∂σ i) - ∫ x, (au x - bu x) * t x ∂σ i := by
    intro i
    rw [← integral_sub (hJv i) (hJu i)]
    refine integral_congr_ae ((haw i).mp ((hbw i).mono fun x h2 h1 => ?_))
    simp only [h1, h2]
    ring
  simp only [Fin.sum_univ_two] at hu hv ⊢
  rw [e1 0, e1 1, e2 0, e2 1, mul_sub, mul_sub]
  linarith

/-- The boundary pairing of the comparison traces. -/
theorem section7_linear_v_jump {n : ℕ} (j : Fin n) (σ : Measure (EuclideanSpace ℝ (Fin n))) (b : ℝ)
    {av bv t : EuclideanSpace ℝ (Fin n) → ℝ} (hav : ∀ᵐ x ∂σ, av x = x j)
    (hbv : ∀ᵐ x ∂σ, bv x = b * x j) :
    ∫ x, (av x - bv x) * t x ∂σ = (1 - b) * ∫ x, t x * x j ∂σ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (hav.mp (hbv.mono fun x h2 h1 => ?_))
  dsimp only
  rw [h1, h2]
  ring

/-- `E₂(v, ψ) ≤ 0` from the exterior Green identity. -/
theorem section7_linear_v_ext {n : ℕ} (j : Fin n) (μ σΩ : Measure (EuclideanSpace ℝ (Fin n)))
    (σ : Fin 2 → Measure (EuclideanSpace ℝ (Fin n))) (γ : ℝ) (hγ : 0 < γ) (hγ1 : 1 ≤ γ)
    (b : Fin 2 → ℝ) (hb0 : ∀ i, 0 < b i) (hb1 : ∀ i, b i ≤ 1)
    (Gv Gψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (av bv t :
        EuclideanSpace ℝ (Fin n) → ℝ)
    (hGv : ∀ᵐ x ∂μ, Gv x = (1 : ℝ) • EuclideanSpace.single j (1 : ℝ))
    (hav : ∀ i, ∀ᵐ x ∂σ i, av x = x j) (hbv : ∀ i, ∀ᵐ x ∂σ i, bv x = b i * x j)
    (hgreen : ∫ x, (Gψ x) j ∂μ = (∫ x, t x * (x j / 5) ∂σΩ) - ∑ i : Fin 2, ∫ x, t x * x j ∂σ i)
    (hout : t =ᵐ[σΩ] 0) (hnn : ∀ i, ∀ᵐ x ∂σ i, 0 ≤ x j * t x) :
    (∫ x, inner ℝ (Gv x) (Gψ x) ∂μ) + ∑ i : Fin 2, γ⁻¹ * ∫ x, (av x - bv x) * t x ∂σ i ≤ 0 := by
  have e1 : ∫ x, inner ℝ (Gv x) (Gψ x) ∂μ = ∫ x, (Gψ x) j ∂μ := by
    refine integral_congr_ae (hGv.mono fun x hx => ?_)
    dsimp only
    rw [hx, one_smul, EuclideanSpace.inner_single_left, map_one, one_mul]
  have e0 : ∫ x, t x * (x j / 5) ∂σΩ = 0 :=
    integral_eq_zero_of_ae (hout.mono fun x hx => by simp only [hx, Pi.zero_apply, zero_mul])
  have hI : ∀ i, 0 ≤ ∫ x, t x * x j ∂σ i := fun i =>
    integral_nonneg_of_ae ((hnn i).mono fun x hx => by
      simp only [Pi.zero_apply]
      rw [mul_comm]
      exact hx)
  have hc : ∀ i, γ⁻¹ * (1 - b i) ≤ 1 := fun i => by
    have h1 : γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ1
    have h2 : 0 ≤ 1 - b i := by linarith [hb1 i]
    have h3 : 1 - b i ≤ 1 := by linarith [hb0 i]
    calc γ⁻¹ * (1 - b i) ≤ 1 * 1 := mul_le_mul h1 h3 h2 zero_le_one
      _ = 1 := one_mul 1
  have hm : ∀ i, γ⁻¹ * ((1 - b i) * ∫ x, t x * x j ∂σ i) ≤ ∫ x, t x * x j ∂σ i := fun i => by
    have := mul_le_mul_of_nonneg_right (hc i) (hI i)
    rw [← mul_assoc]
    linarith
  rw [e1, hgreen, e0]
  simp only [Fin.sum_univ_two]
  rw [section7_linear_v_jump j (σ 0) (b 0) (hav 0) (hbv 0),
    section7_linear_v_jump j (σ 1) (b 1) (hav 1) (hbv 1)]
  have m0 := hm 0
  have m1 := hm 1
  linarith

/-- `E₃(v, ψ) = 0` from the interior Green identities. -/
theorem section7_linear_v_int {n : ℕ} (j : Fin n) (μ σ : Fin 2 → Measure (EuclideanSpace ℝ (Fin n)))
    (γ : ℝ) (k b : Fin 2 → ℝ) (hkb : ∀ i, k i * b i = γ⁻¹ * (1 - b i))
    (Hv Hψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (av bv t :
        EuclideanSpace ℝ (Fin n) → ℝ)
    (hHv : ∀ i, ∀ᵐ x ∂μ i, Hv x = b i • EuclideanSpace.single j (1 : ℝ))
    (hav : ∀ i, ∀ᵐ x ∂σ i, av x = x j) (hbv : ∀ i, ∀ᵐ x ∂σ i, bv x = b i * x j)
    (hgreen : ∀ i, ∫ x, (Hψ x) j ∂μ i = ∫ x, t x * x j ∂σ i) :
    (∑ i : Fin 2, ∫ x, k i * inner ℝ (Hv x) (Hψ x) ∂μ i) -
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (av x - bv x) * t x ∂σ i ≤ 0 := by
  have e1 : ∀ i, ∫ x, k i * inner ℝ (Hv x) (Hψ x) ∂μ i = k i * b i * ∫ x, t x * x j ∂σ i := by
    intro i
    rw [← hgreen i, ← integral_const_mul]
    refine integral_congr_ae ((hHv i).mono fun x hx => ?_)
    dsimp only
    rw [hx, real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
    ring
  simp only [Fin.sum_univ_two]
  rw [e1 0, e1 1, section7_linear_v_jump j (σ 0) (b 0) (hav 0) (hbv 0),
    section7_linear_v_jump j (σ 1) (b 1) (hav 1) (hbv 1), hkb 0, hkb 1]
  apply le_of_eq
  ring

end PaperFormalization.Internal

end
