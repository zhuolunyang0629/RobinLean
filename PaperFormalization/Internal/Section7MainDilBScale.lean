module

public import PaperFormalization.Internal.Section7MainDilBDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Section7MainDilBScale

The dilation constants of Theorem 1.2: the dilation `x ↦ μx` on the narrow region
(`narrow_μ(ε, r) ⊇ μ⁻¹ · narrow₁(με, μr)`, via `|(μx)′| = μ|x′|` and `h₁(μs) = μ h_μ(s)`), null sets,
and the C¹ representative `v = μ⁻¹ v′(μ ·)` (regularity, a.e. identification, `Dv(x) = Dv′(μx)`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter

namespace PaperFormalization.Internal

theorem section7_dilB_xp (n : ℕ) (hn : 2 ≤ n) (μ : ℝ) (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) : t7xp n hn (μ • x) = μ * t7xp n hn x := by
  show Real.sqrt (‖μ • x‖ ^ 2 - (μ • x) (t7iN n hn) ^ 2) =
    μ * Real.sqrt (‖x‖ ^ 2 - x (t7iN n hn) ^ 2)
  rw [norm_smul, Real.norm_of_nonneg hμ.le, PiLp.smul_apply, smul_eq_mul,
    show (μ * ‖x‖) ^ 2 - (μ * x (t7iN n hn)) ^ 2 = μ ^ 2 * (‖x‖ ^ 2 - x (t7iN n hn) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]

theorem section7_dilB_hgr (μ : ℝ) (hμ : 0 < μ) (s : ℝ) : t7hgr (μ * s) = μ * t7DilHgr μ s := by
  show 1 - Real.sqrt (1 - (μ * s) ^ 2) = μ * (1 / μ - Real.sqrt ((1 / μ) ^ 2 - s ^ 2))
  rw [show 1 - (μ * s) ^ 2 = μ ^ 2 * ((1 / μ) ^ 2 - s ^ 2) by field_simp,
    Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le, mul_sub, mul_one_div_cancel hμ.ne']

/-- `μx ∈ narrow₁(με, μr) → x ∈ narrow_μ(ε, r)`. -/
theorem section7_dilB_mem_narrow (n : ℕ) (hn : 2 ≤ n) (μ ε r : ℝ) (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : μ • x ∈ t7narrow n hn (μ * ε) (μ * r)) :
    x ∈ t7DilNarrow n hn μ ε r := by
  obtain ⟨hU, h1, h2, h3, h4⟩ := hx
  rw [section7_dilB_xp n hn μ hμ x, section7_dilB_hgr μ hμ, PiLp.smul_apply, smul_eq_mul] at h2 h3
  rw [section7_dilB_xp n hn μ hμ x] at h1 h4
  refine ⟨(section7_dilB_mem_U_iff n hn μ ε hμ x).2 hU, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hμ]; linarith
  · nlinarith
  · nlinarith
  · nlinarith

theorem section7_dilB_ae_comp_smul {n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {P : EuclideanSpace ℝ (Fin n) → Prop}
    (h : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P y) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P (μ • x) := by
  rw [ae_iff] at h ⊢
  have : {x : EuclideanSpace ℝ (Fin n) | ¬P (μ • x)} = (fun x => μ • x) ⁻¹' {y | ¬P y} := rfl
  rw [this, Measure.addHaar_preimage_smul volume hμ.ne', h, mul_zero]

/-- `D(μ⁻¹ v′(μ ·))(x) = Dv′(μx)`. -/
theorem section7_dilB_fderiv {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (v' : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hd : DifferentiableAt ℝ v' (μ • x)) :
    fderiv ℝ (fun x => μ⁻¹ * v' (μ • x)) x = fderiv ℝ v' (μ • x) := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => μ • x)
      (μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).const_smul μ
  have h2 := (hd.hasFDerivAt.comp x h1).const_mul μ⁻¹
  refine h2.fderiv.trans (ContinuousLinearMap.ext fun h => ?_)
  simp [smul_smul, inv_mul_cancel₀ hμ.ne']

theorem section7_dilB_contDiffOn (n : ℕ) (hn : 2 ≤ n) (μ ε : ℝ) (hμ : 0 < μ)
    (v' : EuclideanSpace ℝ (Fin n) → ℝ) (hv' : ContDiffOn ℝ 1 v' (t7U n hn (μ * ε))) :
    ContDiffOn ℝ 1 (fun x => μ⁻¹ * v' (μ • x)) (t7DilU n hn μ ε) := by
  have hg : ContDiffOn ℝ 1 (fun y => μ⁻¹ * v' y) (t7U n hn (μ * ε)) := contDiffOn_const.mul hv'
  have hf : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => μ • x) (t7DilU n hn μ ε) :=
    (contDiff_id.const_smul μ).contDiffOn
  exact hg.comp hf (fun x hx => (section7_dilB_mem_U_iff n hn μ ε hμ x).1 hx)

theorem section7_dilB_ae (n : ℕ) (hn : 2 ≤ n) (μ ε : ℝ) (hμ : 0 < μ)
    (w w' v' : EuclideanSpace ℝ (Fin n) → ℝ)
    (hscale : ∀ᵐ x ∂volume.restrict (t7DilU n hn μ ε), w' (μ • x) = μ * w x)
    (hv'ae : v' =ᵐ[volume.restrict (t7U n hn (μ * ε))] w') :
    (fun x => μ⁻¹ * v' (μ • x)) =ᵐ[volume.restrict (t7DilU n hn μ ε)] w := by
  have hU' : MeasurableSet (t7U n hn (μ * ε)) := (section7_dilB_isOpen_U1 n hn _).measurableSet
  have hU : MeasurableSet (t7DilU n hn μ ε) := (section7_dilB_isOpen_U n hn μ ε).measurableSet
  have h1 : ∀ᵐ y ∂volume, y ∈ t7U n hn (μ * ε) → v' y = w' y := (ae_restrict_iff' hU').1 hv'ae
  have h2 := section7_dilB_ae_comp_smul hμ h1
  filter_upwards [hscale, ae_restrict_of_ae h2, ae_restrict_mem hU] with x hx1 hx2 hx3
  rw [hx2 ((section7_dilB_mem_U_iff n hn μ ε hμ x).1 hx3), hx1, ← mul_assoc,
    inv_mul_cancel₀ hμ.ne', one_mul]

end PaperFormalization.Internal

end
