module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Theorem 1.2, supercritical radial ODE: integral bounds near the origin (Section7MainOdeBounds)

Step of the supercritical radial ODE: integrability of bounded functions on `(0,s]`, the power integral
`∫₀ˣ (a + b τ^{β−1}) = a x + (b/β) x^β`, and the two reduction-of-order bounds (`Y` and `h·w`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section7_ode_intervalIntegrable_of_bdd {f : ℝ → ℝ} {s M : ℝ} (hs : 0 < s)
    (hf : ∀ a ∈ Set.Ioo 0 s, IntervalIntegrable f volume a s)
    (hM : ∀ x ∈ Set.Ioc 0 s, |f x| ≤ M) :
    IntervalIntegrable f volume 0 s := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM s ⟨hs, le_rfl⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
  have hpos : ∀ i : ℕ, 0 < s / ((i : ℝ) + 2) := fun i => by positivity
  have hlt : ∀ i : ℕ, s / ((i : ℝ) + 2) < s := fun i => by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have ha : Tendsto (fun i : ℕ => s / ((i : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ => (i : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact h1.const_div_atTop s
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (l := atTop) (I := M * s)
    (a := fun i : ℕ => s / ((i : ℝ) + 2)) (b := fun _ => s)
    (fun i => (intervalIntegrable_iff_integrableOn_Ioc_of_le (hlt i).le).mp
      (hf _ ⟨hpos i, hlt i⟩)) ha tendsto_const_nhds (Eventually.of_forall fun i => ?_)
  have hsub : Set.Ioc (s / ((i : ℝ) + 2)) s ⊆ Set.Ioc 0 s := Set.Ioc_subset_Ioc_left (hpos i).le
  calc ∫ x in Set.Ioc (s / ((i : ℝ) + 2)) s, ‖f x‖
      ≤ ‖∫ x in Set.Ioc (s / ((i : ℝ) + 2)) s, ‖f x‖‖ := Real.le_norm_self _
    _ ≤ M * volume.real (Set.Ioc (s / ((i : ℝ) + 2)) s) :=
        norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
          (fun x hx => by rw [norm_norm, Real.norm_eq_abs]; exact hM x (hsub hx))
    _ ≤ M * s := by
        rw [Real.volume_real_Ioc_of_le (hlt i).le]
        exact mul_le_mul_of_nonneg_left (by linarith [hpos i]) hM0

theorem section7_ode_integral_affine_rpow {a b β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    ∫ τ in (0 : ℝ)..x, (a + b * τ ^ (β - 1)) = a * x + b / β * x ^ β := by
  have hβ1 : -1 < β - 1 := by linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegral.intervalIntegrable_rpow' hβ1).const_mul b),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hβ1), sub_add_cancel, Real.zero_rpow (ne_of_gt hβ)]
  simp only [sub_zero, smul_eq_mul]
  field_simp

/-- `|∫₀ˢ g f| ≤ g(s)(M₀ s + (C/β) s^β)` for `g ≥ 0` increasing and `|f(τ)| ≤ M₀ + C τ^{β−1}`. -/
theorem section7_ode_Y_bound {g f : ℝ → ℝ} {M₀ C β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (hg0 : ∀ τ ∈ Set.Ioo 0 s, 0 ≤ g τ) (hgm : ∀ τ ∈ Set.Ioo 0 s, g τ ≤ g s)
    (hf : ∀ τ ∈ Set.Ioo 0 s, |f τ| ≤ M₀ + C * τ ^ (β - 1))
    (hgf : IntervalIntegrable (fun τ => g τ * f τ) volume 0 s) :
    |∫ τ in (0 : ℝ)..s, g τ * f τ| ≤ g s * (M₀ * s + C / β * s ^ β) := by
  have hβ1 : -1 < β - 1 := by linarith
  have hI : IntervalIntegrable (fun τ : ℝ => g s * (M₀ + C * τ ^ (β - 1))) volume 0 s :=
    (intervalIntegrable_const.add
      ((intervalIntegral.intervalIntegrable_rpow' hβ1).const_mul C)).const_mul (g s)
  calc |∫ τ in (0 : ℝ)..s, g τ * f τ| ≤ ∫ τ in (0 : ℝ)..s, |g τ * f τ| :=
        intervalIntegral.abs_integral_le_integral_abs hs.le
    _ ≤ ∫ τ in (0 : ℝ)..s, g s * (M₀ + C * τ ^ (β - 1)) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hs.le hgf.abs hI ?_
        intro τ hτ
        rw [abs_mul, abs_of_nonneg (hg0 τ hτ)]
        exact mul_le_mul (hgm τ hτ) (hf τ hτ) (abs_nonneg _) ((hg0 τ hτ).trans (hgm τ hτ))
    _ = g s * (M₀ * s + C / β * s ^ β) := by
        rw [intervalIntegral.integral_const_mul, section7_ode_integral_affine_rpow hβ hs.le]

/-- `|h(r) ∫₀ʳ Y/(hg)| ≤ K(M₀ r² + (C/β²) r^{1+β})` from the quasi-monotonicity of `h(r)/r`. -/
theorem section7_ode_q_bound {h g Y : ℝ → ℝ} {K M₀ C β r : ℝ} (hβ : 0 < β) (hK : 0 ≤ K)
    (hr : 0 < r) (hM₀ : 0 ≤ M₀) (hC : 0 ≤ C)
    (hhpos : ∀ s ∈ Set.Ioo 0 r, 0 < h s) (hgpos : ∀ s ∈ Set.Ioo 0 r, 0 < g s)
    (hhr : 0 ≤ h r)
    (hquasi : ∀ s ∈ Set.Ioo 0 r, h r * s ≤ K * (h s * r))
    (hY : ∀ s ∈ Set.Ioo 0 r, |Y s| ≤ g s * (M₀ * s + C / β * s ^ β))
    (hint : IntervalIntegrable (fun s => Y s / (h s * g s)) volume 0 r) :
    |h r * ∫ s in (0 : ℝ)..r, Y s / (h s * g s)| ≤
      K * (M₀ * r ^ 2 + C / β ^ 2 * r ^ (1 + β)) := by
  have hβ1 : -1 < β - 1 := by linarith
  have hI : IntervalIntegrable (fun s : ℝ => K * r * (M₀ + C / β * s ^ (β - 1))) volume 0 r :=
    (intervalIntegrable_const.add
      ((intervalIntegral.intervalIntegrable_rpow' hβ1).const_mul (C / β))).const_mul (K * r)
  have hpt : ∀ s ∈ Set.Ioo 0 r,
      h r * |Y s / (h s * g s)| ≤ K * r * (M₀ + C / β * s ^ (β - 1)) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hhs := hhpos s hs
    have hgs := hgpos s hs
    set P : ℝ := M₀ * s + C / β * s ^ β with hP
    have hP0 : 0 ≤ P := by positivity
    have hYs := hY s hs
    have e1 : h r * |Y s / (h s * g s)| ≤ h r * P / h s := by
      rw [abs_div, abs_of_pos (mul_pos hhs hgs)]
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hhs hgs) hhs]
      have : h r * |Y s| * h s ≤ h r * (g s * P) * h s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYs hhr) hhs.le
      nlinarith
    have e2 : h r * P / h s ≤ K * r * P / s := by
      rw [div_le_div_iff₀ hhs hs0]
      have hq := hquasi s hs
      nlinarith [mul_le_mul_of_nonneg_right hq hP0]
    have e3 : K * r * P / s = K * r * (M₀ + C / β * s ^ (β - 1)) := by
      rw [Real.rpow_sub_one (ne_of_gt hs0), hP]
      field_simp
    linarith
  calc |h r * ∫ s in (0 : ℝ)..r, Y s / (h s * g s)|
      = h r * |∫ s in (0 : ℝ)..r, Y s / (h s * g s)| := by rw [abs_mul, abs_of_nonneg hhr]
    _ ≤ h r * ∫ s in (0 : ℝ)..r, |Y s / (h s * g s)| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hr.le) hhr
    _ = ∫ s in (0 : ℝ)..r, h r * |Y s / (h s * g s)| :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ s in (0 : ℝ)..r, K * r * (M₀ + C / β * s ^ (β - 1)) :=
        intervalIntegral.integral_mono_on_of_le_Ioo hr.le (hint.abs.const_mul _) hI hpt
    _ = K * (M₀ * r ^ 2 + C / β ^ 2 * r ^ (1 + β)) := by
        rw [intervalIntegral.integral_const_mul, section7_ode_integral_affine_rpow hβ hr.le,
          Real.rpow_add hr, Real.rpow_one]
        field_simp

end PaperFormalization.Internal

end
