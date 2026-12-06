module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Theorem 1.2, supercritical radial ODE: the particular solution by reduction of order (Section7MainOdePart)

For a positive solution `e` of `(ρ e′)′ = ρ c e` on `(0,1)` and a forcing `f`, the
function `q = e w`, `w = ∫₀ Y/(e·eρ)`, `Y = ∫₀ e ρ f`, satisfies the integrated equation
`q b − q a = ∫ₐᵇ Ψ/ρ`, `Ψ τ − Ψ(1/2) = ∫_{1/2}^τ (ρ c q + ρ f)` with `Ψ = ρ e′ w + Y/e`. The second identity
uses the fundamental theorem of calculus for absolutely continuous functions (`Y` is only a primitive of an
integrable function). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- A primitive based at an interior point is continuous on `(0,1)`. -/
theorem section7_ode_primitive_continuousOn {f : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hf : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable f volume a b) :
    ContinuousOn (fun x => ∫ t in x₀..x, f t) (Set.Ioo 0 1) := by
  intro x hx
  have hm : 0 < min x x₀ := lt_min hx.1 hx₀.1
  have hM : max x x₀ < 1 := max_lt hx.2 hx₀.2
  have ha : min x x₀ / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by linarith [min_le_left x x₀, hx.2]⟩
  have hb : (1 + max x x₀) / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [le_max_left x x₀, hx.1], by linarith⟩
  have hab : min x x₀ / 2 ≤ (1 + max x x₀) / 2 := by linarith [min_le_left x x₀, le_max_left x x₀]
  have hx₀m : x₀ ∈ Set.uIcc (min x x₀ / 2) ((1 + max x x₀) / 2) := by
    rw [Set.uIcc_of_le hab]
    exact ⟨by linarith [min_le_right x x₀], by linarith [le_max_right x x₀]⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' (hf _ ha _ hb) hx₀m
  rw [Set.uIcc_of_le hab] at hc
  refine (hc.continuousAt (Icc_mem_nhds ?_ ?_)).continuousWithinAt
  · linarith [min_le_left x x₀]
  · linarith [le_max_left x x₀]

/-- A primitive based at `0` of a function integrable on every `[0,s]`, `s < 1`, is continuous on `[0,1)`. -/
theorem section7_ode_primitive0_continuousOn {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable f volume 0 s) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, f t) (Set.Ico 0 1) := by
  intro x hx
  have hs : (x + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxs : x < (x + 1) / 2 := by linarith [hx.2]
  have hc := intervalIntegral.continuousOn_primitive_interval' (hf _ hs) Set.left_mem_uIcc
  rw [Set.uIcc_of_le hs.1.le] at hc
  refine (hc x ⟨hx.1, hxs.le⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Set.Iio ((x + 1) / 2), isOpen_Iio, hxs, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩

/-- Reduction of order for `(ρ q′)′ = ρ c q + ρ f` on `(0,1)`. -/
theorem section7_ode_part_q {ρ c e f Y w Ψ : ℝ → ℝ}
    (hρs : ContDiffOn ℝ ∞ ρ (Set.Ioo 0 1)) (hρpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ρ x)
    (hes : ContDiffOn ℝ ∞ e (Set.Ioo 0 1)) (hepos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < e x)
    (heL : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ρ x * deriv (deriv e) x + deriv ρ x * deriv e x = ρ x * c x * e x)
    (hgf : ∀ s ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable (fun τ => e τ * ρ τ * f τ) volume 0 s)
    (hY : ∀ s, Y s = ∫ τ in (0 : ℝ)..s, e τ * ρ τ * f τ)
    (hW : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun σ => Y σ / (e σ * (e σ * ρ σ))) volume 0 s)
    (hw : ∀ r, w r = ∫ σ in (0 : ℝ)..r, Y σ / (e σ * (e σ * ρ σ)))
    (hΨ : ∀ τ, Ψ τ = ρ τ * deriv e τ * w τ + Y τ / e τ) :
    ContinuousOn Ψ (Set.Ioo 0 1) ∧
    (∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      e b * w b - e a * w a = ∫ τ in a..b, Ψ τ / ρ τ) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1, Ψ τ - Ψ (1 / 2) =
      ∫ σ in (1 / 2 : ℝ)..τ, (ρ σ * c σ * (e σ * w σ) + ρ σ * f σ)) := by
  have hO : IsOpen (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo
  have hOc : (Set.Ioo (0 : ℝ) 1).OrdConnected := Set.ordConnected_Ioo
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hYfun : Y = fun s => ∫ τ in (0 : ℝ)..s, e τ * ρ τ * f τ := funext hY
  have hwfun : w = fun r => ∫ σ in (0 : ℝ)..r, Y σ / (e σ * (e σ * ρ σ)) := funext hw
  have hΨfun : Ψ = fun τ => ρ τ * deriv e τ * w τ + Y τ / e τ := funext hΨ
  have hΨfun' : Ψ = ρ * deriv e * w + Y / e := by funext τ; rw [hΨ τ]; rfl
  have hYc : ContinuousOn Y (Set.Ioo 0 1) := by
    rw [hYfun]; exact (section7_ode_primitive0_continuousOn hgf).mono Set.Ioo_subset_Ico_self
  have hec : ContinuousOn e (Set.Ioo 0 1) := hes.continuousOn
  have hρc : ContinuousOn ρ (Set.Ioo 0 1) := hρs.continuousOn
  have hWc : ContinuousOn (fun σ => Y σ / (e σ * (e σ * ρ σ))) (Set.Ioo 0 1) :=
    hYc.div (hec.mul (hec.mul hρc)) (fun x hx => by
      have := hepos x hx; have := hρpos x hx; positivity)
  have hwd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w (Y x / (e x * (e x * ρ x))) x := by
    intro x hx
    rw [hwfun]
    exact intervalIntegral.integral_hasDerivAt_right (hW x hx)
      (hWc.stronglyMeasurableAtFilter hO x hx) (hWc.continuousAt (hO.mem_nhds hx))
  have hwc : ContinuousOn w (Set.Ioo 0 1) := fun x hx =>
    (hwd x hx).continuousAt.continuousWithinAt
  have hed : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt e (deriv e x) x := fun x hx =>
    ((hes.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)).hasDerivAt
  have he' : ContDiffOn ℝ ∞ (deriv e) (Set.Ioo 0 1) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hO).mp hes).2
  have hed2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv e) (deriv (deriv e) x) x := fun x hx =>
    ((he'.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)).hasDerivAt
  have hρd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ρ (deriv ρ x) x := fun x hx =>
    ((hρs.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)).hasDerivAt
  have hΨc : ContinuousOn Ψ (Set.Ioo 0 1) := by
    rw [hΨfun]
    exact ((hρc.mul he'.continuousOn).mul hwc).add
      (hYc.div hec (fun x hx => (hepos x hx).ne'))
  refine ⟨hΨc, ?_, ?_⟩
  · intro a ha b hb
    have hsub : Set.uIcc a b ⊆ Set.Ioo 0 1 := hOc.uIcc_subset ha hb
    have hcont : ContinuousOn (fun τ => Ψ τ / ρ τ) (Set.uIcc a b) :=
      (hΨc.mono hsub).div (hρc.mono hsub) (fun x hx => (hρpos x (hsub hx)).ne')
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => e x * w x)
      (fun x hx => ?_) hcont.intervalIntegrable).symm
    have hx' := hsub hx
    have hd := (hed x hx').mul (hwd x hx')
    convert hd using 1
    rw [hΨ x]
    have := hepos x hx'
    have := hρpos x hx'
    field_simp
  · intro τ hτ
    have hsub : Set.uIcc (1 / 2 : ℝ) τ ⊆ Set.Ioo 0 1 := hOc.uIcc_subset hhalf hτ
    have hgf12 : IntervalIntegrable (fun t => e t * ρ t * f t) volume (1 / 2) τ :=
      (hgf (1 / 2) hhalf).symm.trans (hgf τ hτ)
    have hYeq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        Y x = Y (1 / 2) + ∫ t in (1 / 2 : ℝ)..x, e t * ρ t * f t := by
      intro x hx
      rw [hY x, hY (1 / 2), intervalIntegral.integral_add_adjacent_intervals (hgf (1 / 2) hhalf)
        ((hgf (1 / 2) hhalf).symm.trans (hgf x hx))]
    have hw1 : ContDiffOn ℝ 1 w (Set.Ioo 0 1) := by
      rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hO]
      refine ⟨fun x hx => (hwd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact contDiffOn_zero.mpr (hWc.congr (fun x hx => (hwd x hx).deriv))
    have hP1 : AbsolutelyContinuousOnInterval (fun x => ρ x * deriv e x * w x) (1 / 2) τ :=
      ((((hρs.of_le (by simp)).mul (he'.of_le (by simp))).mul hw1).mono hsub).absolutelyContinuousOnInterval
    have hYac : AbsolutelyContinuousOnInterval Y (1 / 2) τ := by
      have h1 : AbsolutelyContinuousOnInterval
          (fun x => Y (1 / 2) + ∫ t in (1 / 2 : ℝ)..x, e t * ρ t * f t) (1 / 2) τ :=
        ((contDiffOn_const (c := Y (1 / 2))).absolutelyContinuousOnInterval).add
          (hgf12.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc)
      exact h1.congr (fun x hx => (hYeq x (hsub hx)).symm)
    have hinv : AbsolutelyContinuousOnInterval (fun x => 1 / e x) (1 / 2) τ :=
      ((contDiffOn_const.div (hes.of_le (by simp)) (fun x hx => (hepos x hx).ne')).mono
        hsub).absolutelyContinuousOnInterval
    have hΨac : AbsolutelyContinuousOnInterval Ψ (1 / 2) τ := by
      have h2 := hP1.add (hYac.fun_mul hinv)
      refine h2.congr (fun x _ => ?_)
      simp only [Pi.add_apply]
      rw [hΨ x, mul_one_div]
    rw [← hΨac.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hgf12.ae_hasDerivAt_integral] with x hx hxI
    have hxu : x ∈ Set.uIcc (1 / 2 : ℝ) τ := Set.uIoc_subset_uIcc hxI
    have hx' := hsub hxu
    have hYd : HasDerivAt Y (e x * ρ x * f x) x := by
      have h1 := (hx hxu (1 / 2) Set.left_mem_uIcc).const_add (Y (1 / 2))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hx'] with y hy using hYeq y hy
    have hd := (((hρd x hx').mul (hed2 x hx')).mul (hwd x hx')).add
      (hYd.div (hed x hx') (hepos x hx').ne')
    rw [hΨfun', hd.deriv]
    have hL := heL x hx'
    have hex := hepos x hx'
    have hρx := hρpos x hx'
    have key : ρ x * deriv e x * (Y x / (e x * (e x * ρ x))) +
        (e x * ρ x * f x * e x - Y x * deriv e x) / e x ^ 2 = ρ x * f x := by
      field_simp
      ring
    simp only [Pi.mul_apply]
    linear_combination w x * hL + key

end PaperFormalization.Internal

end
