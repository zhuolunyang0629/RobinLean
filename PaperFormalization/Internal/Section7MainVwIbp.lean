module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Theorem 1.2, radial equation: interval tools (Section7MainVwIbp)

Generic one-dimensional tools on `(0,R)`: a compact subset of `(0,R)` lies in a
smaller open interval, set integrals of functions vanishing off `(a,b)` are interval integrals, integration by
parts against the primitive of an integrable function (FTC for absolutely continuous functions), local
integrability from a continuous bound, and integrability of a locally integrable function times a continuous
function compactly supported in `(0,R)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- A compact subset of `(0,R)` and a point `c ∈ (0,R)` lie in a smaller open interval `(a,b)`. -/
theorem section7_vw_exists_Ioo {R c : ℝ} {K : Set ℝ} (hK : IsCompact K) (hKs : K ⊆ Ioo 0 R)
    (hc : c ∈ Ioo 0 R) :
    ∃ a b : ℝ, 0 < a ∧ a < c ∧ c < b ∧ b < R ∧ K ⊆ Ioo a b := by
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨c / 2, (c + R) / 2, by linarith [hc.1], by linarith [hc.1], by linarith [hc.2],
      by linarith [hc.2], ?_⟩
    rw [he]
    exact empty_subset _
  obtain ⟨m, hm, hml⟩ := hK.exists_isLeast hne
  obtain ⟨M, hM, hMu⟩ := hK.exists_isGreatest hne
  have hm0 := (hKs hm).1
  have hMR := (hKs hM).2
  have h1 := lt_min hm0 hc.1
  have h2 := max_lt hMR hc.2
  have h3 := min_le_left m c
  have h4 := min_le_right m c
  have h5 := le_max_left M c
  have h6 := le_max_right M c
  refine ⟨min m c / 2, (max M c + R) / 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro x hx
  have h7 : m ≤ x := hml hx
  have h8 : x ≤ M := hMu hx
  exact ⟨by linarith, by linarith⟩

/-- A function vanishing off `(a,b) ⊆ (0,R)` has the same integral over `(0,R)`, over `ℝ` and over `a..b`. -/
theorem section7_vw_setIntegral_eq {R a b : ℝ} {g : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R)
    (hg : ∀ x, x ∉ Ioo a b → g x = 0) :
    (∫ x in Ioo 0 R, g x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 R) (fun x hx => hg x (fun h => hx
      ⟨by linarith [h.1], by linarith [h.2]⟩)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)
      (fun x hx => hg x (fun h => hx ⟨h.1, h.2.le⟩))]

theorem section7_vw_integral_eq {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ∀ x, x ∉ Ioo a b → g x = 0) :
    (∫ x, g x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)
      (fun x hx => hg x (fun h => hx ⟨h.1, h.2.le⟩))]

/-- Integration by parts against the primitive `x ↦ ∫_c^x f` of an integrable `f`, for a `C¹` function
vanishing at both ends. -/
theorem section7_vw_ibp {a b c : ℝ} {f φ : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hc : c ∈ uIcc a b) (hφ : ContDiff ℝ 1 φ) (ha : φ a = 0) (hb : φ b = 0) :
    (∫ x in a..b, (∫ t in c..x, f t) * deriv φ x) = -∫ x in a..b, f x * φ x := by
  have hF := hf.absolutelyContinuousOnInterval_intervalIntegral hc
  have hφac : AbsolutelyContinuousOnInterval φ a b :=
    hφ.contDiffOn.absolutelyContinuousOnInterval
  rw [hF.integral_mul_deriv_eq_deriv_mul hφac, ha, hb, mul_zero, mul_zero, sub_zero, zero_sub]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hf.ae_hasDerivAt_integral] with x hx hxI
  rw [(hx (uIoc_subset_uIcc hxI) c hc).deriv]

/-- A function dominated on `(0,R)` by a continuous function is integrable on every `[a,b] ⊆ (0,R)`. -/
theorem section7_vw_locInt_of_bound {R : ℝ} {f g : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 R)))
    (hg : ContinuousOn g (Ioo 0 R)) (hfg : ∀ r ∈ Ioo 0 R, |f r| ≤ g r) :
    ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable f volume a b := by
  intro a ha b hb
  have hsub : uIcc a b ⊆ Ioo 0 R := ordConnected_Ioo.uIcc_subset ha hb
  have hgi : IntervalIntegrable g volume a b := (hg.mono hsub).intervalIntegrable
  refine hgi.mono_fun' (hf.mono_set (uIoc_subset_uIcc.trans hsub)) ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun x hx => ?_)
  change ‖f x‖ ≤ g x
  rw [Real.norm_eq_abs]
  exact hfg x (hsub (uIoc_subset_uIcc hx))

theorem section7_vw_locInt_of_continuousOn {R : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 R)) :
    ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable f volume a b := fun _ ha _ hb =>
  (hf.mono (ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable

theorem section7_vw_locInt_mul {R : ℝ} {f g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 R))
    (hf : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable f volume a b) :
    ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable (fun x => g x * f x) volume a b :=
  fun a ha b hb => (hf a ha b hb).continuousOn_mul (hg.mono (ordConnected_Ioo.uIcc_subset ha hb))

/-- A locally integrable function on `(0,R)` times a continuous function compactly supported in `(0,R)` is
integrable on `(0,R)`. -/
theorem section7_vw_integrableOn_mul {R : ℝ} {f φ : ℝ → ℝ}
    (hf : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable f volume a b)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo 0 R) :
    IntegrableOn (fun x => f x * φ x) (Ioo 0 R) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Ioo_eq_empty (by linarith)]
    exact integrableOn_empty
  obtain ⟨a, b, ha, hac, hcb, hb, hK⟩ :=
    section7_vw_exists_Ioo hφc hφs (show R / 2 ∈ Ioo 0 R from ⟨by linarith, by linarith⟩)
  have hab : a ≤ b := by linarith
  have h1 : IntervalIntegrable (fun x => f x * φ x) volume a b :=
    (hf a ⟨ha, by linarith⟩ b ⟨by linarith, hb⟩).mul_continuousOn hφ.continuousOn
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 h1).of_forall_sdiff_eq_zero
    measurableSet_Ioo (fun x hx => ?_)
  have hx' : x ∉ tsupport φ := fun h => hx.2 ⟨(hK h).1, (hK h).2.le⟩
  rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]

/-- Derivatives of a compactly supported test function vanish off its support. -/
theorem section7_vw_zero_off {ψ ρ : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport ψ) :
    ψ x = 0 ∧ deriv ψ x = 0 ∧ deriv (fun r => ρ r * deriv ψ r) x = 0 := by
  have h1 : x ∉ tsupport (deriv ψ) := fun h => hx (tsupport_deriv_subset h)
  have h2 : x ∉ tsupport (fun r => ρ r * deriv ψ r) := fun h => h1 (tsupport_mul_subset_right h)
  exact ⟨image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport h1,
    image_eq_zero_of_notMem_tsupport (fun h => h2 (tsupport_deriv_subset h))⟩

/-- Quotient of a smooth function by a smooth function that does not vanish on its support. -/
theorem section7_vw_contDiff_div {χ ρ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hρ : ContDiff ℝ ∞ ρ)
    (hρ0 : ∀ x ∈ tsupport χ, ρ x ≠ 0) :
    ContDiff ℝ ∞ (fun x => χ x / ρ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.div hρ.contDiffAt (hρ0 x hx)
  · have h0 : (fun x => χ x / ρ x) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- A primitive based at an interior point is continuous on `(0,R)`. -/
theorem section7_vw_primitive_continuousOn {R x₀ : ℝ} {f : ℝ → ℝ} (hx₀ : x₀ ∈ Ioo 0 R)
    (hf : ∀ a ∈ Ioo 0 R, ∀ b ∈ Ioo 0 R, IntervalIntegrable f volume a b) :
    ContinuousOn (fun x => ∫ t in x₀..x, f t) (Ioo 0 R) := by
  intro x hx
  have hm : 0 < min x x₀ := lt_min hx.1 hx₀.1
  have hM : max x x₀ < R := max_lt hx.2 hx₀.2
  have h1 := min_le_left x x₀
  have h2 := min_le_right x x₀
  have h3 := le_max_left x x₀
  have h4 := le_max_right x x₀
  have ha : min x x₀ / 2 ∈ Ioo (0 : ℝ) R := ⟨by positivity, by linarith⟩
  have hb : (R + max x x₀) / 2 ∈ Ioo (0 : ℝ) R := ⟨by linarith, by linarith⟩
  have hab : min x x₀ / 2 ≤ (R + max x x₀) / 2 := by linarith
  have hx₀m : x₀ ∈ uIcc (min x x₀ / 2) ((R + max x x₀) / 2) := by
    rw [uIcc_of_le hab]
    exact ⟨by linarith, by linarith⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' (hf _ ha _ hb) hx₀m
  rw [uIcc_of_le hab] at hc
  exact (hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

end PaperFormalization.Internal

end
