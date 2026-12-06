module

public import PaperFormalization.Internal.Section7MainProjStatements
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode test function

For `ψ ∈ C_c^∞(0,1)` put `η(s) = ψ(√s)/√s`; then `η ∈ C^∞(ℝ)` vanishes off `[δ², (1−δ)²]`, and
`Φ(t) = η(|t|²) t₁ = ψ(|t|) t₁/|t|`. Radial compositions `α(|t|²)·k(t)` are smooth tests supported in `B₁`
with `∂_w [α(|t|²) k] = 2α′(|t|²)⟪t,w⟫ k + α(|t|²) ∂_w k`. -/

set_option autoImplicit false

@[expose] public section

open Filter Set
open scoped ContDiff Topology
namespace PaperFormalization.Internal

/-- A test function on `(0,1)` vanishes on `(−∞, δ) ∪ (1−δ, ∞)` for some `δ ∈ (0, 1/2)`. -/
theorem section7_proj_support_gap (ψ : ℝ → ℝ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ r, (r < δ ∨ 1 - δ < r) → ψ r = 0 := by
  obtain ⟨δ, hδ, hsub⟩ := hψc.isCompact.exists_cthickening_subset_open isOpen_Ioo hψs
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro r hr
  by_contra hne
  have hmem : r ∈ tsupport ψ := subset_closure hne
  have h1 : r - δ ∈ Metric.cthickening δ (tsupport ψ) :=
    Metric.mem_cthickening_of_dist_le _ r _ _ hmem (by
      rw [Real.dist_eq]; rw [abs_le]; constructor <;> linarith)
  have h2 : r + δ ∈ Metric.cthickening δ (tsupport ψ) :=
    Metric.mem_cthickening_of_dist_le _ r _ _ hmem (by
      rw [Real.dist_eq]; rw [abs_le]; constructor <;> linarith)
  have h1' := (hsub h1).1
  have h2' := (hsub h2).2
  have hm := min_le_left δ (1 / 4)
  rcases hr with hr | hr <;> linarith

theorem section7_proj_eta_zero (ψ : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hψ0 : ∀ r, (r < δ ∨ 1 - δ < r) → ψ r = 0) (s : ℝ) (hs : s < δ ^ 2 ∨ (1 - δ) ^ 2 < s) :
    section7_proj_eta ψ s = 0 := by
  unfold section7_proj_eta
  rcases hs with hs | hs
  · have : Real.sqrt s < δ := by
      rcases le_or_gt s 0 with h0 | h0
      · rw [Real.sqrt_eq_zero'.mpr h0]; exact hδ
      · rw [Real.sqrt_lt' hδ]; exact hs
    rw [hψ0 _ (Or.inl this), zero_div]
  · have : 1 - δ < Real.sqrt s := by
      rw [Real.lt_sqrt (by linarith)]; exact hs
    rw [hψ0 _ (Or.inr this), zero_div]

theorem section7_proj_eta_contDiff (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (δ : ℝ) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) (hψ0 : ∀ r, (r < δ ∨ 1 - δ < r) → ψ r = 0) :
    ContDiff ℝ ∞ (section7_proj_eta ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_or_ge s (δ ^ 2) with hs | hs
  · have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 s] section7_proj_eta ψ := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      exact (section7_proj_eta_zero ψ δ hδ hδ2 hψ0 x (Or.inl hx)).symm
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm
  · have hs0' : 0 < s := lt_of_lt_of_le (by positivity) hs
    have hsq : ContDiffAt ℝ ∞ Real.sqrt s := Real.contDiffAt_sqrt hs0'.ne'
    have hsqne : Real.sqrt s ≠ 0 := Real.sqrt_ne_zero'.mpr hs0'
    exact (hψ.contDiffAt.comp s hsq).div hsq hsqne

/-- A function vanishing on `(−∞,p) ∪ (q,∞)` has vanishing derivative there. -/
theorem section7_proj_deriv_zero (f : ℝ → ℝ) (p q : ℝ) (hf : ∀ s, (s < p ∨ q < s) → f s = 0) :
    ∀ s, (s < p ∨ q < s) → deriv f s = 0 := by
  intro s hs
  have hev : f =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    rcases hs with hs | hs
    · filter_upwards [Iio_mem_nhds hs] with x hx
      exact hf x (Or.inl hx)
    · filter_upwards [Ioi_mem_nhds hs] with x hx
      exact hf x (Or.inr hx)
  rw [hev.deriv_eq]
  simp

/-- `η(r²) = ψ(r)/r` for `r > 0`. -/
theorem section7_proj_eta_sq (ψ : ℝ → ℝ) (r : ℝ) (hr : 0 < r) :
    section7_proj_eta ψ (r ^ 2) = ψ r / r := by
  unfold section7_proj_eta
  rw [Real.sqrt_sq hr.le]

/-- Smoothness, compact support in `B₁` of `α(|t|²)·k(t)`, for `α` vanishing off `[p,q] ⊂ (0,1)`. -/
theorem section7_proj_radial_test {d : ℕ} (α : ℝ → ℝ) (hα : ContDiff ℝ ∞ α) (p q : ℝ)
    (hq : q < 1) (hα0 : ∀ s, (s < p ∨ q < s) → α s = 0)
    (k : EuclideanSpace ℝ (Fin d) → ℝ) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (fun t : EuclideanSpace ℝ (Fin d) => α (‖t‖ ^ 2) * k t) ∧
    HasCompactSupport (fun t : EuclideanSpace ℝ (Fin d) => α (‖t‖ ^ 2) * k t) ∧
    tsupport (fun t : EuclideanSpace ℝ (Fin d) => α (‖t‖ ^ 2) * k t) ⊆
      {t | ‖t‖ ^ 2 ∈ Icc p q} ∧
    {t : EuclideanSpace ℝ (Fin d) | ‖t‖ ^ 2 ∈ Icc p q} ⊆ Metric.ball 0 1 := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := {t | ‖t‖ ^ 2 ∈ Icc p q}
  have hKc : IsClosed K := isClosed_Icc.preimage (continuous_norm.pow 2)
  have hKb : K ⊆ Metric.ball 0 1 := by
    intro t ht
    rw [mem_ball_zero_iff]
    have h1 : ‖t‖ ^ 2 < 1 := lt_of_le_of_lt ht.2 hq
    nlinarith [norm_nonneg t]
  have hsupp : Function.support (fun t : EuclideanSpace ℝ (Fin d) => α (‖t‖ ^ 2) * k t) ⊆ K := by
    intro t ht
    by_contra hK
    apply ht
    have : ‖t‖ ^ 2 < p ∨ q < ‖t‖ ^ 2 := by
      simp only [K, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hK
      exact hK
    simp [hα0 _ this]
  have hts : tsupport (fun t : EuclideanSpace ℝ (Fin d) => α (‖t‖ ^ 2) * k t) ⊆ K :=
    closure_minimal hsupp hKc
  have hKcpt : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hKc (Metric.isBounded_ball.subset hKb)
  refine ⟨(hα.comp (contDiff_norm_sq ℝ)).mul hk, ?_, hts, hKb⟩
  exact hKcpt.of_isClosed_subset (isClosed_tsupport _) hts

/-- Derivative of `α(|t|²)·k(t)`. -/
theorem section7_proj_radial_fderiv {d : ℕ} (α : ℝ → ℝ) (hα : Differentiable ℝ α)
    (k : EuclideanSpace ℝ (Fin d) → ℝ) (hk : Differentiable ℝ k)
    (t w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun t : EuclideanSpace ℝ (Fin d) => α (‖t‖ ^ 2) * k t) t w =
      deriv α (‖t‖ ^ 2) * (2 * inner ℝ t w) * k t + α (‖t‖ ^ 2) * fderiv ℝ k t w := by
  have hn : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2)
      (2 • (innerSL ℝ t : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) t :=
    (hasStrictFDerivAt_norm_sq t).hasFDerivAt
  have ha : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => α (‖x‖ ^ 2))
      (deriv α (‖t‖ ^ 2) • (2 • (innerSL ℝ t : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) t :=
    (hα (‖t‖ ^ 2)).hasDerivAt.comp_hasFDerivAt t hn
  have hm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => α (‖x‖ ^ 2) * k x)
      (α (‖t‖ ^ 2) • fderiv ℝ k t +
        k t • (deriv α (‖t‖ ^ 2) • (2 • (innerSL ℝ t : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)))) t :=
    ha.mul (hk t).hasFDerivAt
  rw [hm.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply, nsmul_eq_mul]
  push_cast
  ring

/-- Derivative of a coordinate function. -/
theorem section7_proj_fderiv_coord {d : ℕ} (j : Fin d) (x w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => x j) x w = w j := by
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => x j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
  rw [h.fderiv]
  rfl

theorem section7_proj_coord_contDiff {d : ℕ} (j : Fin d) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => x j) :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

end PaperFormalization.Internal

end
