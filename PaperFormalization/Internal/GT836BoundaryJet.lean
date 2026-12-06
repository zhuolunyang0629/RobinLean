module

public import PaperFormalization.Internal.GT836BoundaryJetDet
public import PaperFormalization.Internal.GT836ConormalChartNormal
public import PaperFormalization.Internal.GT836ConormalChartCoord
public import PaperFormalization.Internal.GT836NormalLiftGeometry
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The conormal chart's boundary jet (`gt836_chart_boundary_jet_statement`)

On the plane `y_j = 0`: `b ∘ P = b` gives `∂_j b = 0`; the chart identity `Ψ = id + b e_j` on the plane
gives the tangential columns of `DΨ(y)`, and the normal column `e_j - ∇b` is a hypothesis, so
`DΨ(y) = I + e_j ∇bᵀ - ∇b e_jᵀ` and `det DΨ(y) = 1 + ‖∇b‖²`. From `Ψ ∘ χ = id` near `Ψ y`,
`DΨ(y) Dχ(Ψ y) = I`, so the `j`-th row of `Dχ(Ψ y)` is `(e_j - ∇b)/(1 + ‖∇b‖²)` and `A_jj = 1`. -/

set_option autoImplicit false

public section

open Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization in
/-- Exactly `gt836_chart_boundary_jet_statement`: on the plane the conormal chart has
`|det DΨ| = 1 + ‖∇b‖²` and `A_jj = 1`, derived from the chart's boundary jet only. -/
theorem gt836_chart_boundary_jet :
  ∀ (n : ℕ) (j : Fin n) (s r : ℝ), 0 < s → s ≤ 4 * r →
  let E := EuclideanSpace ℝ (Fin n)
  let e : E := PiLp.single 2 j (1 : ℝ)
  let P : E → E := fun x => WithLp.toLp 2 (fun i => if i = j then 0 else x i)
  ∀ (b : E → ℝ) (D : TopologicalSpace.Opens E) (Ψ χ : E → E),
  ContDiffOn ℝ 1 b (Metric.ball (0 : E) (4 * r)) →
  (∀ x ∈ Metric.ball (0 : E) (4 * r), b (P x) = b x) →
  Set.BijOn Ψ (Metric.ball (0 : E) s) (D : Set E) →
  (∀ y ∈ Metric.ball (0 : E) s, χ (Ψ y) = y) →
  ContDiffOn ℝ 1 Ψ (Metric.ball (0 : E) s) →
  ContDiffOn ℝ 1 χ (D : Set E) →
  (∀ y ∈ Metric.ball (0 : E) s, y j = 0 →
    Ψ y = y + b y • e ∧ (fderiv ℝ Ψ y) e = e - gradient b y) →
  let A := fun i k y =>
    |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| *
      ∑ l : Fin n,
        ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) i *
        ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) k
  ∀ y ∈ Metric.ball (0 : E) s, y j = 0 →
    |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| = 1 + ‖gradient b y‖ ^ 2 ∧ A j j y = 1 := by
  intro n j s r hs hsr E e P b D Ψ χ hb hbP hbij hχΨ hΨ hχ hjet A y hy hyj
  have hy4 : y ∈ Metric.ball (0 : E) (4 * r) := Metric.ball_subset_ball hsr hy
  have hbd : DifferentiableAt ℝ b y :=
    (hb.differentiableOn one_ne_zero y hy4).differentiableAt (Metric.isOpen_ball.mem_nhds hy4)
  have hΨd : DifferentiableAt ℝ Ψ y :=
    (hΨ.differentiableOn one_ne_zero y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  have hΨyD : Ψ y ∈ (D : Set E) := hbij.mapsTo hy
  have hχd : DifferentiableAt ℝ χ (Ψ y) :=
    (hχ.differentiableOn one_ne_zero _ hΨyD).differentiableAt (D.isOpen.mem_nhds hΨyD)
  have hχy : χ (Ψ y) = y := hχΨ y hy
  -- the normal derivative of `b` vanishes, so `∇b(y) ⊥ e`
  have hPeq : ∀ x : E, gt836_normalProjection n j x = P x := by
    intro x
    ext i
    rw [gt836_normalProjection_apply]
  have hbe : fderiv ℝ b y e = 0 :=
    gt836_chart_fderiv_normal_eq_zero j Metric.isOpen_ball
      (fun x hx => by rw [hPeq]; exact hbP x hx) hy4 hbd
  have hgj : gradient b y j = 0 := by
    rw [gt836_chart_gradient_apply]
    exact hbe
  have hginner : ∀ v : E, inner ℝ (gradient b y) v = fderiv ℝ b y v :=
    gt836_chart_inner_gradient b y
  -- tangential columns of `DΨ(y)` from `Ψ = id + b e` on the plane
  have htan : ∀ v : E, v j = 0 → fderiv ℝ Ψ y v = v + fderiv ℝ b y v • e := by
    intro v hv
    have hγ : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
    have h1 : HasDerivAt (fun t : ℝ => Ψ (y + t • v)) (fderiv ℝ Ψ y v) 0 :=
      hΨd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
    have h2 : HasDerivAt (fun t : ℝ => (y + t • v) + b (y + t • v) • e)
        (v + fderiv ℝ b y v • e) 0 :=
      hγ.add ((hbd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)).smul_const e)
    have hev : (fun t : ℝ => Ψ (y + t • v)) =ᶠ[𝓝 0]
        fun t => (y + t • v) + b (y + t • v) • e := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • v ∈ Metric.ball (0 : E) s :=
        hγ.continuousAt.preimage_mem_nhds (by simpa using Metric.isOpen_ball.mem_nhds hy)
      filter_upwards [hmem] with t ht
      exact (hjet _ ht (by show y j + t * v j = 0; rw [hyj, hv]; ring)).1
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  -- the full derivative on the plane: `DΨ(y) = I + e ∇bᵀ - ∇b eᵀ`
  have hLx : ∀ x : E, fderiv ℝ Ψ y x = x + inner ℝ (gradient b y) x • e - x j • gradient b y := by
    intro x
    have hPx : P x = x - x j • e := gt836V05a_proj_eq j x
    have hPj : (P x) j = 0 := by simp [P]
    have hLe : fderiv ℝ Ψ y e = e - gradient b y := (hjet y hy hyj).2
    calc fderiv ℝ Ψ y x = fderiv ℝ Ψ y (P x) + x j • fderiv ℝ Ψ y e := by
          rw [← map_smul, ← map_add, hPx, sub_add_cancel]
      _ = (P x + fderiv ℝ b y (P x) • e) + x j • (e - gradient b y) := by
          rw [htan _ hPj, hLe]
      _ = x + inner ℝ (gradient b y) x • e - x j • gradient b y := by
          rw [hPx, map_sub, map_smul, hbe, hginner, smul_zero, sub_zero]
          module
  -- the determinant
  have hdet : LinearMap.det (fderiv ℝ Ψ y).toLinearMap = 1 + ‖gradient b y‖ ^ 2 :=
    gt836V05a_det_eq j (gradient b y) hgj (fderiv ℝ Ψ y) hLx
  have habs : |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| = 1 + ‖gradient b y‖ ^ 2 := by
    rw [hdet]
    exact abs_of_pos (by positivity)
  refine ⟨habs, ?_⟩
  -- `DΨ(y) ∘ Dχ(Ψ y) = I` from `Ψ ∘ χ = id` near `Ψ y`
  have hLM : (fderiv ℝ Ψ y).comp (fderiv ℝ χ (Ψ y)) = ContinuousLinearMap.id ℝ E := by
    have hΨχ : (fun z => Ψ (χ z)) =ᶠ[𝓝 (Ψ y)] id := by
      filter_upwards [D.isOpen.mem_nhds hΨyD] with z hz
      obtain ⟨y', hy', rfl⟩ := hbij.surjOn hz
      rw [hχΨ y' hy']
      rfl
    have hΨd' : HasFDerivAt Ψ (fderiv ℝ Ψ y) (χ (Ψ y)) := by
      rw [hχy]
      exact hΨd.hasFDerivAt
    have h1 : HasFDerivAt (fun z => Ψ (χ z)) ((fderiv ℝ Ψ y).comp (fderiv ℝ χ (Ψ y))) (Ψ y) :=
      hΨd'.comp (Ψ y) hχd.hasFDerivAt
    have h2 : HasFDerivAt (fun z => Ψ (χ z)) (ContinuousLinearMap.id ℝ E) (Ψ y) :=
      (hasFDerivAt_id (Ψ y)).congr_of_eventuallyEq hΨχ
    exact h1.unique h2
  -- the `j`-th row of `Dχ(Ψ y)` is `(e - ∇b)/(1 + ‖∇b‖²)`
  set g := gradient b y with hg
  set c : ℝ := 1 + ‖g‖ ^ 2 with hc
  have hcpos : 0 < c := by positivity
  have hej : e j = 1 := by simp [e]
  have he1 : ‖e‖ = 1 := gt836_chart_single_norm j
  have hee : inner ℝ e e = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, he1, one_pow]
  have hie : ∀ v : E, inner ℝ e v = v j := by
    intro v
    simpa [e] using EuclideanSpace.inner_single_left j (1 : ℝ) v
  have heg : inner ℝ e g = (0 : ℝ) := by rw [hie, hgj]
  have hge : inner ℝ g e = (0 : ℝ) := by rw [real_inner_comm, heg]
  have hgg : inner ℝ g g = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
  have hrow : ∀ w : E, inner ℝ (e - g) (fderiv ℝ Ψ y w) = c * w j := by
    intro w
    rw [hLx w]
    simp only [inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_right]
    rw [hie w, hee, heg, hge, hgg, hc]
    ring
  have hMj : ∀ l : Fin n,
      (fderiv ℝ χ (Ψ y) (PiLp.single 2 l (1 : ℝ))) j = (e - g) l / c := by
    intro l
    have h := hrow (fderiv ℝ χ (Ψ y) (PiLp.single 2 l (1 : ℝ)))
    have hLMl : fderiv ℝ Ψ y (fderiv ℝ χ (Ψ y) (PiLp.single 2 l (1 : ℝ))) =
        PiLp.single 2 l (1 : ℝ) := by
      have := congrArg (fun T : E →L[ℝ] E => T (PiLp.single 2 l (1 : ℝ))) hLM
      simpa using this
    rw [hLMl] at h
    have h' : inner ℝ (e - g) (PiLp.single 2 l (1 : ℝ) : E) = (e - g) l := by
      have := EuclideanSpace.inner_single_right l (1 : ℝ) (e - g)
      simpa using this
    rw [h'] at h
    rw [eq_div_iff hcpos.ne']
    linarith
  have hsq : ∑ l : Fin n, (e - g) l * (e - g) l = c := by
    have h1 : ‖e - g‖ ^ 2 = ∑ l : Fin n, (e - g) l * (e - g) l := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => sq _
    rw [← h1, norm_sub_sq_real, heg, he1, hc]
    ring
  show |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| *
      ∑ l : Fin n, (fderiv ℝ χ (Ψ y) (PiLp.single 2 l (1 : ℝ))) j *
        (fderiv ℝ χ (Ψ y) (PiLp.single 2 l (1 : ℝ))) j = 1
  simp only [hMj]
  rw [habs]
  have hsum : ∑ l : Fin n, (e - g) l / c * ((e - g) l / c) =
      (∑ l : Fin n, (e - g) l * (e - g) l) / c ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [hsum, hsq]
  field_simp

end PaperFormalization.Internal

end
