module

public import PaperFormalization.Internal.Section5UHStatementsB6B12
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Section 5 (Lemma 5.5): weak maximum principle for harmonic functions -/

set_option autoImplicit false

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
theorem section5_second_deriv_nonpos {ψ : ℝ → ℝ} {c : ℝ} (hloc : IsLocalMax ψ 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ t) (hc : HasDerivAt (deriv ψ) c 0) : c ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have h0 : deriv ψ 0 = 0 := IsLocalMax.deriv_eq_zero hloc
  have hs : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope (deriv ψ) 0 t :=
    (hasDerivAt_iff_tendsto_slope.1 hc).eventually (lt_mem_nhds hpos)
  have hs' : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → 0 < slope (deriv ψ) 0 t := by
    rw [eventually_nhdsWithin_iff] at hs
    exact hs
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 (hloc.and (hd.and hs'))
  have hmem : ∀ t, 0 ≤ t → t ≤ e / 2 → ψ t ≤ ψ 0 ∧ DifferentiableAt ℝ ψ t := by
    intro t ht1 ht2
    have := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht1]; linarith)
    exact ⟨this.1, this.2.1⟩
  have hmono : StrictMonoOn ψ (Set.Icc 0 (e / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · intro t ht
      exact (hmem t ht.1 ht.2).2.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := (hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2])).2.2
        (ne_of_gt ht.1)
      rw [slope_def_field, h0, sub_zero, sub_zero] at this
      exact (div_pos_iff_of_pos_right ht.1).1 this
  have := hmono (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith)) (by linarith)
  exact absurd (hmem (e / 2) (by linarith) le_rfl).1 (not_le.2 this)

theorem section5_second_deriv_dir_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {y : E} (hg : ContDiffAt ℝ 2 g y) (hloc : IsLocalMax g y) (v : E) :
    iteratedFDeriv ℝ 2 g y ![v, v] ≤ 0 := by
  have hline : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) := by
    have : Continuous (fun t : ℝ => y + t • v) := by fun_prop
    simpa using this.tendsto 0
  have hψ : IsLocalMax (fun t : ℝ => g (y + t • v)) 0 := by
    have h' : ∀ᶠ t in 𝓝 (0 : ℝ), g (y + t • v) ≤ g y := hline.eventually hloc
    show ∀ᶠ t in 𝓝 (0 : ℝ), g (y + t • v) ≤ g (y + (0 : ℝ) • v)
    simpa only [zero_smul, add_zero] using h'
  have hcd : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 g (y + t • v) :=
    hline.eventually (hg.eventually (by simp))
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t : ℝ => g (y + t • v)) t := by
    filter_upwards [hcd] with t ht
    have h1 : DifferentiableAt ℝ g (y + t • v) := ht.differentiableAt (by norm_num)
    exact h1.comp t (by fun_prop)
  have hder : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun t : ℝ => g (y + t • v)) t = fderiv ℝ g (y + t • v) v := by
    filter_upwards [hcd] with t ht
    have h1 : HasFDerivAt g (fderiv ℝ g (y + t • v)) (y + t • v) :=
      (ht.differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => y + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    exact (h1.comp_hasDerivAt t h2).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ g (y + t • v)) (fderiv ℝ (fderiv ℝ g) y v) 0 := by
    have hF : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) (y + (0 : ℝ) • v) := by
      simpa using hfd.hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℝ) h2
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ g (y + t • v) v)
      (fderiv ℝ (fderiv ℝ g) y v v) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3)
  have h5 := h4.congr_of_eventuallyEq hder
  rw [iteratedFDeriv_two_apply]
  simpa using section5_second_deriv_nonpos hψ hdiff h5


theorem section5_laplacian_sqdist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x₀ y : E) :
    Laplacian.laplacian (fun x : E => ‖x - x₀‖ ^ 2) y = 2 * (Module.finrank ℝ E : ℝ) := by
  have hq1 : ∀ x : E, HasFDerivAt (fun x : E => ‖x - x₀‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (x - x₀)) x := by
    intro x
    have := ((hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const x₀))
    simp only [ContinuousLinearMap.comp_id] at this
    exact this
  have hq : fderiv ℝ (fun x : E => ‖x - x₀‖ ^ 2) = fun x => (2 : ℕ) • innerSL ℝ (x - x₀) := by
    funext x; exact (hq1 x).fderiv
  have h2 : ∀ v : E, iteratedFDeriv ℝ 2 (fun x : E => ‖x - x₀‖ ^ 2) y ![v, v] = 2 * ‖v‖ ^ 2 := by
    intro v
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hq]
    have hd : HasFDerivAt (fun x : E => (2 : ℕ) • innerSL ℝ (x - x₀))
        (((2 : ℕ) • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) y := by
      have := ((2 : ℕ) • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const x₀)
      simp only [ContinuousLinearMap.comp_id] at this
      exact this
    rw [hd.fderiv]
    simp
    exact real_inner_self_eq_norm_sq v
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [h2, OrthonormalBasis.norm_eq_one]
  ring

theorem section5_harmonic_max_principle : section5_harmonic_max_principle_statement := by
  intro n hn W f M hW hWb hfc hharm hbd x₀ hx₀
  by_contra hlt
  rw [not_le] at hlt
  have hcl : IsCompact (closure W) := hWb.isCompact_closure
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le.1 hWb.closure)
  set D : ℝ := C + ‖x₀‖ with hD
  have hDn : ∀ z ∈ closure W, ‖z - x₀‖ ≤ D := fun z hz =>
    (norm_sub_le _ _).trans (by linarith [hC z hz])
  have hD0 : 0 ≤ D := by
    have := hDn x₀ (subset_closure hx₀); simp at this; exact this
  set δ : ℝ := (f x₀ - M) / (2 * (D ^ 2 + 1)) with hδ
  have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
  set q : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ‖z - x₀‖ ^ 2 with hq
  set g : EuclideanSpace ℝ (Fin n) → ℝ := f + δ • q with hg
  have hqc : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hgc : ContinuousOn g (closure W) :=
    hfc.add (hqc.continuous.continuousOn.const_smul δ)
  obtain ⟨y, hy, hymax⟩ := hcl.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hgc
  have hgx₀ : g x₀ = f x₀ := by simp [hg, hq]
  have hyW : y ∈ W := by
    by_contra hyW
    have hyf : y ∈ frontier W := by
      rw [frontier, hW.interior_eq]; exact ⟨hy, hyW⟩
    have h1 := hbd y hyf
    have h2 : g x₀ ≤ g y := hymax (subset_closure hx₀)
    have h3 : q y ≤ D ^ 2 := by
      rw [hq]; exact pow_le_pow_left₀ (norm_nonneg _) (hDn y hy) 2
    have h4 : g y ≤ M + δ * D ^ 2 := by
      simp only [hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    have h5 : δ * D ^ 2 < (f x₀ - M) / 2 := by
      rw [hδ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg D, sub_pos.2 hlt]
    linarith
  have hloc : IsLocalMax g y :=
    hymax.isLocalMax (mem_of_superset (hW.mem_nhds hyW) subset_closure)
  have hharm_y := hharm y hyW
  have hfd : ContDiffAt ℝ 2 f y := hharm_y.1
  have hδq : ContDiffAt ℝ 2 (δ • q) y := hqc.contDiffAt.const_smul δ
  have hgd : ContDiffAt ℝ 2 g y := hfd.add hδq
  have hlap : Laplacian.laplacian g y =
      Laplacian.laplacian f y + δ * Laplacian.laplacian q y := by
    rw [hg, hfd.laplacian_add hδq, InnerProductSpace.laplacian_smul δ hqc.contDiffAt]
    rfl
  have hf0 : Laplacian.laplacian f y = 0 := hharm_y.2.self_of_nhds
  have hq2 : Laplacian.laplacian q y = 2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) :=
    section5_laplacian_sqdist x₀ y
  have hrank : (1 : ℝ) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]; exact_mod_cast hn
  have hpos : 0 < Laplacian.laplacian g y := by
    rw [hlap, hf0, hq2]; nlinarith
  have hneg : Laplacian.laplacian g y ≤ 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact Finset.sum_nonpos fun i _ => section5_second_deriv_dir_nonpos hgd hloc _
  linarith

end PaperFormalization.Internal
