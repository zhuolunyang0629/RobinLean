module

public import PaperFormalization.Internal.GT836ConormalChartBasic
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # V02 conormal chart: quantitative local inverse near an expanding linear map -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_local_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ψ : E → E} {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hΨ : ContDiffOn ℝ 1 Ψ U) (A₀ : E →L[ℝ] E) (hA₀ : ∀ v, ‖v‖ ≤ ‖A₀ v‖)
    (hclose : ∀ y ∈ U, ‖fderiv ℝ Ψ y - A₀‖ ≤ 1 / 2) :
    ∃ χ : E → E, IsOpen (Ψ '' U) ∧ Set.BijOn Ψ U (Ψ '' U) ∧
      (∀ y ∈ U, χ (Ψ y) = y) ∧ (∀ x ∈ Ψ '' U, Ψ (χ x) = x) ∧
      ContDiffOn ℝ 1 χ (Ψ '' U) ∧
      (∀ y ∈ U, ∀ y' ∈ U, ‖y - y'‖ ≤ 2 * ‖Ψ y - Ψ y'‖) ∧
      (∀ y ∈ U, ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = fderiv ℝ Ψ y ∧
        fderiv ℝ χ (Ψ y) = (e.symm : E →L[ℝ] E) ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ 2) := by
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ Ψ y := fun y hy =>
    (hΨ.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hlow : ∀ y ∈ U, ∀ v, (1 / 2 : ℝ) * ‖v‖ ≤ ‖fderiv ℝ Ψ y v‖ := by
    intro y hy v
    have h1 := hA₀ v
    have h2 : ‖(fderiv ℝ Ψ y - A₀) v‖ ≤ 1 / 2 * ‖v‖ :=
      ((fderiv ℝ Ψ y - A₀).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hclose y hy) (norm_nonneg v))
    have h4 : ‖A₀ v‖ ≤ ‖fderiv ℝ Ψ y v‖ + ‖(fderiv ℝ Ψ y - A₀) v‖ := by
      calc ‖A₀ v‖ = ‖fderiv ℝ Ψ y v - (fderiv ℝ Ψ y - A₀) v‖ := by
            rw [ContinuousLinearMap.sub_apply, sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    linarith
  obtain ⟨e₀, he₀, hN₀⟩ := gt836_chart_exists_equiv A₀ one_pos (fun v => by
    rw [one_mul]
    exact hA₀ v)
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have happrox : ApproximatesLinearOn Ψ (e₀ : E →L[ℝ] E) U (1 / 2 : ℝ≥0) := by
    intro x hx y hy
    rw [he₀, hhalf]
    exact hUc.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) hdiff hclose hy hx
  have hc : Subsingleton E ∨ (1 / 2 : ℝ≥0) < ‖(e₀.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have hpos : 0 < ‖(e₀.symm : E →L[ℝ] E)‖₊ := by
        rw [pos_iff_ne_zero, ne_eq, nnnorm_eq_zero]
        intro h0
        obtain ⟨v, hv⟩ := exists_ne (0 : E)
        have h1 : e₀.symm v = 0 := by
          have := congrArg (fun T : E →L[ℝ] E => T v) h0
          simpa using this
        exact hv ((e₀.symm.map_eq_zero_iff).mp h1)
      have hle : ‖(e₀.symm : E →L[ℝ] E)‖₊ ≤ 1 := by
        have : ‖(e₀.symm : E →L[ℝ] E)‖ ≤ 1 := by simpa using hN₀
        exact_mod_cast this
      have h1 : 1 ≤ ‖(e₀.symm : E →L[ℝ] E)‖₊⁻¹ := (one_le_inv₀ hpos).mpr hle
      calc (1 / 2 : ℝ≥0) < 1 := by norm_num
        _ ≤ _ := h1
  let PH := happrox.toOpenPartialHomeomorph Ψ U hc hU
  have hsrc : PH.source = U := rfl
  have htgt : PH.target = Ψ '' U := rfl
  have hcoe : (PH : E → E) = Ψ := rfl
  refine ⟨PH.symm, ?_, ⟨Set.mapsTo_image Ψ U, happrox.injOn hc, Set.surjOn_image Ψ U⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← htgt]
    exact PH.open_target
  · intro y hy
    have := PH.left_inv (x := y) (by rw [hsrc]; exact hy)
    rwa [hcoe] at this
  · intro x hx
    have := PH.right_inv (x := x) (by rw [htgt]; exact hx)
    rwa [hcoe] at this
  · intro x hx
    have hxt : x ∈ PH.target := by rw [htgt]; exact hx
    have hyU : PH.symm x ∈ U := by rw [← hsrc]; exact PH.map_target hxt
    obtain ⟨e, he, -⟩ := gt836_chart_exists_equiv (fderiv ℝ Ψ (PH.symm x))
      (by norm_num : (0 : ℝ) < 1 / 2) (hlow _ hyU)
    have hd : HasFDerivAt PH (e : E →L[ℝ] E) (PH.symm x) := by
      rw [he, hcoe]
      exact (hdiff _ hyU).hasFDerivAt
    have hcd : ContDiffAt ℝ 1 PH (PH.symm x) := by
      rw [hcoe]
      exact hΨ.contDiffAt (hU.mem_nhds hyU)
    exact (PH.contDiffAt_symm hxt hd hcd).contDiffWithinAt
  · intro y hy y' hy'
    have h1 : ‖Ψ y - Ψ y' - A₀ (y - y')‖ ≤ 1 / 2 * ‖y - y'‖ := by
      have := happrox y hy y' hy'
      rwa [he₀, hhalf] at this
    have h2 := hA₀ (y - y')
    have h3 : ‖A₀ (y - y')‖ ≤ ‖Ψ y - Ψ y'‖ + ‖Ψ y - Ψ y' - A₀ (y - y')‖ := by
      calc ‖A₀ (y - y')‖ = ‖(Ψ y - Ψ y') - (Ψ y - Ψ y' - A₀ (y - y'))‖ := by
            rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    linarith
  · intro y hy
    obtain ⟨e, he, hn⟩ := gt836_chart_exists_equiv (fderiv ℝ Ψ y)
      (by norm_num : (0 : ℝ) < 1 / 2) (hlow y hy)
    refine ⟨e, he, ?_, by norm_num at hn; exact hn⟩
    have hyt : Ψ y ∈ PH.target := by rw [htgt]; exact Set.mem_image_of_mem Ψ hy
    have hsy : PH.symm (Ψ y) = y := by
      have := PH.left_inv (x := y) (by rw [hsrc]; exact hy)
      rwa [hcoe] at this
    have hd : HasFDerivAt PH (e : E →L[ℝ] E) (PH.symm (Ψ y)) := by
      rw [hsy, he, hcoe]
      exact (hdiff y hy).hasFDerivAt
    exact (PH.hasFDerivAt_symm hyt hd).fderiv

end PaperFormalization.Internal

end
