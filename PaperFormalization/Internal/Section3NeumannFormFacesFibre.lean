module

public import PaperFormalization.Internal.Section3NeumannFormIdentity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import PaperFormalization.Internal.Section3NeumannFormFacesIBP
public import PaperFormalization.Internal.Section3NeumannFormFacesMeas
public import PaperFormalization.Internal.Section3NeumannFormFacesFace
public import PaperFormalization.Internal.Section3NeumannFormFacesDensity
public import PaperFormalization.Internal.Section4FibreAbsoluteContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3 Neumann form, face step: fibre representatives with trace endpoints (from the fibre-endpoint statement) and
the per-fibre identity. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- Fibre representatives of `w = u ∘ Ψ` take the trace values at `±r` (from the fibre-endpoint statement by rescaling). -/
theorem section3NF_fibre_endpoints (hn : 2 ≤ n) {R c₁ c₂ ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (f0 : Section4FlatteningE n → ℝ) (f1 : Section4FlatteningE n → Section4FlatteningE n)
    (τ : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (hP3b : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) R),
      ∀ w : ℝ → ℝ,
        w =ᵐ[volume.restrict (Ioo (-ε) ε)]
          (fun z => f0 (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 (t, z))))) →
        ContinuousOn w (Icc (-ε) ε) →
        (∀ z₁ ∈ Icc (-ε) ε, ∀ z₂ ∈ Icc (-ε) ε, w z₂ - w z₁ = ∫ z in z₁..z₂,
          (Q (ContinuousLinearMap.adjoint (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q)
            (Q.symm (WithLp.toLp 2 (t, z))))
            (f1 (section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 (t, z))))))).snd) →
        w ε = τ 0 t ∧ w (-ε) = τ 1 t)
    (Pₒ : TopologicalSpace.Opens (Section4FlatteningE n))
    (hPₒ : (Pₒ : Set (Section4FlatteningE n)) = section3LocalChartSlab Q r 2)
    (hwg : Sobolev.has_weak_gradient_on Pₒ (fun z => f0 (section3LocalChartMap ε h a Q ξ r z))
      (fun z => ContinuousLinearMap.adjoint (fderiv ℝ (section3LocalChartMap ε h a Q ξ r) z)
        (f1 (section3LocalChartMap ε h a Q ξ r z))))
    (hwL2 : MemLp (fun z => f0 (section3LocalChartMap ε h a Q ξ r z)) 2
      (volume.restrict (section3LocalChartSlab Q r 2)))
    (hDwL2 : MemLp (fun z => ContinuousLinearMap.adjoint
        (fderiv ℝ (section3LocalChartMap ε h a Q ξ r) z)
        (f1 (section3LocalChartMap ε h a Q ξ r z))) 2
      (volume.restrict (section3LocalChartSlab Q r 2))) :
    ∀ᵐ z' ∂volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) 2),
      ∃ w : ℝ → ℝ,
        w =ᵐ[volume.restrict (Ioo (-r) r)]
          (fun s => f0 (section3LocalChartMap ε h a Q ξ r (Q.symm (WithLp.toLp 2 (z', s))))) ∧
        ContinuousOn w (Icc (-r) r) ∧
        (∀ z₁ ∈ Icc (-r) r, ∀ z₂ ∈ Icc (-r) r, w z₂ - w z₁ = ∫ s in z₁..z₂,
          (Q (ContinuousLinearMap.adjoint (fderiv ℝ (section3LocalChartMap ε h a Q ξ r)
            (Q.symm (WithLp.toLp 2 (z', s))))
            (f1 (section3LocalChartMap ε h a Q ξ r (Q.symm (WithLp.toLp 2 (z', s))))))).snd) ∧
        w r = τ 0 (ξ + r • z') ∧ w (-r) = τ 1 (ξ + r • z') := by
  have hACL := ae_continuous_fibre_representative_of_memLp Q two_pos hr _ _ hwL2 hDwL2 Pₒ hPₒ hwg
  have hP := section3NF_ae_ball_rescale (ρ := 2) hr hball hP3b
  filter_upwards [hACL, hP, ae_restrict_mem measurableSet_ball] with z' hz' hb hz'2
  obtain ⟨w, hwae, hwc, hwftc, -, -⟩ := hz'.2
  refine ⟨w, hwae, hwc, hwftc, ?_⟩
  have hrε : 0 < r / ε := div_pos hr hε
  have hεr : (r / ε) * ε = r := div_mul_cancel₀ r hε.ne'
  have hone : (r / ε) * (ε / r) = 1 := by field_simp
  have hmaps : ∀ s ∈ Icc (-ε) ε, (r / ε) * s ∈ Icc (-r) r := by
    intro s hs
    constructor
    · have := mul_le_mul_of_nonneg_left hs.1 hrε.le
      rwa [mul_neg, hεr] at this
    · have := mul_le_mul_of_nonneg_left hs.2 hrε.le
      rwa [hεr] at this
  have hTs : ∀ s : ℝ, section3LocalChartT Q ξ r ε (Q.symm (WithLp.toLp 2 (z', (r / ε) * s))) =
      Q.symm (WithLp.toLp 2 (ξ + r • z', s)) := by
    intro s
    simp only [section3LocalChartT, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst,
      WithLp.toLp_snd]
    rw [← mul_assoc, mul_comm (ε / r) (r / ε), hone, one_mul]
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({ε} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton ε)
  have key := hb (fun s => w ((r / ε) * s)) ?_ ?_ ?_
  · rw [hεr, mul_neg, hεr] at key
    exact key
  · have h1 := section3NF_ae_Ioo_rescale (p := fun σ => w σ =
      f0 (section3LocalChartMap ε h a Q ξ r (Q.symm (WithLp.toLp 2 (z', σ))))) hr hε hwae
    filter_upwards [h1] with s hs
    rw [hs]
    exact congrArg f0 (congrArg (section4FlatteningMap ε (h 0) (h 1) a Q) (hTs s))
  · exact hwc.comp (continuous_const.mul continuous_id).continuousOn hmaps
  · intro s₁ hs₁ s₂ hs₂
    rw [hwftc _ (hmaps s₁ hs₁) _ (hmaps s₂ hs₂),
      ← intervalIntegral.smul_integral_comp_mul_left, smul_eq_mul,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hne] with x hx hxI
    have hxε : x ∈ Ioo (-ε) ε := by
      rw [mem_singleton_iff] at hx
      rcases mem_uIoc.1 hxI with h' | h'
      · exact ⟨by linarith [hs₁.1], lt_of_le_of_ne (h'.2.trans hs₂.2) hx⟩
      · exact ⟨by linarith [hs₂.1], lt_of_le_of_ne (h'.2.trans hs₁.2) hx⟩
    have hzs : Q.symm (WithLp.toLp 2 (z', (r / ε) * x)) ∈ section3LocalChartSlab Q r 2 := by
      refine ⟨?_, ?_⟩
      · simpa using mem_ball_zero_iff.1 hz'2
      · simp only [LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_snd]
        rw [abs_lt]
        constructor
        · have := mul_lt_mul_of_pos_left hxε.1 hrε
          rwa [mul_neg, hεr] at this
        · have := mul_lt_mul_of_pos_left hxε.2 hrε
          rwa [hεr] at this
    rw [section3NF_vertical_chain hn hε hr hR hc₁ hc₂ hg a Q hball f1 hzs, hTs x, ← mul_assoc,
      hone, one_mul]

theorem section3NF_fibre_path_continuous
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (z' : Section4FlatteningE (n - 1)) :
    Continuous (fun s : ℝ => Q.symm (WithLp.toLp 2 (z', s))) :=
  Q.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
    (continuous_const.prodMk continuous_id))

/-- Per-fibre identity: the vertical integral of the slab density is `r γ⁻¹ Σᵢ` face terms. -/
theorem section3NF_fibre_identity {γ r : ℝ} (hr : 0 < r)
    (h g τ : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) {ζ : Section4FlatteningE n → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (w : Section4FlatteningE n → ℝ) (Dw : Section4FlatteningE n → Section4FlatteningE n)
    (z' : Section4FlatteningE (n - 1)) (W : ℝ → ℝ)
    (hWae : W =ᵐ[volume.restrict (Ioo (-r) r)] fun s => w (Q.symm (WithLp.toLp 2 (z', s))))
    (hWc : ContinuousOn W (Icc (-r) r))
    (hWftc : ∀ z₁ ∈ Icc (-r) r, ∀ z₂ ∈ Icc (-r) r,
      W z₂ - W z₁ = ∫ s in z₁..z₂, (Q (Dw (Q.symm (WithLp.toLp 2 (z', s))))).snd)
    (hW0 : W r = τ 0 (ξ + r • z')) (hW1 : W (-r) = τ 1 (ξ + r • z'))
    (hdw : IntegrableOn (fun s => (Q (Dw (Q.symm (WithLp.toLp 2 (z', s))))).snd) (Ioo (-r) r)) :
    (∫ s in Ioo (-r) r,
        section3NFFaceDensity γ h g Q ξ r ζ w Dw (Q.symm (WithLp.toLp 2 (z', s)))) =
      r * γ⁻¹ * ∑ i : Fin 2, section3NFFaceTerm h g τ Q ξ r ζ i z' := by
  have hpath := section3NF_fibre_path_continuous Q z'
  have hζ' : Continuous (fun s => (fderiv ℝ ζ (Q.symm (WithLp.toLp 2 (z', s))))
      (section3NFVert Q)) :=
    ((hζ.continuous_fderiv one_ne_zero).comp hpath).clm_apply continuous_const
  simp_rw [section3NFFaceDensity_fibre γ hr.ne' h g Q ξ ζ w Dw z']
  refine (section3NF_fibre_ibp hr (H0 := g 0 (ξ + r • z')) (H1 := g 1 (ξ + r • z'))
    (ζf := fun s => ζ (Q.symm (WithLp.toLp 2 (z', s))))
    (ζf' := fun s => (fderiv ℝ ζ (Q.symm (WithLp.toLp 2 (z', s)))) (section3NFVert Q))
    (fw := fun s => w (Q.symm (WithLp.toLp 2 (z', s))))
    (dw := fun s => (Q (Dw (Q.symm (WithLp.toLp 2 (z', s))))).snd)
    (fun s => section3NF_fibre_hasDerivAt Q hζ z' s) hζ' hdw hWc hWftc hWae).trans ?_
  simp only [Fin.sum_univ_two, section3NFFaceTerm, hW0, hW1, Fin.isValue, ↓reduceIte,
    one_ne_zero]
  ring

end PaperFormalization.Internal
