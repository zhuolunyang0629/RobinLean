module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # V02 conormal chart: Hölder-norm, supremum and linear-equivalence helpers -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {C β : ℝ≥0} {f : X → Y}
    (hf : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ (β : ℝ)) : HolderWith C β f := by
  intro x y
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (hf x y)

theorem gt836_chart_eHolderNorm_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {β : ℝ≥0} {S : Set X} {f : X → Y} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ K * dist x y ^ (β : ℝ)) :
    eHolderNorm β (fun x : S => f x) ≤ ENNReal.ofReal K := by
  have hw : HolderWith K.toNNReal β (fun x : S => f x) :=
    gt836_chart_holderWith_of_dist_le fun x y => by
      rw [Real.coe_toNNReal K hK, Subtype.dist_eq]
      exact h x x.2 y y.2
  exact hw.eHolderNorm_le

theorem gt836_chart_dist_le_of_eHolderNorm_le {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {β : ℝ≥0} {S : Set X} {f : X → Y} {K : ℝ} (hK : 0 ≤ K)
    (h : eHolderNorm β (fun x : S => f x) ≤ ENNReal.ofReal K) :
    ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ K * dist x y ^ (β : ℝ) := by
  intro x hx y hy
  have hfin : eHolderNorm β (fun x : S => f x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hmem : MemHolder β (fun x : S => f x) := eHolderNorm_ne_top.mp hfin
  have hK' : (nnHolderNorm β (fun x : S => f x) : ℝ) ≤ K := by
    have h1 := coe_nnHolderNorm_le_eHolderNorm.trans h
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal hK] at h2
  have hd := hmem.holderWith.dist_le ⟨x, hx⟩ ⟨y, hy⟩
  rw [Subtype.dist_eq] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg dist_nonneg _))

theorem gt836_chart_le_of_iSup_le {X : Type*} {S : Set X} {g : X → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : (⨆ x : S, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal K) : ∀ x ∈ S, g x ≤ K := by
  intro x hx
  have h1 : ENNReal.ofReal (g x) ≤ ENNReal.ofReal K :=
    le_trans (le_iSup (fun x : S => ENNReal.ofReal (g x)) ⟨x, hx⟩) h
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp h1

theorem gt836_chart_iSup_le {X : Type*} {S : Set X} {g : X → ℝ} {K : ℝ}
    (h : ∀ x ∈ S, g x ≤ K) : (⨆ x : S, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal K :=
  iSup_le fun x => ENNReal.ofReal_le_ofReal (h x x.2)

theorem gt836_chart_exists_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * ‖v‖ ≤ ‖A v‖) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ c⁻¹ := by
  have hinj : Function.Injective (A : E →ₗ[ℝ] E) := by
    intro a b hab
    have h0 : A (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have h := hA (a - b)
    rw [h0, norm_zero] at h
    have h' : ‖a - b‖ ≤ 0 := le_of_mul_le_mul_left (h.trans_eq (mul_zero c).symm) hc
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h')
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (A : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = A := by
    ext v
    rfl
  refine ⟨e, he, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun v => ?_
  have h1 := hA (e.symm v)
  have h2 : A (e.symm v) = v := by
    rw [← he]
    exact e.apply_symm_apply v
  rw [h2] at h1
  rw [ContinuousLinearEquiv.coe_coe]
  calc ‖e.symm v‖ = c⁻¹ * (c * ‖e.symm v‖) := by field_simp
    _ ≤ c⁻¹ * ‖v‖ := by gcongr

theorem gt836_chart_symm_sub_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₁ e₂ : E ≃L[ℝ] E) :
    ‖(e₁.symm : E →L[ℝ] E) - (e₂.symm : E →L[ℝ] E)‖ ≤
      ‖(e₁.symm : E →L[ℝ] E)‖ * ‖(e₂ : E →L[ℝ] E) - (e₁ : E →L[ℝ] E)‖ *
        ‖(e₂.symm : E →L[ℝ] E)‖ := by
  have hid : (e₁.symm : E →L[ℝ] E) - (e₂.symm : E →L[ℝ] E) =
      (e₁.symm : E →L[ℝ] E) ∘L (((e₂ : E →L[ℝ] E) - (e₁ : E →L[ℝ] E)) ∘L
        (e₂.symm : E →L[ℝ] E)) := by
    ext v
    simp
  rw [hid]
  calc _ ≤ ‖(e₁.symm : E →L[ℝ] E)‖ * ‖((e₂ : E →L[ℝ] E) - (e₁ : E →L[ℝ] E)) ∘L
        (e₂.symm : E →L[ℝ] E)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _

end PaperFormalization.Internal

end
