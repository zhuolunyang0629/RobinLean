module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! Translation and Tonelli control the integrated gradient along segments. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

theorem integral_segment_gradient_le
{d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (_hA : MeasurableSet A)
    (a : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hgcont : Continuous g)
    (hglp : MemLp g 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))))
    (hseg : ∀ x ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x + t • a ∈ (W : Set (EuclideanSpace ℝ (Fin d)))) :
    IntegrableOn (fun x => ∫ t in (0 : ℝ)..1, ‖g (x + t • a)‖ ^ 2) A volume ∧
    (∫ x in A, ∫ t in (0 : ℝ)..1, ‖g (x + t • a)‖ ^ 2 ∂volume) ≤
      ∫ x in (W : Set (EuclideanSpace ℝ (Fin d))), ‖g x‖ ^ 2 ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let μA : Measure E := volume.restrict A
  let μt : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let B : ℝ≥0∞ := ∫⁻ x in (W : Set E), ‖g x‖ₑ ^ (2 : ℝ) ∂volume
  let J : ℝ := ∫ x in (W : Set E), ‖g x‖ ^ 2 ∂volume
  let G : E × ℝ → ℝ := fun z => ‖g (z.1 + z.2 • a)‖ ^ 2
  let k : E × ℝ → ℝ≥0∞ := fun z => ‖g (z.1 + z.2 • a)‖ₑ ^ (2 : ℝ)
  have hJint : Integrable (fun x : E => ‖g x‖ ^ 2) (volume.restrict (W : Set E)) :=
    hglp.integrable_norm_pow two_ne_zero
  have hBfin : B < (⊤ : ℝ≥0∞) := by
    dsimp [B]
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hglp.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofNat] using h
  have hkmeas : Measurable k := by
    dsimp [k]
    have hline : Measurable (fun z : E × ℝ => z.1 + z.2 • a) := by fun_prop
    exact ((hgcont.measurable.comp hline).enorm).pow_const (2 : ℝ)
  have hbound (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      ∫⁻ x in A, ‖g (x + t • a)‖ₑ ^ (2 : ℝ) ∂volume ≤ B := by
    let T : E → E := fun x => x + t • a
    have hT : MeasurePreserving T volume volume := measurePreserving_add_right volume (t • a)
    have hTe : MeasurableEmbedding T := (MeasurableEquiv.addRight (t • a)).measurableEmbedding
    have hsub : A ⊆ T ⁻¹' (W : Set E) := by
      intro x hx
      exact hseg x hx t ⟨le_of_lt ht.1, ht.2⟩
    calc
      _ ≤ ∫⁻ x in T ⁻¹' (W : Set E), ‖g (x + t • a)‖ₑ ^ (2 : ℝ) ∂volume := by
        apply lintegral_mono' (Measure.restrict_mono hsub le_rfl)
        intro x
        rfl
      _ = B := by
        simpa [B, T] using
          (hT.setLIntegral_comp_preimage_emb hTe
            (fun y : E => ‖g y‖ₑ ^ (2 : ℝ)) (W : Set E))
  have hprod_bound : ∫⁻ z, k z ∂(μA.prod μt) ≤ B := by
    calc
      _ = ∫⁻ x, ∫⁻ t, k (x, t) ∂μt ∂μA :=
        (lintegral_lintegral (f := fun x t => k (x, t)) hkmeas.aemeasurable).symm
      _ = ∫⁻ t, ∫⁻ x, k (x, t) ∂μA ∂μt :=
        lintegral_lintegral_swap (f := fun x t => k (x, t)) hkmeas.aemeasurable
      _ ≤ ∫⁻ t, B ∂μt := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hbound t ht
      _ = B := by simp [μt, B]
  have hprod_fin : ∫⁻ z, k z ∂(μA.prod μt) < (⊤ : ℝ≥0∞) := hprod_bound.trans_lt hBfin
  have hkmeas' : AEMeasurable k (μA.prod μt) := hkmeas.aemeasurable
  have hKint : Integrable (fun z : E × ℝ => (k z).toReal) (μA.prod μt) :=
    integrable_toReal_of_lintegral_ne_top hkmeas' hprod_fin.ne
  have hGint : Integrable G (μA.prod μt) := by
    convert hKint using 1
    funext z
    dsimp [G, k]
    rw [← ENNReal.toReal_rpow]
    simp
  have hFint : Integrable (fun x : E => ∫ t, G (x, t) ∂μt) μA := hGint.integral_prod_left
  have hF (x : E) :
      (∫ t in (0 : ℝ)..1, ‖g (x + t • a)‖ ^ 2) = ∫ t, G (x, t) ∂μt := by
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  have hpointwise (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      ∫ x, G (x, t) ∂μA ≤ J := by
    let T : E → E := fun x => x + t • a
    let r : E → ℝ := fun y => ‖g y‖ ^ 2
    have hT : MeasurePreserving T volume volume := measurePreserving_add_right volume (t • a)
    have hTe : MeasurableEmbedding T := (MeasurableEquiv.addRight (t • a)).measurableEmbedding
    have hsub : A ⊆ T ⁻¹' (W : Set E) := by
      intro x hx
      exact hseg x hx t ⟨le_of_lt ht.1, ht.2⟩
    have hpreint : IntegrableOn (r ∘ T) (T ⁻¹' (W : Set E)) volume := by
      apply (hT.integrableOn_comp_preimage hTe).mpr
      exact hJint
    calc
      _ = ∫ x in A, (r ∘ T) x ∂volume := rfl
      _ ≤ ∫ x in T ⁻¹' (W : Set E), (r ∘ T) x ∂volume :=
        setIntegral_mono_set hpreint
          (Filter.Eventually.of_forall fun x => sq_nonneg ‖g (T x)‖)
          (Filter.Eventually.of_forall fun x hx => hsub hx)
      _ = J := by
        simpa [J, T, r] using
          (hT.setIntegral_preimage_emb hTe r (W : Set E))
  have houter : Integrable (fun t : ℝ => ∫ x, G (x, t) ∂μA) μt := hGint.integral_prod_right
  have houter_bound : (∫ t, ∫ x, G (x, t) ∂μA ∂μt) ≤ J := by
    calc
      _ ≤ ∫ t, (fun _ : ℝ => J) t ∂μt :=
        integral_mono_ae houter (integrable_const J) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hpointwise t ht)
      _ = J := by simp [μt]
  refine ⟨?_, ?_⟩
  · change Integrable (fun x : E => ∫ t in (0 : ℝ)..1, ‖g (x + t • a)‖ ^ 2 ∂volume) μA
    exact hFint.congr (Filter.Eventually.of_forall fun x => (hF x).symm)
  · calc
      _ = ∫ x, ∫ t, G (x, t) ∂μt ∂μA := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => hF x
      _ = ∫ t, ∫ x, G (x, t) ∂μA ∂μt := integral_integral_swap hGint
      _ ≤ J := houter_bound

end PaperFormalization.Internal

end
