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
public import PaperFormalization.Internal.Section4FibreMeasure
public import PaperFormalization.Internal.Section4TraceFibreCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3 Neumann form (face step): a.e. transfer under the affine rescalings and Fubini on
the base slab. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- A.e. statements on `B_R` transfer to the rescaled ball `B_ρ` under `z ↦ ξ + r z`. -/
theorem section3NF_ae_ball_rescale {d : ℕ} {R r ρ : ℝ} (hr : 0 < r)
    {ξ : EuclideanSpace ℝ (Fin d)} (hball : Metric.ball ξ (ρ * r) ⊆ Metric.ball 0 R)
    {p : EuclideanSpace ℝ (Fin d) → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R), p t) :
    ∀ᵐ z ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ), p (ξ + r • z) := by
  rw [ae_restrict_iff' measurableSet_ball] at hp ⊢
  have hq : QuasiMeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) => ξ + r • z)
      volume volume :=
    (measurePreserving_add_left volume ξ).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hr.ne')
  filter_upwards [hq.ae hp] with z hz hzρ
  apply hz
  apply hball
  rw [mem_ball_zero_iff] at hzρ
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr]
  nlinarith

/-- A.e. statements on `(-r, r)` transfer to `(-ε, ε)` under `s ↦ (r/ε) s`. -/
theorem section3NF_ae_Ioo_rescale {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) {p : ℝ → Prop}
    (hp : ∀ᵐ σ ∂volume.restrict (Ioo (-r) r), p σ) :
    ∀ᵐ s ∂volume.restrict (Ioo (-ε) ε), p ((r / ε) * s) := by
  rw [ae_restrict_iff' measurableSet_Ioo] at hp ⊢
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (div_pos hr hε).ne'
  filter_upwards [hq.ae hp] with s hs hsI
  apply hs
  have hc : 0 < r / ε := div_pos hr hε
  obtain ⟨h1, h2⟩ := hsI
  constructor
  · show -r < (r / ε) * s
    have : (r / ε) * (-ε) < (r / ε) * s := mul_lt_mul_of_pos_left h1 hc
    rwa [mul_neg, div_mul_cancel₀ r hε.ne'] at this
  · show (r / ε) * s < r
    have : (r / ε) * s < (r / ε) * ε := mul_lt_mul_of_pos_left h2 hc
    rwa [div_mul_cancel₀ r hε.ne'] at this

/-- Fubini on the base slab via the orthonormal chart. -/
theorem section3NF_slab_fubini {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (r : ℝ) (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (hG : Integrable G (volume.restrict {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r})) :
    (∫ z in {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r}, G z) =
        ∫ z' in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 2,
          ∫ s in Ioo (-r) r, G (Q.symm (WithLp.toLp 2 (z', s))) ∧
      ∀ᵐ z' ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 2),
        Integrable (fun s => G (Q.symm (WithLp.toLp 2 (z', s))))
          (volume.restrict (Ioo (-r) r)) := by
  have hchart := section4_fibreChart_measurePreserving Q 2 r
  have hme : MeasurableEmbedding
      (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ => Q.symm (WithLp.toLp 2 p)) :=
    (fibreCoordinateEquiv Q).symm.measurableEmbedding
  have hGc := (hchart.integrable_comp_emb hme).2 hG
  refine ⟨?_, hGc.prod_right_ae⟩
  rw [← hchart.integral_comp hme]
  exact integral_prod _ hGc

end PaperFormalization.Internal
