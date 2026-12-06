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
public import PaperFormalization.Internal.Section3NeumannFormFacesSlab
public import PaperFormalization.Internal.Section3TraceFibreC1Faces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3 Neumann form: proof of the face step `section3_neumann_form_faces_statement`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- The face step. -/
theorem section3_neumann_form_faces : section3_neumann_form_faces_statement := by
  intro n hn β γ R c₁ c₂ ε hβ hγ hR hc₁ hc₂ hε a Q h hg W hb hl hW g u hgH hsol hP3a hP3b
    ξ hξ r hlegal T Ψ P w Dw ζ hζ hζc hζs ψ hψ
  obtain ⟨κ₁, κ₂, hκ₁, -, hD1⟩ := section3_patch_geometry (n - 1) R c₁ c₂ hR hc₁ hc₂
  obtain ⟨hr0, -, -, hrR0, hball0, -, -, hthick⟩ := hD1 ε h ξ hε hg hξ hlegal
  have hr : 0 < r := hr0
  have hrR : r ≤ R / 2 := hrR0
  have hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R := hball0
  have hsix : ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r := fun t ht => (hthick t ht).1
  have htwo : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2 :=
    fun t ht => (hthick t ht).2
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by exact_mod_cast le_top)
  let Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨P, section3NF_slab_isOpen Q r⟩
  obtain ⟨hwg, hwL2, hDwL2⟩ :=
    section3_neumann_form_h1 hn hR hc₁ hc₂ hε a Q h hg W hW u ξ hξ hlegal Pₒ rfl
  let tr : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t =>
    Section2.boundary_trace n hn W hb hl u
      (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))
  have hEnd := section3NF_fibre_endpoints hn hε hr hR hc₁ hc₂ hg a Q hball
    (fun x => u.val.fst x) (fun x => u.val.snd x) tr hP3b Pₒ rfl hwg hwL2 hDwL2
  have hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R) := fun i =>
    section3NF_continuousOn_of_holderNorm β hβ _ _ (hgH i)
  have hgb : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |g i t| ≤ (section3SupNorm (Metric.ball 0 R) (g i)).toReal := fun i t ht =>
    section3NF_supNorm_toReal _ _ ((section3HolderNorm_lt_top_iff β _ _).1 (hgH i)).1.ne t ht
  have hface : ∀ i : Fin 2, (∫ x, (Section2.boundary_trace n hn W hb hl u x -
        g i (Q (x - a)).fst) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict
            (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
        r ^ (n - 1) * ∫ z' in Metric.ball 0 2, section3NFFaceTerm h g tr Q ξ r ζ i z' ∧
      Integrable (section3NFFaceTerm h g tr Q ξ r ζ i)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 2)) := fun i =>
    section3NF_face_side hε hr hc₁ hc₂ hg a Q hball g _ hgc hgb hζ.continuous hζc hζs ψ hψ
      (Section2.boundary_trace n hn W hb hl u) tr _ i (hP3a i).1 (fun t => rfl)
      (section3C1_memLp_trace_face hn a Q ε R c₁ c₂ hε hc₁ h hg W hb hl hW u i)
  obtain ⟨hf0, hF0⟩ := hface 0
  obtain ⟨hf1, hF1⟩ := hface 1
  have hS := section3NF_slab_side hβ hγ hr hrR hc₂ hκ₁ hg hgH Q hball hsix htwo (ε := ε) hζ1 hζc
    w Dw tr hwL2 hDwL2 hEnd hF0 hF1
  have hpow : r ^ (n - 1) = r ^ (n - 2) * r := by
    rw [← pow_succ]
    congr 1
    omega
  rw [Fin.sum_univ_two, hf0, hf1, hpow]
  calc _ = r ^ (n - 2) * (r * γ⁻¹ *
        ((∫ z' in Metric.ball 0 2, section3NFFaceTerm h g tr Q ξ r ζ 0 z') +
          ∫ z' in Metric.ball 0 2, section3NFFaceTerm h g tr Q ξ r ζ 1 z')) := by ring
    _ = _ := congrArg (r ^ (n - 2) * ·) hS.symm

end PaperFormalization.Internal
