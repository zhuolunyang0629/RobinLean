module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PaperFormalization.Internal.H1Representative
import PaperFormalization.Internal.WeakGradientBasic

/-! # Small Section 2 regularity helpers

Realize finite-measure `W^{1,p}` data as an element of the existing H¹ graph.
-/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev
open scoped ENNReal

namespace PaperFormalization.Internal

/-- On a bounded domain, an Lᵖ weak-gradient pair with `p ≥ 2` determines
an H¹ element with the same scalar and vector representatives. -/
theorem section2_wp_h1_realization : ∀
    (n : ℕ) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞),
    Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))) →
  2 ≤ p →
  ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    has_weak_gradient_on W f g →
    MemLp f p (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) →
    MemLp g p (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) →
    ∃ u : ↥(h1_subspace W),
      (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] f ∧
      (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] g := by
  intro n W p hW hp f g hfg hf hg
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hW.measure_lt_top.ne
  have h2p : (2 : ℝ≥0∞) ≤ p := hp
  have hf2 : MemLp f 2 μ := hf.mono_exponent h2p
  have hg2 : MemLp g 2 μ := hg.mono_exponent h2p
  refine ⟨⟨WithLp.toLp 2 (hf2.toLp f, hg2.toLp g), ?_⟩, ?_, ?_⟩
  · change has_weak_gradient_on W (hf2.toLp f) (hg2.toLp g)
    exact (has_weak_gradient_on_congr_ae hf2.coeFn_toLp hg2.coeFn_toLp).mpr hfg
  · exact hf2.coeFn_toLp
  · exact hg2.coeFn_toLp

end PaperFormalization.Internal

end
