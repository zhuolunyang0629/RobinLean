module

public import PaperFormalization.Internal.TracePositivePartComp
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.TraceContDiffOne
import PaperFormalization.Internal.WeakGradientPositivePart
import PaperFormalization.Internal.WeakGradientBasic

/-!
# The boundary trace commutes with the positive part

C¹ approximations fixing zero converge in both H¹ components by dominated
convergence. Stampacchia's rule identifies the limiting gradient, and continuity
of the trace identifies the boundary limit.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped Topology ENNReal

namespace PaperFormalization.Internal

open scoped ContDiff

/-- A continuous trace characterized on ambient smooth compactly supported
functions commutes with taking the positive part. -/
theorem boundary_trace_max_zero
    {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : PaperFormalization.Geometry.has_lipschitz_boundary Ω)
    (T : ↥(PaperFormalization.Sobolev.h1_subspace Ω) →L[ℝ]
      Lp ℝ 2 ((MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hT : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ u : ↥(PaperFormalization.Sobolev.h1_subspace Ω),
        (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f →
        (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] f)
    (u v : ↥(PaperFormalization.Sobolev.h1_subspace Ω))
    (hv : (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ max ((u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x) 0) :
    (T v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))]
      fun x ↦ max ((T u : EuclideanSpace ℝ (Fin n) → ℝ) x) 0 := by
  classical
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ω
  let σ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))
  apply exists_contDiff_positive_part_approximation.elim
  intro G h
  have hG := h.1
  have hGlim := h.2.1
  have hDlim := h.2.2
  have hw (k : ℕ) := trace_positive_part_exists_comp hΩ_bounded hΩ_lipschitz T
    (fun f hf hc w hw => boundary_trace_ae_eq_of_contDiff_one hΩ_bounded hΩ_lipschitz T hT hf hc w hw)
    u (hG k).1 (hG k).2.1 (hG k).2.2
  choose W hWs hWg hWT using hw
  let V x := if 0 < u.val.fst x then u.val.snd x else 0
  have hV : MemLp V 2 μ :=
    MemLp.indicator (nullMeasurableSet_lt aemeasurable_const
      (Lp.memLp u.val.fst).aestronglyMeasurable.aemeasurable) (Lp.memLp u.val.snd)
  have hvweak : has_weak_gradient_on Ω (fun x => max (u.val.fst x) 0) v.val.snd :=
    (has_weak_gradient_on_congr_ae hv EventuallyEq.rfl).mp v.property
  have hvg : (v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μ] V :=
    ae_eq_of_has_weak_gradient_on hvweak
      (has_weak_gradient_on_max_zero (Lp.memLp u.val.fst) (Lp.memLp u.val.snd) u.property)
  have hscalar : Tendsto (fun k => (W k).val.fst) atTop (𝓝 v.val.fst) :=
    (trace_positive_part_tendsto_lp hWs hv).mpr
      (trace_positive_part_tendsto_values (Lp.memLp u.val.fst) hG hGlim)
  have hDn (k : ℕ) : MemLp (fun x => deriv (G k) (u.val.fst x) • u.val.snd x) 2 μ :=
    (memLp_top_of_bound
      ((hG k).1.continuous_deriv_one.comp_aestronglyMeasurable
        (Lp.memLp u.val.fst).aestronglyMeasurable) 1
      (Eventually.of_forall (fun x => (hG k).2.2 (u.val.fst x)))).smul (Lp.memLp u.val.snd)
  have hvector : Tendsto (fun k =>
      (eLpNorm (fun x => deriv (G k) (u.val.fst x) • u.val.snd x - V x) 2 μ).toReal)
      atTop (𝓝 0) := by
    apply trace_positive_part_tendsto_dominated
      (fun k => ((hDn k).sub hV).aestronglyMeasurable) ((Lp.memLp u.val.snd).norm.const_mul 2)
    · intro k
      apply Eventually.of_forall
      intro x
      have hVnorm : ‖V x‖ ≤ ‖u.val.snd x‖ := by
        dsimp only [V]
        split_ifs
        · exact le_rfl
        · simp only [norm_zero, norm_nonneg]
      calc
        ‖deriv (G k) (u.val.fst x) • u.val.snd x - V x‖ ≤
          ‖deriv (G k) (u.val.fst x) • u.val.snd x‖ + ‖V x‖ := norm_sub_le _ _
        _ ≤ ‖u.val.snd x‖ + ‖u.val.snd x‖ := by
          apply add_le_add _ hVnorm
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right ((hG k).2.2 _) (norm_nonneg _)).trans_eq (one_mul _)
        _ = 2 * ‖u.val.snd x‖ := (two_mul _).symm
    · apply Eventually.of_forall
      intro x
      have h := ((hDlim (u.val.fst x)).smul_const (u.val.snd x)).sub_const (V x)
      by_cases hx : 0 < u.val.fst x
      · simpa only [Pi.sub_apply, V, ite_eq_left hx, one_smul, sub_self] using h
      · simpa only [Pi.sub_apply, V, ite_eq_right hx, zero_smul, sub_self] using h
  have hWlim : Tendsto W atTop (𝓝 v) := trace_positive_part_tendsto_h1 hscalar
    ((trace_positive_part_tendsto_lp hWg hvg).mpr hvector)
  have hpos : MemLp (fun x => max (T u x) 0) 2 σ := (Lp.memLp (T u)).pos_part
  have hboundary : Tendsto (fun k => T (W k)) atTop (𝓝 (hpos.toLp (fun x => max (T u x) 0))) :=
    (trace_positive_part_tendsto_lp hWT hpos.coeFn_toLp).mpr
      (trace_positive_part_tendsto_values (Lp.memLp (T u)) hG hGlim)
  have heq := tendsto_nhds_unique ((T.continuous.tendsto v).comp hWlim) hboundary
  rw [heq]
  exact hpos.coeFn_toLp


end PaperFormalization.Internal

end
