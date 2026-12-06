module

public import PaperFormalization.Internal.Section2RegHelpersTraceContraction
public import PaperFormalization.Internal.Section2RegTraceRepresentativeApprox
import PaperFormalization.Internal.Section2AdequacyHelpers
import PaperFormalization.Internal.LipschitzBoundaryMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators Topology
namespace PaperFormalization.Internal
local notation "E" => (fun n : ℕ => EuclideanSpace ℝ (Fin n))
local notation "O" => (fun n : ℕ => TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))

private theorem section2_trace_map_sub_ae {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {σ : Measure α}
    (T : H →L[ℝ] Lp ℝ 2 σ) (u w : H) :
    (T (u - w) : α → ℝ) =ᵐ[σ] (fun x => T u x - T w x) := by
  rw [map_sub]
  exact Lp.coeFn_sub (T u) (T w)

private theorem section2_trace_map_sub_repr_ae {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {σ : Measure α}
    (T : H →L[ℝ] Lp ℝ 2 σ) (u w : H) {f : α → ℝ}
    (hf : (T w : α → ℝ) =ᵐ[σ] f) :
    (T (u - w) : α → ℝ) =ᵐ[σ] (fun x => T u x - f x) := by
  filter_upwards [section2_trace_map_sub_ae T u w, hf] with x hx hxf
  exact hx.trans (congrArg (fun r : ℝ => T u x - r) hxf)

/-- The bounded Lipschitz trace agrees with every representative continuous on the closure. -/
theorem section2_trace_continuous_representative : ∀
    (n : ℕ) (hn : 2 ≤ n) (W : O n)
    (hb : Bornology.IsBounded (W : Set (E n))) (hL : Geometry.has_lipschitz_boundary W)
    (u : ↥(Sobolev.h1_subspace W)) (v : E n → ℝ),
  ContinuousOn v (closure (W : Set (E n))) →
  v =ᵐ[volume.restrict (W : Set (E n))] (u.val.fst : E n → ℝ) →
  (Section2.boundary_trace n hn W hb hL u : E n → ℝ) =ᵐ[
    (Measure.euclideanHausdorffMeasure (n - 1)).restrict (frontier (W : Set (E n)))] v := by
  intro n hn W hb hL u v hv hvu
  let μ := volume.restrict (W : Set (E n))
  let σ : Measure (E n) := (Measure.euclideanHausdorffMeasure (n - 1)).restrict
    (frontier (W : Set (E n)))
  let T : ↥(Sobolev.h1_subspace W) →L[ℝ] Lp ℝ 2 σ :=
    Section2.boundary_trace n hn W hb hL
  change (T u : E n → ℝ) =ᵐ[σ] v
  have hvσ : AEStronglyMeasurable v σ :=
    (memLp_frontier_of_continuousOn hb hL (hv.mono frontier_subset_closure) 2).aestronglyMeasurable
  have hzero : eLpNorm (fun x => T u x - v x) ∞ σ = 0 := by
    apply le_antisymm ?_ (by positivity)
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨f, hf, hfc, happ⟩ := section2_trace_uniform_smooth_approximation
      hb.isCompact_closure v hv (half_pos hεR)
    obtain ⟨w, hws, _⟩ := Section2Adequacy.test_in_h1 W hf hfc
    have hTf : (T w : E n → ℝ) =ᵐ[σ] f :=
      Section2Adequacy.boundary_trace_has_characterization n hn W hb hL f hf hfc w hws
    have hscalar : ((u - w).val.fst : E n → ℝ) =ᵐ[μ] (fun x => v x - f x) := by
      change ((u.val.fst - w.val.fst : Lp ℝ 2 μ) : E n → ℝ) =ᵐ[μ] _
      filter_upwards [Lp.coeFn_sub u.val.fst w.val.fst, hvu, hws] with x hx hxv hxf
      rw [hx]
      change u.val.fst x - w.val.fst x = v x - f x
      rw [← hxv, hxf]
    have hres : (T (u - w) : E n → ℝ) =ᵐ[σ] (fun x => T u x - f x) :=
      section2_trace_map_sub_repr_ae T u w hTf
    have hinterior : eLpNorm (u - w).val.fst ∞ μ ≤ ENNReal.ofReal ((ε : ℝ) / 2) := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (u - w).val.fst)]
      apply eLpNormEssSup_le_of_ae_bound
      filter_upwards [hscalar, ae_restrict_mem W.isOpen.measurableSet] with x hx hxW
      rw [hx]
      change ‖v x - f x‖ ≤ (ε : ℝ) / 2
      rw [norm_sub_rev]
      exact happ x (subset_closure hxW)
    have hboundary : eLpNorm (fun x => T u x - f x) ∞ σ ≤
        ENNReal.ofReal ((ε : ℝ) / 2) := by
      calc
        _ = eLpNorm (T (u - w)) ∞ σ := (eLpNorm_congr_ae hres).symm
        _ ≤ _ := (section2_trace_linf_contraction n hn W hb hL (u - w)).trans hinterior
    have herror : eLpNorm (fun x => f x - v x) ∞ σ ≤
        ENNReal.ofReal ((ε : ℝ) / 2) := by
      change eLpNorm (f - v) ∞ σ ≤ ENNReal.ofReal ((ε : ℝ) / 2)
      rw [eLpNorm_exponent_top (hf.continuous.aestronglyMeasurable.sub hvσ)]
      apply eLpNormEssSup_le_of_ae_bound
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
      exact happ x (frontier_subset_closure hx)
    have hadd : (fun x => T u x - v x) =
        (fun x => T u x - f x) + (fun x => f x - v x) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [hadd]
    calc
      _ ≤ eLpNorm (fun x => T u x - f x) ∞ σ +
          eLpNorm (fun x => f x - v x) ∞ σ := eLpNorm_add_le (by simp)
      _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) :=
        add_le_add hboundary herror
      _ = 0 + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        simp only [add_halves, ENNReal.ofReal_coe_nnreal, zero_add]
  have h := (eLpNorm_eq_zero_iff (by simp : (∞ : ℝ≥0∞) ≠ 0)).mp hzero
  filter_upwards [h] with x hx
  exact sub_eq_zero.mp hx

end PaperFormalization.Internal

end
