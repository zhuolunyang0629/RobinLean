module

public import PaperFormalization.Frozen.Section2BoundaryTrace
import PaperFormalization.Frozen.Section2BoundaryTraceCharacterization
import PaperFormalization.Internal.TracePositivePart
import PaperFormalization.Internal.TraceConstant
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.WeakGradientPositivePart

/-! # Proof components for shifted positive parts -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped ContDiff

namespace PaperFormalization.Internal
namespace ShiftedPositivePart

/-- Construct the shifted positive part in H¹, including its strict-gradient
formula and without any assumption on the level set. -/
theorem exists_h1_shifted_positive_part_base
    {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hW_bounded : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (u : ↥(Sobolev.h1_subspace W)) (M : ℝ) :
    ∃ w : ↥(Sobolev.h1_subspace W),
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x ↦ max ((u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x - M) 0) ∧
      (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x ↦ if M < (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x then
          (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x else 0) := by
  classical
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))
  obtain ⟨c, hc, hcg⟩ := exists_h1_subspace_const hW_bounded M
  let z : ↥(Sobolev.h1_subspace W) := u - c
  have hzs : (z.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ]
      (fun x ↦ (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x - M) := by
    change ((u.val.fst - c.val.fst : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub u.val.fst c.val.fst, hc] with x hsub hc
    exact hsub.trans (by simp only [Pi.sub_apply, hc])
  have hzg : (z.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μ]
      (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
    change ((u.val.snd - c.val.snd : Lp (EuclideanSpace ℝ (Fin n)) 2 μ) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub u.val.snd c.val.snd, hcg] with x hsub hc
    exact hsub.trans (by simp only [Pi.sub_apply, hc, Pi.zero_apply, sub_zero])
  have hpgrad := has_weak_gradient_on_max_zero
    (Lp.memLp z.val.fst) (Lp.memLp z.val.snd) z.property
  have hpos : MemLp (fun x ↦ max (z.val.fst x) 0) 2 μ :=
    (Lp.memLp z.val.fst).pos_part
  have hgrad : MemLp (fun x ↦ if 0 < z.val.fst x then z.val.snd x else 0) 2 μ :=
    MemLp.indicator (nullMeasurableSet_lt aemeasurable_const
      (Lp.memLp z.val.fst).aestronglyMeasurable.aemeasurable) (Lp.memLp z.val.snd)
  let w : ↥(Sobolev.h1_subspace W) :=
    ⟨WithLp.toLp 2 (hpos.toLp (fun x ↦ max (z.val.fst x) 0),
      hgrad.toLp (fun x ↦ if 0 < z.val.fst x then z.val.snd x else 0)),
      (has_weak_gradient_on_congr_ae hpos.coeFn_toLp hgrad.coeFn_toLp).mpr hpgrad⟩
  have hws : (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ]
      (fun x ↦ max (z.val.fst x) 0) := hpos.coeFn_toLp
  have hwg : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μ]
      (fun x ↦ if 0 < z.val.fst x then z.val.snd x else 0) := hgrad.coeFn_toLp
  have hwscalar : (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ]
      (fun x ↦ max ((u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x - M) 0) := by
    filter_upwards [hws, hzs] with x hx hz
    simpa only [hz] using hx
  have hwgradient : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μ]
      (fun x ↦ if M < (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x then
        (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x else 0) := by
    filter_upwards [hwg, hzs, hzg] with x h₁ h₂ h₃
    have hs : z.val.fst x = (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x - M := h₂
    have hg : z.val.snd x = (u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x := h₃
    by_cases hx : M < (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x
    · have hzpos : 0 < z.val.fst x := by rw [hs]; exact sub_pos.mpr hx
      simp only [ite_eq_left hzpos] at h₁
      simp only [ite_eq_left hx]
      exact h₁.trans hg
    · have hznot : ¬ 0 < z.val.fst x := by rw [hs]; linarith
      simp only [ite_eq_right hznot] at h₁
      simp only [ite_eq_right hx]
      exact h₁
  exact ⟨w, hwscalar, hwgradient⟩

/-- The boundary trace of a shifted positive part is the shifted positive part
of the original boundary trace. -/
theorem boundary_trace_shifted_positive_part
    {n : ℕ} (hn : 2 ≤ n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hW_bounded : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hW_lipschitz : Geometry.has_lipschitz_boundary W)
    (u w : ↥(Sobolev.h1_subspace W)) (M : ℝ)
    (hscalar : (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (fun x ↦ max ((u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x - M) 0)) :
    ((PaperFormalization.Section2.boundary_trace n hn W hW_bounded hW_lipschitz w :
      EuclideanSpace ℝ (Fin n) → ℝ)) =ᵐ[
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
      (fun x ↦ max
        (((PaperFormalization.Section2.boundary_trace n hn W hW_bounded hW_lipschitz u :
          EuclideanSpace ℝ (Fin n) → ℝ) x) - M) 0) := by
  classical
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))
  let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let T := PaperFormalization.Section2.boundary_trace n hn W hW_bounded hW_lipschitz
  obtain ⟨c, hc, hcg⟩ := exists_h1_subspace_const hW_bounded M
  let z : ↥(Sobolev.h1_subspace W) := u - c
  have hT : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ v : ↥(Sobolev.h1_subspace W),
        (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] f →
        (T v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (frontier (W : Set (EuclideanSpace ℝ (Fin n))))] f := by
    have hT_eq : T = PaperFormalization.Section2.boundary_trace n hn W hW_bounded hW_lipschitz := rfl
    exact (PaperFormalization.Section2.boundary_trace_characterization n hn W hW_bounded hW_lipschitz T).mpr hT_eq
  have hTc := boundary_trace_ae_eq_const hW_bounded T hT M c hc
  have hzs : (z.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ]
      (fun x ↦ (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x - M) := by
    change ((u.val.fst - c.val.fst : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub u.val.fst c.val.fst, hc] with x hsub hc
    exact hsub.trans (by simp only [Pi.sub_apply, hc])
  have hTz : T z = T u - T c := map_sub T u c
  have hTshift : (T z : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
      (fun x ↦ (T u : EuclideanSpace ℝ (Fin n) → ℝ) x - M) := by
    filter_upwards [hTc, Lp.coeFn_sub (T u) (T c)] with x hx hsub
    have hpoint := congrArg (fun f : Lp ℝ 2 ν =>
      (f : EuclideanSpace ℝ (Fin n) → ℝ) x) hTz
    calc
      (T z : EuclideanSpace ℝ (Fin n) → ℝ) x =
          ((T u - T c : Lp ℝ 2 ν) : EuclideanSpace ℝ (Fin n) → ℝ) x := hpoint
      _ = (T u : EuclideanSpace ℝ (Fin n) → ℝ) x -
          (T c : EuclideanSpace ℝ (Fin n) → ℝ) x := hsub
      _ = (T u : EuclideanSpace ℝ (Fin n) → ℝ) x - M :=
        congrArg (fun y : ℝ => (T u : EuclideanSpace ℝ (Fin n) → ℝ) x - y) hx
  have hv : (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ]
      (fun x ↦ max (z.val.fst x) 0) := by
    filter_upwards [hscalar, hzs] with x hx hz
    simpa only [hz] using hx
  have htracepos := boundary_trace_max_zero hW_bounded hW_lipschitz T hT z w hv
  filter_upwards [htracepos, hTshift] with x hx hy
  calc
    (T w : EuclideanSpace ℝ (Fin n) → ℝ) x = max ((T z : EuclideanSpace ℝ (Fin n) → ℝ) x) 0 := hx
    _ = max ((T u : EuclideanSpace ℝ (Fin n) → ℝ) x - M) 0 :=
      congrArg (fun t : ℝ => max t 0) hy

end ShiftedPositivePart
end PaperFormalization.Internal

end
