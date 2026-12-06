module

public import PaperFormalization.Frozen.Section5H10
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import PaperFormalization.Internal.SmoothH1Realization
import PaperFormalization.Internal.SmoothH1Norm
import PaperFormalization.Internal.TracePositivePartBasic
import PaperFormalization.Internal.L2CompContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth contractions on the frozen zero-boundary Sobolev closure -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- Smooth contractions fixing zero act on the actual H¹₀ closure. -/
theorem section5_linfty_h10_smooth_comp
    (d : ℕ) (B : O d) (u : ↥(Sobolev.h1_subspace B))
    (hu : section5_mem_h10 B u) (Φ : ℝ → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (hzero : Φ 0 = 0)
    (hbound : ∀ r, ‖deriv Φ r‖ ≤ 1) :
    ∃ v : ↥(Sobolev.h1_subspace B), section5_mem_h10 B v ∧
      (v.val.fst : E d → ℝ) =ᵐ[volume.restrict (B : Set (E d))]
        (fun x => Φ (u.val.fst x)) ∧
      (v.val.snd : E d → E d) =ᵐ[volume.restrict (B : Set (E d))]
        (fun x => deriv Φ (u.val.fst x) • u.val.snd x) := by
  classical
  let m := volume.restrict (B : Set (E d))
  let H := ↥(Sobolev.h1_subspace B)
  let S : Set H := {z | ∃ f : E d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ (B : Set (E d)) ∧ f =ᵐ[m] z.val.fst}
  have hseq : ∃ z : ℕ → H, (∀ j, z j ∈ S) ∧ Tendsto z atTop (𝓝 u) :=
    mem_closure_iff_seq_limit.mp hu
  exact hseq.elim fun z hz => by
    choose f hf using hz.1
    have hP : Tendsto (fun j => (z j).val.fst) atTop (𝓝 u.val.fst) :=
      ((WithLp.continuous_fst 2 _ _).tendsto u.val).comp
        ((continuous_subtype_val.tendsto u).comp hz.2)
    have hD : Tendsto (fun j => (z j).val.snd) atTop (𝓝 u.val.snd) :=
      ((WithLp.continuous_snd 2 _ _).tendsto u.val).comp
        ((continuous_subtype_val.tendsto u).comp hz.2)
    have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by simp)
    have hLip : LipschitzWith 1 Φ :=
      lipschitzWith_of_nnnorm_deriv_le hΦ1.differentiable_one
        (fun r => by exact_mod_cast hbound r)
    have hscalar := hLip.comp_memLp hzero (Lp.memLp u.val.fst)
    have hvector : MemLp (fun x => deriv Φ (u.val.fst x) • u.val.snd x) 2 m :=
      (memLp_top_of_bound
        (hΦ1.continuous_deriv_one.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
        1 (.of_forall fun x => hbound (u.val.fst x))).smul (Lp.memLp u.val.snd)
    have hlims := tendsto_l2_comp_contDiff_one (fun j => Lp.memLp (z j).val.fst)
      (fun j => Lp.memLp (z j).val.snd) (Lp.memLp u.val.fst) (Lp.memLp u.val.snd)
      ((trace_positive_part_tendsto_lp (fun _ => EventuallyEq.rfl) EventuallyEq.rfl).mp hP)
      ((trace_positive_part_tendsto_lp (fun _ => EventuallyEq.rfl) EventuallyEq.rfl).mp hD)
      hΦ1 hbound
    let p := WithLp.toLp 2 (hscalar.toLp (Φ ∘ u.val.fst),
      hvector.toLp (fun x => deriv Φ (u.val.fst x) • u.val.snd x))
    exact (exists_linearMap_testFunction_h1_subspace B).elim fun e he => by
      let ψ (j : ℕ) : TestFunction (⊤ : O d) ℝ ⊤ :=
        ⟨Φ ∘ f j, hΦ.comp (hf j).1, (hf j).2.1.comp_left hzero, by simp⟩
      let w : ℕ → H := fun j => e (ψ j)
      have hwP (j : ℕ) : ((w j).val.fst : E d → ℝ) =ᵐ[m]
          (fun x => Φ ((z j).val.fst x)) := by
        filter_upwards [(he.1 (ψ j)).1, (hf j).2.2.2] with x hx hz
        simpa only [ψ, TestFunction.coe_mk, Function.comp_apply, hz, w] using hx
      have hg (j : ℕ) (x : E d) : gradient (Φ ∘ f j) x =
          deriv Φ (f j x) • gradient (f j) x := by
        apply (InnerProductSpace.toDual ℝ (E d)).injective
        rw [map_smul, toDual_gradient, toDual_gradient]
        exact (hΦ1.differentiable_one (f j x)).hasDerivAt.comp_hasFDerivAt x
          ((hf j).1.differentiable (by simp) x).hasFDerivAt |>.fderiv
      have hwD (j : ℕ) : ((w j).val.snd : E d → E d) =ᵐ[m]
          (fun x => deriv Φ ((z j).val.fst x) • (z j).val.snd x) := by
        have hzgrad := ae_eq_gradient_of_h1_representative_of_contDiff (z j)
          ((hf j).1.of_le (by simp)) (hf j).2.2.2.symm
        filter_upwards [(he.1 (ψ j)).2, (hf j).2.2.2, hzgrad] with x hx hz hgz
        rw [hx, ← hz, hgz]
        exact hg j x
      have hwlim : Tendsto (fun j => (w j).val) atTop (𝓝 p) := by
        have hs : Tendsto (fun j => (w j).val.fst) atTop (𝓝 p.fst) :=
          (trace_positive_part_tendsto_lp hwP hscalar.coeFn_toLp).mpr hlims.1
        have hd : Tendsto (fun j => (w j).val.snd) atTop (𝓝 p.snd) :=
          (trace_positive_part_tendsto_lp hwD hvector.coeFn_toLp).mpr hlims.2
        exact (WithLp.prod_continuous_toLp 2 _ _).tendsto (p.fst, p.snd)
          |>.comp (hs.prodMk_nhds hd)
      have hpgraph : p ∈ Sobolev.h1_subspace B :=
        (Sobolev.h1_subspace B).isClosed.mem_of_tendsto hwlim
          (.of_forall fun j => (w j).property)
      let v : H := ⟨p, hpgraph⟩
      refine ⟨v, ?_, hscalar.coeFn_toLp, hvector.coeFn_toLp⟩
      apply isClosed_closure.mem_of_tendsto (tendsto_subtype_rng.mpr hwlim)
      apply Eventually.of_forall
      intro j
      apply subset_closure
      refine ⟨Φ ∘ f j, hΦ.comp (hf j).1,
        (hf j).2.1.comp_left hzero, ?_, (he.1 (ψ j)).1.symm⟩
      exact (tsupport_comp_subset hzero (f j)).trans (hf j).2.2.1

end PaperFormalization.Internal

end
