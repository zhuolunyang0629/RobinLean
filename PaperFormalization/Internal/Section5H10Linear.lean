module

public import PaperFormalization.Frozen.Section5H10
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! # Linearity of the reduced zero-boundary H¹ space -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev PaperFormalization.Section5
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- The closure of compactly supported smooth representatives in the actual
H¹ subtype is a real subspace. -/
theorem section5_h10_linear
    (d : ℕ) (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u v : ↥(Sobolev.h1_subspace B)) (a b : ℝ)
    (hu : section5_mem_h10 B u) (hv : section5_mem_h10 B v) :
    section5_mem_h10 B (a • u + b • v) := by
  let μ := volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))
  let S : Submodule ℝ (↥(Sobolev.h1_subspace B)) :=
    { carrier := {w | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        tsupport f ⊆ (B : Set (EuclideanSpace ℝ (Fin d))) ∧
        f =ᵐ[μ] w.val.fst}
      zero_mem' := by
        refine ⟨0, contDiff_zero_fun, HasCompactSupport.zero, ?_, ?_⟩
        · simp only [tsupport_zero, Set.empty_subset]
        · change (fun _ : EuclideanSpace ℝ (Fin d) => 0) =ᵐ[μ]
            (0 : Lp ℝ 2 μ)
          exact (Lp.coeFn_zero ℝ 2 μ).symm
      add_mem' := by
        intro w z hw hz
        rcases hw with ⟨f, hf, hcompact, hsupport, hrep⟩
        rcases hz with ⟨g, hg, hgcompact, hgsupport, hgrep⟩
        refine ⟨f + g, hf.add hg, hcompact.add hgcompact, ?_, ?_⟩
        · exact (tsupport_add f g).trans (Set.union_subset hsupport hgsupport)
        · change (fun x => f x + g x) =ᵐ[μ]
            ((w.val + z.val).fst : EuclideanSpace ℝ (Fin d) → ℝ)
          rw [WithLp.add_fst]
          filter_upwards [hrep, hgrep, Lp.coeFn_add w.val.fst z.val.fst]
            with x hfx hgx hadd
          rw [hfx, hgx]
          exact hadd.symm
      smul_mem' := by
        intro c w hw
        rcases hw with ⟨f, hf, hcompact, hsupport, hrep⟩
        refine ⟨c • f, hf.const_smul c, hcompact.smul_left, ?_, ?_⟩
        · exact (tsupport_smul_subset_right (fun _ : EuclideanSpace ℝ (Fin d) => c) f).trans
            hsupport
        · change (fun x => c • f x) =ᵐ[μ]
            ((c • w.val).fst : EuclideanSpace ℝ (Fin d) → ℝ)
          rw [WithLp.smul_fst]
          have hcoeff : (c • w.val.fst : Lp ℝ 2 μ) =ᵐ[μ]
              (fun x => c • w.val.fst x) := by
            filter_upwards [Lp.coeFn_smul c w.val.fst] with x hx
            simpa only [Pi.smul_apply, smul_eq_mul] using hx
          exact (hrep.fun_comp fun r : ℝ => c • r).trans
            hcoeff.symm }
  change u ∈ closure (S : Set (↥(Sobolev.h1_subspace B))) at hu
  change v ∈ closure (S : Set (↥(Sobolev.h1_subspace B))) at hv
  have hu' : u ∈ S.topologicalClosure := by
    change u ∈ closure (S : Set (↥(Sobolev.h1_subspace B)))
    exact hu
  have hv' : v ∈ S.topologicalClosure := by
    change v ∈ closure (S : Set (↥(Sobolev.h1_subspace B)))
    exact hv
  change a • u + b • v ∈ S.topologicalClosure
  exact S.topologicalClosure.add_mem
    (S.topologicalClosure.smul_mem a hu') (S.topologicalClosure.smul_mem b hv')

end PaperFormalization.Internal

end
