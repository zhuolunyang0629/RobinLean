module

public import PaperFormalization.Internal.Section5LinftyBoundComposition
public import PaperFormalization.Internal.Section5LinftyBoundTruncationApproximation
import PaperFormalization.Internal.TracePositivePartBasic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith

/-! # Shifted positive parts in the actual frozen H10 closure -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- Every nonnegative shifted positive part is an admissible H¹₀ test, with
its strict-superlevel weak-gradient formula. -/
theorem section5_linfty_h10_truncation
    (d : ℕ) (B : O d) (u : ↥(Sobolev.h1_subspace B))
    (hu : section5_mem_h10 B u) (k : ℝ) (hk : 0 ≤ k) :
    ∃ v : ↥(Sobolev.h1_subspace B), section5_mem_h10 B v ∧
      (v.val.fst : E d → ℝ) =ᵐ[volume.restrict (B : Set (E d))]
        (fun x => max (u.val.fst x - k) 0) ∧
      (v.val.snd : E d → E d) =ᵐ[volume.restrict (B : Set (E d))]
        (fun x => if k < u.val.fst x then u.val.snd x else 0) := by
  classical
  let m := volume.restrict (B : Set (E d))
  let T : E d → ℝ := fun x => max (u.val.fst x - k) 0
  let D : E d → E d := fun x => if k < u.val.fst x then u.val.snd x else 0
  have hTbound (r : ℝ) : |max (r - k) 0| ≤ |r| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le_max (sub_le_self r hk) le_rfl).trans
      (max_le (le_abs_self r) (abs_nonneg r))
  have hT : MemLp T 2 m := (Lp.memLp u.val.fst).of_le
    (((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u.val.fst))
    (.of_forall fun x => hTbound (u.val.fst x))
  have hD : MemLp D 2 m :=
    MemLp.indicator (nullMeasurableSet_lt aemeasurable_const
      (Lp.aestronglyMeasurable u.val.fst).aemeasurable) (Lp.memLp u.val.snd)
  exact (section5_linfty_exists_smooth_truncation_approximation k hk).elim fun Φ hΦ => by
    have hcomp (j : ℕ) := section5_linfty_h10_smooth_comp d B u hu (Φ j)
      (hΦ.1 j).1 (hΦ.1 j).2.1 (hΦ.1 j).2.2
    choose v hv using hcomp
    have hLip (j : ℕ) : LipschitzWith 1 (Φ j) :=
      lipschitzWith_of_nnnorm_deriv_le ((hΦ.1 j).1.of_le (by simp)).differentiable_one
        (fun r => by exact_mod_cast (hΦ.1 j).2.2 r)
    have hFn (j : ℕ) : MemLp (fun x => Φ j (u.val.fst x)) 2 m :=
      (hLip j).comp_memLp (hΦ.1 j).2.1 (Lp.memLp u.val.fst)
    have hGn (j : ℕ) : MemLp (fun x => deriv (Φ j) (u.val.fst x) • u.val.snd x) 2 m :=
      (memLp_top_of_bound
        ((((hΦ.1 j).1.of_le (by simp) : ContDiff ℝ 1 (Φ j)).continuous_deriv_one).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) 1
        (.of_forall fun x => (hΦ.1 j).2.2 (u.val.fst x))).smul (Lp.memLp u.val.snd)
    have hs : Tendsto (fun j =>
        (eLpNorm (fun x => Φ j (u.val.fst x) - T x) 2 m).toReal) atTop (𝓝 0) := by
      apply trace_positive_part_tendsto_dominated
        (fun j => ((hFn j).sub hT).aestronglyMeasurable) ((Lp.memLp u.val.fst).norm.const_mul 2)
      · intro j
        apply Eventually.of_forall
        intro x
        apply (norm_sub_le _ _).trans
        have hp : ‖Φ j (u.val.fst x)‖ ≤ ‖u.val.fst x‖ := by
          simpa only [(hΦ.1 j).2.1, sub_zero, NNReal.coe_one, one_mul] using
            (hLip j).norm_sub_le (u.val.fst x) 0
        have htp : ‖T x‖ ≤ ‖u.val.fst x‖ := hTbound _
        linarith only [hp, htp]
      · exact .of_forall fun x => by
          simpa only [T, Pi.sub_apply, sub_self] using (hΦ.2.1 (u.val.fst x)).sub_const (T x)
    have hg : Tendsto (fun j =>
        (eLpNorm (fun x => deriv (Φ j) (u.val.fst x) • u.val.snd x - D x) 2 m).toReal)
        atTop (𝓝 0) := by
      apply trace_positive_part_tendsto_dominated
        (fun j => ((hGn j).sub hD).aestronglyMeasurable) ((Lp.memLp u.val.snd).norm.const_mul 2)
      · intro j
        apply Eventually.of_forall
        intro x
        have hdn : ‖D x‖ ≤ ‖u.val.snd x‖ := by
          dsimp only [D]
          split_ifs
          · exact le_rfl
          · exact (norm_zero).le.trans (norm_nonneg _)
        have hpn : ‖deriv (Φ j) (u.val.fst x) • u.val.snd x‖ ≤ ‖u.val.snd x‖ := by
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right ((hΦ.1 j).2.2 _) (norm_nonneg _)).trans_eq
            (one_mul _)
        exact (norm_sub_le _ _).trans (by linarith only [hdn, hpn])
      · apply Eventually.of_forall
        intro x
        have ht := ((hΦ.2.2 (u.val.fst x)).smul_const (u.val.snd x)).sub_const (D x)
        by_cases hx : k < u.val.fst x
        · simpa only [Pi.sub_apply, D, ite_eq_left hx, one_smul, sub_self] using ht
        · simpa only [Pi.sub_apply, D, ite_eq_right hx, zero_smul, sub_self] using ht
    let p := WithLp.toLp 2 (hT.toLp T, hD.toLp D)
    have hvlim : Tendsto (fun j => (v j).val) atTop (𝓝 p) := by
      have hvs : Tendsto (fun j => (v j).val.fst) atTop (𝓝 p.fst) :=
        (trace_positive_part_tendsto_lp (fun j => (hv j).2.1) hT.coeFn_toLp).mpr hs
      have hvg : Tendsto (fun j => (v j).val.snd) atTop (𝓝 p.snd) :=
        (trace_positive_part_tendsto_lp (fun j => (hv j).2.2) hD.coeFn_toLp).mpr hg
      exact (WithLp.prod_continuous_toLp 2 _ _).tendsto (p.fst, p.snd)
        |>.comp (hvs.prodMk_nhds hvg)
    have hpgraph : p ∈ Sobolev.h1_subspace B :=
      (Sobolev.h1_subspace B).isClosed.mem_of_tendsto hvlim
        (.of_forall fun j => (v j).property)
    let w : ↥(Sobolev.h1_subspace B) := ⟨p, hpgraph⟩
    refine ⟨w, ?_, hT.coeFn_toLp, hD.coeFn_toLp⟩
    exact isClosed_closure.mem_of_tendsto (tendsto_subtype_rng.mpr hvlim)
      (.of_forall fun j => (hv j).1)

end PaperFormalization.Internal

end
