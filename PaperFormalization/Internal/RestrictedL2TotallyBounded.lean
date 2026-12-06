module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Convert

/-!
# Total boundedness in restricted L²

Metric approximation and inverse-distance lemmas, a finite-volume L² estimate,
and Arzelà–Ascoli transferred from the compact closure of the domain to the
ambient restricted-volume L² carrier.
-/

set_option autoImplicit false

public section
open MeasureTheory Metric Set Filter
open scoped Topology NNReal BoundedContinuousFunction
namespace PaperFormalization.Internal

/-- A set with uniformly close totally bounded approximations at every positive scale is totally bounded. -/
theorem totally_bounded_of_totally_bounded_approximations
    (X : Type) [PseudoMetricSpace X] (S : Set X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ T : Set X, TotallyBounded T ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y ≤ ε) : TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  rcases h (ε / 3) (by positivity) with ⟨T, hT, hST⟩
  rcases Metric.totallyBounded_iff.mp hT (ε / 3) (by positivity) with ⟨t, ht, hcover⟩
  refine ⟨t, ht, ?_⟩
  intro x hx
  rcases hST x hx with ⟨y, hy, hxy⟩
  rcases Set.mem_iUnion₂.mp (hcover hy) with ⟨z, hz, hyz⟩
  refine Set.mem_iUnion₂.mpr ⟨z, hz, ?_⟩
  have hdist := dist_triangle x y z
  change dist y z < ε / 3 at hyz
  change dist x z < ε
  linarith only [hxy, hyz, hdist, hε]

/-- Total boundedness pulls back through an inverse distance bound on a set. -/
theorem totally_bounded_of_inverse_dist_bound
    (X Y : Type) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (S : Set X) (f : S → Y) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x y : S, dist (x : X) (y : X) ≤ C * dist (f x) (f y))
    (hf : TotallyBounded (Set.range f)) : TotallyBounded S := by
  classical
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS]
    exact totallyBounded_empty
  let : Nonempty S := hS.to_subtype
  let g : Y → S := Function.invFun f
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hCp : 0 < C + 1 := by linarith only [hC]
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε hCp
  have hCδ : C * δ < ε := by
    have heq : δ * (C + 1) = ε := div_mul_cancel₀ ε hCp.ne'
    nlinarith only [heq, hδ]
  rcases Metric.finite_approx_of_totallyBounded hf δ hδ with ⟨t, ht, hfin, hcover⟩
  refine ⟨(fun y => (g y : X)) '' t, hfin.image _, ?_⟩
  intro x hx
  rcases Set.mem_iUnion₂.mp (hcover (Set.mem_range_self (⟨x, hx⟩ : S))) with ⟨y, hy, hxy⟩
  have hfg : f (g y) = y := Function.invFun_eq (ht hy)
  refine Set.mem_iUnion₂.mpr ⟨g y, ⟨y, hy, rfl⟩, ?_⟩
  change dist x (g y : X) < ε
  calc
    dist x (g y : X) ≤ C * dist (f ⟨x, hx⟩) (f (g y)) := h ⟨x, hx⟩ (g y)
    _ = C * dist (f ⟨x, hx⟩) y := by rw [hfg]
    _ ≤ C * δ := mul_le_mul_of_nonneg_left (le_of_lt hxy) hC
    _ < ε := hCδ

/-- An almost-everywhere uniform bound controls the restricted L² distance on a bounded open set. -/
theorem restricted_l2_dist_le_of_ae_abs_sub_le
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ := volume.restrict (W : Set E)
    Bornology.IsBounded (W : Set E) →
    ∀ (u v : Lp ℝ 2 μ) (A : ℝ), 0 ≤ A →
      (∀ᵐ x ∂μ, |u x - v x| ≤ A) →
      dist u v ≤ A * Real.sqrt ((volume (W : Set E)).toReal) := by
  intro E μ hW u v A hA h
  let : IsFiniteMeasure (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hW.measure_lt_top.ne
  have hb : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))), ‖(u - v) x‖ ≤ A := by
    filter_upwards [Lp.coeFn_sub u v, h] with x hx hbound
    simpa only [hx, Pi.sub_apply, Real.norm_eq_abs] using hbound
  have hn := Lp.norm_le_of_ae_bound hA hb
  rw [dist_eq_norm]
  convert hn using 1
  rw [mul_comm]
  congr 1
  rw [Real.sqrt_eq_rpow]
  norm_num [measureUnivNNReal, μ, Measure.restrict_apply_univ,
    ENNReal.coe_toNNReal_eq_toReal]

/-- Uniformly bounded, uniformly Lipschitz representatives form a totally bounded set in restricted L². -/
theorem totally_bounded_restricted_l2_of_uniform_bound_lipschitz
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ := volume.restrict (W : Set E)
    Bornology.IsBounded (W : Set E) → ∀ (M : ℝ) (L : ℝ≥0),
      TotallyBounded {u : Lp ℝ 2 μ | ∃ f : E → ℝ,
        (∀ x, |f x| ≤ M) ∧ LipschitzWith L f ∧ (u : E → ℝ) =ᵐ[μ] f} := by
  classical
  intro E μ hW M L
  let K := closure (W : Set E)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hW.isCompact_closure
  let S : Set (Lp ℝ 2 μ) := {u | ∃ f : E → ℝ,
    (∀ x, |f x| ≤ M) ∧ LipschitzWith L f ∧ (u : E → ℝ) =ᵐ[μ] f}
  let F (u : S) : E → ℝ := Classical.choose u.property
  have hF (u : S) : (∀ x, |F u x| ≤ M) ∧ LipschitzWith L (F u) ∧
      (u.val : E → ℝ) =ᵐ[μ] F u := Classical.choose_spec u.property
  let f : S → K →ᵇ ℝ := fun u => BoundedContinuousFunction.mkOfCompact
    ⟨fun x => F u x.val, (hF u).2.1.continuous.comp continuous_subtype_val⟩
  have hcompact : IsCompact (closure (Set.range f)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc
    · intro g x hg
      rcases hg with ⟨u, rfl⟩
      exact abs_le.mp ((hF u).1 x.val)
    · apply Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (L : ℝ) * t)
        (by simpa using (tendsto_const_nhds.mul tendsto_id :
          Filter.Tendsto (fun t : ℝ => (L : ℝ) * t) (𝓝 0) (𝓝 ((L : ℝ) * 0))))
      intro x y g
      rcases g.property with ⟨u, hu⟩
      rw [← hu]
      exact (hF u).2.1.dist_le_mul x.val y.val
  apply totally_bounded_of_inverse_dist_bound (Lp ℝ 2 μ) (K →ᵇ ℝ) S f
    (Real.sqrt ((volume (W : Set E)).toReal)) (Real.sqrt_nonneg _)
  · intro u v
    rw [mul_comm]
    apply restricted_l2_dist_le_of_ae_abs_sub_le W hW u.val v.val (dist (f u) (f v)) dist_nonneg
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet, (hF u).2.2, (hF v).2.2] with x hx hux hvx
    rw [hux, hvx]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := f u) (g := f v)
      ⟨x, subset_closure hx⟩
  · exact TotallyBounded.subset subset_closure hcompact.totallyBounded
end PaperFormalization.Internal
