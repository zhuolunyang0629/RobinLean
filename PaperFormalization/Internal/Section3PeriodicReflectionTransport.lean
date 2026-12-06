module

public import PaperFormalization.Internal.Section3PeriodicReflectionFold
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Lp membership and integrals over a finite column, transported layer by layer to the slab. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section Transport

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ))

/-- The box `{‖z'‖ < ρ, |z_n − c| < h}` in the `Q` coordinates. -/
@[expose] def section3ReflBox (ρ c h : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ‖(Q z).fst‖ < ρ ∧ |(Q z).snd - c| < h}

theorem section3_refl_box_zero (ρ h : ℝ) :
    section3ReflBox Q ρ 0 h = {z | ‖(Q z).fst‖ < ρ ∧ |(Q z).snd| < h} := by
  ext z
  simp only [section3ReflBox, sub_zero]

theorem section3_refl_isOpen_box (ρ c h : ℝ) : IsOpen (section3ReflBox Q ρ c h) :=
  (isOpen_lt (section3_refl_continuous_fst Q) continuous_const).inter
    (isOpen_lt (((section3_refl_continuous_snd Q).sub continuous_const).abs) continuous_const)

theorem section3_refl_box_subset_ball {ρ h : ℝ} (hh : 0 < h) :
    section3ReflBox Q ρ 0 h ⊆ Metric.ball 0 (ρ + h) := by
  intro z hz
  obtain ⟨h1, h2⟩ := hz
  rw [sub_zero] at h2
  rw [Metric.mem_ball, dist_zero_right, ← Q.norm_map]
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (Q z)
  have ha : 0 ≤ ‖(Q z).fst‖ := norm_nonneg _
  have hb : ‖(Q z).snd‖ = |(Q z).snd| := Real.norm_eq_abs _
  have hc : 0 ≤ |(Q z).snd| := abs_nonneg _
  have hn : 0 ≤ ‖Q z‖ := norm_nonneg _
  rw [hb] at hsq
  have h1' : ‖(Q z).fst‖ ^ 2 < ρ ^ 2 := by nlinarith
  have h2' : |(Q z).snd| ^ 2 < h ^ 2 := by nlinarith
  nlinarith

theorem section3_refl_box_volume_lt_top {ρ h : ℝ} (hh : 0 < h) :
    volume (section3ReflBox Q ρ 0 h) < ⊤ :=
  (measure_mono (section3_refl_box_subset_ball Q hh)).trans_lt measure_ball_lt_top

theorem section3_refl_layerMap_preimage (ρ r : ℝ) (M k : ℕ) :
    section3ReflLayerMap Q r M k ⁻¹' section3ReflBox Q ρ (section3ReflShift r M k) r =
      section3ReflBox Q ρ 0 r := by
  ext y
  simp only [mem_preimage, section3ReflBox, mem_setOf_eq, section3_refl_layerMap_fst,
    section3_refl_layerMap_snd, add_sub_cancel_right, sub_zero, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul]

theorem section3_refl_layers_disjoint {ρ r : ℝ} (hr : 0 < r) (M : ℕ) :
    Pairwise (Function.onFun Disjoint
      fun k : ℕ => section3ReflBox Q ρ (section3ReflShift r M k) r) := by
  intro k k' hkk'
  rw [Function.onFun, Set.disjoint_left]
  rintro z ⟨_, h1⟩ ⟨_, h2⟩
  rw [section3ReflShift, abs_lt] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rcases Nat.lt_or_gt_of_ne hkk' with h | h
  · have hc : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * r)
    nlinarith
  · have hc : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * r)
    nlinarith

theorem section3_refl_ae_cover {ρ r H : ℝ} {M : ℕ} (hr : 0 < r) (hM : H + r ≤ 4 * r * M) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), z ∈ section3ReflBox Q ρ 0 H →
      z ∈ ⋃ k ∈ Finset.range (4 * M), section3ReflBox Q ρ (section3ReflShift r M k) r := by
  filter_upwards [section3_refl_ae_not_plane Q r] with z hz hzC
  obtain ⟨hz1, hz2⟩ := hzC
  rw [sub_zero] at hz2
  rcases section3_refl_cover hr hM hz2 with ⟨j, hj⟩ | ⟨k, hk, hk'⟩
  · exact absurd hj (hz j)
  · exact mem_iUnion₂.2 ⟨k, hk, hz1, hk'⟩

theorem section3_refl_memLp_biUnion_range {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → V} (S : ℕ → Set (EuclideanSpace ℝ (Fin n))) (N : ℕ)
    (h : ∀ k ∈ Finset.range N, MemLp f p (volume.restrict (S k))) :
    MemLp f p (volume.restrict (⋃ k ∈ Finset.range N, S k)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert]
    exact (memLp_add_measure.2 ⟨h N (Finset.mem_range.2 (Nat.lt_succ_self N)),
      ih (fun k hk => h k (Finset.mem_range.2
        (Nat.lt_succ_of_lt (Finset.mem_range.1 hk))))⟩).mono_measure
      (Measure.restrict_union_le _ _)

/-- Lp membership on the column from Lp membership of the pull-backs to the slab. -/
theorem section3_refl_memLp_column {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}
    {ρ r H : ℝ} {M : ℕ} (hr : 0 < r) (hM : H + r ≤ 4 * r * M)
    (f : EuclideanSpace ℝ (Fin n) → V)
    (hf : ∀ k ∈ Finset.range (4 * M), MemLp (fun y => f (section3ReflLayerMap Q r M k y)) p
      (volume.restrict (section3ReflBox Q ρ 0 r))) :
    MemLp f p (volume.restrict (section3ReflBox Q ρ 0 H)) := by
  have hlayer : ∀ k ∈ Finset.range (4 * M),
      MemLp f p (volume.restrict (section3ReflBox Q ρ (section3ReflShift r M k) r)) := by
    intro k hk
    have hmp := (section3_refl_layerMap_measurePreserving Q r M k).restrict_preimage_emb
      (section3_refl_layerMap_measurableEmbedding Q r M k)
      (section3ReflBox Q ρ (section3ReflShift r M k) r)
    rw [section3_refl_layerMap_preimage] at hmp
    rw [← hmp.map_eq]
    exact (section3_refl_layerMap_measurableEmbedding Q r M k).memLp_map_measure_iff.2 (hf k hk)
  exact (section3_refl_memLp_biUnion_range _ _ hlayer).mono_measure
    (Measure.restrict_mono_ae (section3_refl_ae_cover Q hr hM))

/-- Integrals over the column split into integrals over the slab, one per layer. -/
theorem section3_refl_integral_column {ρ r H : ℝ} {M : ℕ} (hr : 0 < r)
    (hM : H + r ≤ 4 * r * M) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf0 : ∀ z, z ∉ section3ReflBox Q ρ 0 H → f z = 0)
    (hfi : ∀ k ∈ Finset.range (4 * M), Integrable (fun y => f (section3ReflLayerMap Q r M k y))
      (volume.restrict (section3ReflBox Q ρ 0 r))) :
    ∫ z in section3ReflBox Q ρ 0 H, f z =
      ∑ k ∈ Finset.range (4 * M), ∫ y in section3ReflBox Q ρ 0 r,
        f (section3ReflLayerMap Q r M k y) := by
  have hlayer : ∀ k, ∫ y in section3ReflBox Q ρ 0 r, f (section3ReflLayerMap Q r M k y) =
      ∫ z in section3ReflBox Q ρ (section3ReflShift r M k) r, f z := by
    intro k
    rw [← section3_refl_layerMap_preimage Q ρ r M k]
    exact (section3_refl_layerMap_measurePreserving Q r M k).setIntegral_preimage_emb
      (section3_refl_layerMap_measurableEmbedding Q r M k) f _
  have hint : ∀ k ∈ Finset.range (4 * M),
      IntegrableOn f (section3ReflBox Q ρ (section3ReflShift r M k) r) := by
    intro k hk
    have h := (section3_refl_layerMap_measurePreserving Q r M k).integrableOn_comp_preimage
      (section3_refl_layerMap_measurableEmbedding Q r M k) (f := f)
      (s := section3ReflBox Q ρ (section3ReflShift r M k) r)
    rw [section3_refl_layerMap_preimage] at h
    exact h.1 (hfi k hk)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf0,
    ← setIntegral_eq_integral_of_ae_compl_eq_zero
      (s := ⋃ k ∈ Finset.range (4 * M), section3ReflBox Q ρ (section3ReflShift r M k) r) ?_]
  · rw [integral_biUnion_finset _
      (fun k _ => (section3_refl_isOpen_box Q ρ _ r).measurableSet)
      (fun k _ k' _ hkk' => section3_refl_layers_disjoint Q hr M hkk') hint]
    exact Finset.sum_congr rfl (fun k _ => (hlayer k).symm)
  · filter_upwards [section3_refl_ae_cover Q (ρ := ρ) hr hM] with z hz hzU
    exact hf0 z (fun hzC => hzU (hz hzC))

end Transport

end PaperFormalization.Internal
