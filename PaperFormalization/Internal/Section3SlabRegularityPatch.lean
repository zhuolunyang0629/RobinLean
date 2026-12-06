module

public import PaperFormalization.Internal.Section3SlabRegularityFold
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # Slab regularity: gluing local continuous representatives; Hölder ⇒ continuity; Lipschitz sup bound -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabPatch

/-- Gluing local continuous representatives of a function on an open set: the glued
representative agrees with every continuous local representative on its open domain. -/
theorem section3_slab_patch {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    {U : Set (EuclideanSpace ℝ (Fin n))} (G : EuclideanSpace ℝ (Fin n) → V)
    (hloc : ∀ z ∈ U, ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧
      ∃ g : EuclideanSpace ℝ (Fin n) → V, ContinuousOn g O ∧ g =ᵐ[volume.restrict O] G) :
    ∃ g : EuclideanSpace ℝ (Fin n) → V, ContinuousOn g U ∧ g =ᵐ[volume.restrict U] G ∧
      ∀ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O → O ⊆ U →
        ∀ g' : EuclideanSpace ℝ (Fin n) → V, ContinuousOn g' O →
          g' =ᵐ[volume.restrict O] G → EqOn g g' O := by
  classical
  choose! O hO hzO hOU g hg hgG using hloc
  have key : ∀ z ∈ U, EqOn (fun x => g x x) (g z) (O z) := by
    intro z hz x hx
    have hxU : x ∈ U := hOU z hz hx
    have hopen : IsOpen (O x ∩ O z) := (hO x hxU).inter (hO z hz)
    have h1 : g x =ᵐ[volume.restrict (O x ∩ O z)] G :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hgG x hxU)
    have h2 : g z =ᵐ[volume.restrict (O x ∩ O z)] G :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hgG z hz)
    have hae : g x =ᵐ[volume.restrict (O x ∩ O z)] g z := h1.trans h2.symm
    exact Measure.eqOn_open_of_ae_eq hae hopen ((hg x hxU).mono inter_subset_left)
      ((hg z hz).mono inter_subset_right) ⟨hzO x hxU, hx⟩
  have hcont : ContinuousOn (fun x => g x x) U := by
    intro z hz
    have hc : ContinuousOn (fun x => g x x) (O z) := (hg z hz).congr (key z hz)
    exact (hc.continuousAt ((hO z hz).mem_nhds (hzO z hz))).continuousWithinAt
  have hae : (fun x => g x x) =ᵐ[volume.restrict U] G := by
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun z : U => O (z : EuclideanSpace ℝ (Fin n))) (fun z => hO z z.2)
    have hUeq : (⋃ z ∈ T, O (z : EuclideanSpace ℝ (Fin n))) = U := by
      rw [hTU]
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨z, hz⟩
        exact hOU z z.2 hz
      · intro hx
        exact ⟨⟨x, hx⟩, hzO x hx⟩
    have h : ∀ᵐ x ∂volume.restrict (⋃ z ∈ T, O (z : EuclideanSpace ℝ (Fin n))),
        g x x = G x := by
      refine (ae_restrict_biUnion_iff _ hTc _).2 (fun z _ => ?_)
      filter_upwards [hgG z z.2, ae_restrict_mem (hO z z.2).measurableSet] with x hx hxO
      rw [← hx]
      exact key z z.2 hxO
    rw [hUeq] at h
    exact h
  refine ⟨fun x => g x x, hcont, hae, fun O' hO' hO'U g' hg' hg'G => ?_⟩
  have h3 : (fun x => g x x) =ᵐ[volume.restrict O'] G :=
    ae_restrict_of_ae_restrict_of_subset hO'U hae
  exact Measure.eqOn_open_of_ae_eq (h3.trans hg'G.symm) hO' (hcont.mono hO'U) hg'

end SlabPatch

section SlabAux

/-- A function with a (possibly local) `β`-Hölder bound on `S`, `β > 0`, is continuous on `S`. -/
theorem section3_slab_continuousOn_of_holder {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → V} {M : ℝ}
    {β : ℝ≥0} (hβ : 0 < β)
    (hf : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ M * dist x y ^ (β : ℝ)) : ContinuousOn f S := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) => M * dist y x ^ (β : ℝ) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
      (fun _ => Or.inr (NNReal.coe_nonneg β)))
  have h0 : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => M * dist y x ^ (β : ℝ)) (𝓝[S] x)
      (𝓝 0) := by
    have := hc.tendsto x
    rw [dist_self, Real.zero_rpow (NNReal.coe_ne_zero.2 hβ.ne'), mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun y hy => hf y hy x hx) h0

/-- A function continuous on an open set and a.e. bounded above there is bounded everywhere
there. -/
theorem section3_slab_le_of_ae_le {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f S) {c : ℝ}
    (h : ∀ᵐ x ∂volume.restrict S, f x ≤ c) : ∀ x ∈ S, f x ≤ c := by
  have heq : EqOn (fun x => min (f x) c) f S :=
    Measure.eqOn_open_of_ae_eq (h.mono fun x hx => min_eq_left hx) hS
      (continuous_min.comp_continuousOn (hf.prodMk continuousOn_const)) hf
  intro x hx
  rw [← heq hx]
  exact min_le_right _ _

end SlabAux

section SlabSup

/-- A Lipschitz function on a ball is bounded by its Lipschitz constant and its L² norm. -/
theorem section3_slab_abs_le_of_lip {n : ℕ} {z₀ : EuclideanSpace ℝ (Fin n)} {s L : ℝ}
    (hs : 0 < s) (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ x ∈ Metric.ball z₀ s, ∀ y ∈ Metric.ball z₀ s, |f x - f y| ≤ L * ‖x - y‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball z₀ s) :
    |f x| ≤ 2 * L * s + max 1 ((volume (Metric.ball z₀ s)).toReal)⁻¹ *
      (eLpNorm f 2 (volume.restrict (Metric.ball z₀ s))).toReal := by
  set V := (volume (Metric.ball z₀ s)).toReal with hV
  set E := (eLpNorm f 2 (volume.restrict (Metric.ball z₀ s))).toReal with hE
  have hVpos : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀ hs).ne'
    measure_ball_lt_top.ne
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hmax : 1 ≤ max 1 V⁻¹ := le_max_left _ _
  have hb : ∀ y ∈ Metric.ball z₀ s, |f y| ≤ |f x| + 2 * L * s := by
    intro y hy
    have h1 := hf y hy x hx
    have h2 : ‖y - x‖ ≤ 2 * s := by
      rw [← dist_eq_norm]
      have := dist_triangle_right y x z₀
      rw [Metric.mem_ball] at hx hy
      linarith
    have h3 := abs_sub_abs_le_abs_sub (f y) (f x)
    nlinarith
  have hfm : AEStronglyMeasurable f (volume.restrict (Metric.ball z₀ s)) :=
    (section3_slab_continuousOn_of_holder (β := 1) one_pos (M := L) (fun a ha b hb' => by
      rw [NNReal.coe_one, Real.rpow_one, Real.norm_eq_abs, dist_eq_norm]
      exact hf a ha b hb')).aestronglyMeasurable measurableSet_ball
  have hfin : eLpNorm f 2 (volume.restrict (Metric.ball z₀ s)) ≠ ⊤ := by
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball z₀ s)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact (MemLp.of_bound hfm (|f x| + 2 * L * s) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_eq_abs]
      exact hb y hy)).eLpNorm_ne_top
  set m := |f x| - 2 * L * s
  by_cases hm : m ≤ 0
  · have : 0 ≤ max 1 V⁻¹ * E := mul_nonneg (zero_le_one.trans hmax) hE0
    simp only [m] at hm
    linarith
  push_neg at hm
  have hlow : ∀ y ∈ Metric.ball z₀ s, m ≤ |f y| := by
    intro y hy
    have h1 := hf x hx y hy
    have h2 : ‖x - y‖ ≤ 2 * s := by
      rw [← dist_eq_norm]
      have := dist_triangle_right x y z₀
      rw [Metric.mem_ball] at hx hy
      linarith
    have h3 := abs_sub_abs_le_abs_sub (f x) (f y)
    simp only [m]
    nlinarith
  have hint : ENNReal.ofReal (m ^ 2) * volume (Metric.ball z₀ s) ≤
      eLpNorm f 2 (volume.restrict (Metric.ball z₀ s)) ^ (2 : ℝ) := by
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hfm
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h1
    rw [h1, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball (fun y hy => ?_)
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) two_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ hm.le (hlow y hy) 2
  have hreal : m ^ 2 * V ≤ E ^ 2 := by
    have h := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin) hint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← ENNReal.toReal_rpow,
      Real.rpow_two] at h
    exact h
  have hsq : m ^ 2 ≤ (max 1 V⁻¹ * E) ^ 2 := by
    have h1 : m ^ 2 ≤ E ^ 2 * V⁻¹ := by
      rw [le_mul_inv_iff₀ hVpos]
      exact hreal
    have h2 : V⁻¹ ≤ (max 1 V⁻¹) ^ 2 :=
      (le_max_right _ _).trans (le_self_pow₀ hmax two_ne_zero)
    calc m ^ 2 ≤ E ^ 2 * V⁻¹ := h1
      _ ≤ E ^ 2 * (max 1 V⁻¹) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (max 1 V⁻¹ * E) ^ 2 := by ring
  have hm' : m ≤ max 1 V⁻¹ * E :=
    (pow_le_pow_iff_left₀ hm.le (mul_nonneg (zero_le_one.trans hmax) hE0) two_ne_zero).1 hsq
  simp only [m] at hm'
  linarith

end SlabSup

end PaperFormalization.Internal

end
