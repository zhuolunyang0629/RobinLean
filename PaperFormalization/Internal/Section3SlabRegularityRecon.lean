module

public import PaperFormalization.Internal.Section3SlabRegularityFold
public import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # Slab regularity: vertical reconstruction of the normal derivative -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabRecon

variable {n : ℕ} {Fh : Type*} [NormedAddCommGroup Fh] [InnerProductSpace ℝ Fh]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ))

/-- Horizontal part `Q⁻¹((Q v)', 0)` of a vector. -/
@[expose] noncomputable def section3SlabHor (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Q.symm (WithLp.toLp 2 ((Q v).fst, 0))

theorem section3_slab_hor_eq (v : EuclideanSpace ℝ (Fin n)) :
    section3SlabHor Q v = v - (Q v).snd • section3ReflUp Q := by
  rw [section3SlabHor, section3_refl_symm_toLp, zero_sub, neg_smul, ← sub_eq_add_neg]

theorem section3_slab_norm_hor_sub (u v : EuclideanSpace ℝ (Fin n)) :
    ‖section3SlabHor Q u - section3SlabHor Q v‖ = ‖(Q u).fst - (Q v).fst‖ := by
  rw [section3SlabHor, section3SlabHor, ← map_sub, LinearIsometryEquiv.norm_map,
    WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, sub_self,
    norm_zero]
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]

theorem section3_slab_norm_hor (v : EuclideanSpace ℝ (Fin n)) :
    ‖section3SlabHor Q v‖ = ‖(Q v).fst‖ := by
  rw [section3SlabHor, LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero]
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]

theorem section3_slab_norm_fst_le (v : EuclideanSpace ℝ (Fin n)) : ‖(Q v).fst‖ ≤ ‖v‖ := by
  rw [← LinearIsometryEquiv.norm_map Q v, WithLp.prod_norm_eq_of_L2]
  calc ‖(Q v).fst‖ = |‖(Q v).fst‖| := (abs_of_nonneg (norm_nonneg _)).symm
    _ ≤ _ := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- The vertical reconstruction `H + ((V − ⟨e, A H⟩ − w̃ ⟨e, B⟩ + ⟨e, F⟩)/⟨e, A e⟩) e`. -/
@[expose] noncomputable def section3SlabRecon
    (A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (B F H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V wt : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  H z + ((V z - inner ℝ (section3ReflUp Q) (A z (H z)) -
      wt z * inner ℝ (section3ReflUp Q) (B z) + inner ℝ (section3ReflUp Q) (F z)) /
    inner ℝ (section3ReflUp Q) (A z (section3ReflUp Q))) • section3ReflUp Q

theorem section3_slab_recon_eq
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {B F H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V wt : EuclideanSpace ℝ (Fin n) → ℝ} {z g : EuclideanSpace ℝ (Fin n)}
    (ha : inner ℝ (section3ReflUp Q) (A z (section3ReflUp Q)) ≠ 0)
    (hH : H z = section3SlabHor Q g) (hV : V z = (Q (A z g + wt z • B z - F z)).snd) :
    section3SlabRecon Q A B F H V wt z = g := by
  have hg : g = section3SlabHor Q g + (Q g).snd • section3ReflUp Q := by
    rw [section3_slab_hor_eq]
    abel
  have hAg : A z g = A z (section3SlabHor Q g) + (Q g).snd • A z (section3ReflUp Q) := by
    conv_lhs => rw [hg]
    rw [map_add, map_smul]
  have hc : (V z - inner ℝ (section3ReflUp Q) (A z (section3SlabHor Q g)) -
      wt z * inner ℝ (section3ReflUp Q) (B z) + inner ℝ (section3ReflUp Q) (F z)) /
      inner ℝ (section3ReflUp Q) (A z (section3ReflUp Q)) = (Q g).snd := by
    rw [div_eq_iff ha, hV, ← section3_refl_inner_up, hAg]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    ring
  unfold section3SlabRecon
  rw [hH, hc]
  exact hg.symm

theorem section3_slab_recon_continuousOn {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {B F H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V wt : EuclideanSpace ℝ (Fin n) → ℝ} (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (hF : ContinuousOn F S) (hH : ContinuousOn H S) (hV : ContinuousOn V S)
    (hw : ContinuousOn wt S)
    (ha : ∀ z ∈ S, inner ℝ (section3ReflUp Q) (A z (section3ReflUp Q)) ≠ 0) :
    ContinuousOn (section3SlabRecon Q A B F H V wt) S := by
  have hcoef : ContinuousOn (fun z => (V z - inner ℝ (section3ReflUp Q) (A z (H z)) -
      wt z * inner ℝ (section3ReflUp Q) (B z) + inner ℝ (section3ReflUp Q) (F z)) /
      inner ℝ (section3ReflUp Q) (A z (section3ReflUp Q))) S :=
    ContinuousOn.div (((hV.sub (continuousOn_const.inner (hA.clm_apply hH))).sub
      (hw.mul (continuousOn_const.inner hB))).add (continuousOn_const.inner hF))
      (continuousOn_const.inner (hA.clm_apply continuousOn_const)) ha
  exact hH.add (hcoef.smul (continuousOn_const (c := section3ReflUp Q)))

theorem section3_slab_up_coercive {ν K : ℝ}
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hA : ‖A z‖ ≤ K ∧ ∀ v, ν * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v) :
    ν ≤ inner ℝ (section3ReflUp Q) (A z (section3ReflUp Q)) := by
  have h := hA.2 (section3ReflUp Q)
  rw [section3_refl_norm_up, one_pow, mul_one, real_inner_comm] at h
  exact h

end SlabRecon

section SlabGlobal

variable {n : ℕ} {Fh : Type*} [NormedAddCommGroup Fh] [InnerProductSpace ℝ Fh]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ))

theorem section3_slab_abs_snd_le (v : EuclideanSpace ℝ (Fin n)) : |(Q v).snd| ≤ ‖v‖ := by
  rw [← section3_refl_inner_up]
  exact (abs_real_inner_le_norm _ _).trans (by rw [section3_refl_norm_up, one_mul])

/-- Balls of radius `≤ min 1 (2 − ‖z'‖)` around slab points lie in the column of height `r + 1`. -/
theorem section3_slab_ball_subset_column {r ρ : ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ section3ReflBox Q 2 0 r) (hρ1 : ρ ≤ 1) (hρ2 : ρ ≤ 2 - ‖(Q z).fst‖) :
    Metric.ball z ρ ⊆ section3ReflBox Q 2 0 (r + 1) := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hz2 : |(Q z).snd| < r := by
    have := hz.2
    rwa [sub_zero] at this
  have hfst : (Q y).fst = (Q z).fst + (Q (y - z)).fst := by
    rw [map_sub, WithLp.sub_fst]
    abel
  have hsnd : (Q y).snd = (Q z).snd + (Q (y - z)).snd := by
    rw [map_sub, WithLp.sub_snd]
    abel
  refine ⟨?_, ?_⟩
  · rw [hfst]
    calc ‖(Q z).fst + (Q (y - z)).fst‖ ≤ ‖(Q z).fst‖ + ‖(Q (y - z)).fst‖ := norm_add_le _ _
      _ ≤ ‖(Q z).fst‖ + ‖y - z‖ := add_le_add le_rfl (section3_slab_norm_fst_le Q _)
      _ < 2 := by linarith
  · rw [sub_zero, hsnd]
    calc |(Q z).snd + (Q (y - z)).snd| ≤ |(Q z).snd| + |(Q (y - z)).snd| := abs_add_le _ _
      _ ≤ |(Q z).snd| + ‖y - z‖ := add_le_add le_rfl (section3_slab_abs_snd_le Q _)
      _ < r + 1 := by linarith

end SlabGlobal

end PaperFormalization.Internal

end
