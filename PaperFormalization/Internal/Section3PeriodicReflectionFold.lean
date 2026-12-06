module

public import PaperFormalization.Internal.Section3PeriodicReflectionCoords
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

/-! # The fold `τ` and sign `σ` of the statement on each layer, the covering of a column by layers,
and nullity of the reflection planes. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section Fold

/-- The statement's `qOf`. -/
@[expose] noncomputable def section3ReflQ (r s : ℝ) : ℝ := -r + 4 * r * Int.fract ((s + r) / (4 * r))

/-- The statement's `τ`. -/
@[expose] noncomputable def section3ReflTau (r s : ℝ) : ℝ :=
  if section3ReflQ r s ≤ r then section3ReflQ r s else 2 * r - section3ReflQ r s

/-- The statement's `σ`. -/
@[expose] noncomputable def section3ReflSigma (r s : ℝ) : ℝ := if section3ReflQ r s ≤ r then 1 else -1

theorem section3_refl_Q_even {r t : ℝ} (hr : 0 < r) (ht : |t| < r) (m : ℤ) :
    section3ReflQ r (t + 4 * r * m) = t := by
  have h4 : (4 * r) ≠ 0 := by positivity
  have he : (t + 4 * r * m + r) / (4 * r) = (t + r) / (4 * r) + m := by
    field_simp
    ring
  have hf : Int.fract ((t + r) / (4 * r)) = (t + r) / (4 * r) := by
    rw [Int.fract_eq_self]
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    constructor
    · apply div_nonneg _ (by positivity)
      linarith
    · rw [div_lt_one (by positivity)]
      linarith
  have hc : 4 * r * ((t + r) / (4 * r)) = t + r := by field_simp
  rw [section3ReflQ, he, Int.fract_add_intCast, hf, hc]
  ring

theorem section3_refl_Q_odd {r t : ℝ} (hr : 0 < r) (ht : |t| < r) (m : ℤ) :
    section3ReflQ r (2 * r - t + 4 * r * m) = 2 * r - t := by
  have h4 : (4 * r) ≠ 0 := by positivity
  have he : (2 * r - t + 4 * r * m + r) / (4 * r) = (3 * r - t) / (4 * r) + m := by
    field_simp
    ring
  have hf : Int.fract ((3 * r - t) / (4 * r)) = (3 * r - t) / (4 * r) := by
    rw [Int.fract_eq_self]
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    constructor
    · apply div_nonneg _ (by positivity)
      linarith
    · rw [div_lt_one (by positivity)]
      linarith
  have hc : 4 * r * ((3 * r - t) / (4 * r)) = 3 * r - t := by field_simp
  rw [section3ReflQ, he, Int.fract_add_intCast, hf, hc]
  ring

/-- On the `k`-th layer the fold returns the slab coordinate and the sign is `(-1)^k`. -/
theorem section3_refl_tau_layer {r t : ℝ} (hr : 0 < r) (ht : |t| < r) (M k : ℕ) :
    section3ReflTau r ((-1 : ℝ) ^ k * t + section3ReflShift r M k) = t ∧
    section3ReflSigma r ((-1 : ℝ) ^ k * t + section3ReflShift r M k) = (-1 : ℝ) ^ k := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hpow : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow ⟨j, hj⟩
    have hs : (-1 : ℝ) ^ k * t + section3ReflShift r M k =
        t + 4 * r * (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) := by
      rw [hpow, section3ReflShift, hj]
      push_cast
      ring
    have hq := section3_refl_Q_even hr ht ((j : ℤ) - (M : ℤ))
    rw [hs, hpow]
    simp only [section3ReflTau, section3ReflSigma, hq, if_pos h2.le, and_self]
  · have hpow : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow ⟨j, hj⟩
    have hs : (-1 : ℝ) ^ k * t + section3ReflShift r M k =
        2 * r - t + 4 * r * (((j : ℤ) - (M : ℤ) : ℤ) : ℝ) := by
      rw [hpow, section3ReflShift, hj]
      push_cast
      ring
    have hq := section3_refl_Q_odd hr ht ((j : ℤ) - (M : ℤ))
    have hn : ¬ (2 * r - t ≤ r) := by linarith
    rw [hs, hpow]
    simp only [section3ReflTau, section3ReflSigma, hq, if_neg hn, sub_sub_cancel, and_self]

/-- Every height in `(-H, H)` lies on a reflection plane or inside one of the `4M` layers. -/
theorem section3_refl_cover {r H s : ℝ} {M : ℕ} (hr : 0 < r) (hM : H + r ≤ 4 * r * M)
    (hs : |s| < H) :
    (∃ j : ℤ, s = 2 * r * j + r) ∨
      ∃ k ∈ Finset.range (4 * M), |s - section3ReflShift r M k| < r := by
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  set j : ℤ := ⌊(s + r) / (2 * r)⌋ with hj
  have h2r : 0 < 2 * r := by positivity
  have h1 : (j : ℝ) ≤ (s + r) / (2 * r) := Int.floor_le _
  have h2 : (s + r) / (2 * r) < j + 1 := Int.lt_floor_add_one _
  have h1' : 2 * r * j ≤ s + r := by
    rw [le_div_iff₀ h2r] at h1
    linarith
  have h2' : s + r < 2 * r * (j + 1) := by
    rw [div_lt_iff₀ h2r] at h2
    linarith
  by_cases heq : 2 * r * j = s + r
  · left
    exact ⟨j - 1, by push_cast; linarith⟩
  · right
    have hlt : 2 * r * j < s + r := lt_of_le_of_ne h1' heq
    have hjlo : -(2 * (M : ℤ)) < j := by
      by_contra hcon
      push_neg at hcon
      have hc : (j : ℝ) ≤ -(2 * (M : ℝ)) := by exact_mod_cast hcon
      have := mul_le_mul_of_nonneg_left hc h2r.le
      nlinarith
    have hjhi : j < 2 * (M : ℤ) := by
      by_contra hcon
      push_neg at hcon
      have hc : 2 * (M : ℝ) ≤ j := by exact_mod_cast hcon
      have := mul_le_mul_of_nonneg_left hc h2r.le
      nlinarith
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + 2 * (M : ℤ) by omega)
    refine ⟨k, Finset.mem_range.2 (by omega), ?_⟩
    have hkR : (k : ℝ) = j + 2 * M := by
      have := congrArg (Int.cast : ℤ → ℝ) hk
      push_cast at this
      linarith
    rw [section3ReflShift, hkR, abs_lt]
    constructor <;> linarith

end Fold

section Planes

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ))

theorem section3_refl_planes_null (r : ℝ) :
    volume {z : EuclideanSpace ℝ (Fin n) | ∃ j : ℤ, (Q z).snd = 2 * r * j + r} = 0 := by
  have hset : {z : EuclideanSpace ℝ (Fin n) | ∃ j : ℤ, (Q z).snd = 2 * r * j + r} =
      ⋃ j : ℤ, (fun z => z + (-(2 * r * j + r)) • section3ReflUp Q) ⁻¹'
        ((LinearMap.ker ((section3ReflHeight Q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)) : Set (EuclideanSpace ℝ (Fin n))) := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, section3_refl_height_apply, section3_refl_snd_add]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, by linarith⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by linarith⟩
  rw [hset]
  apply measure_iUnion_null
  intro j
  rw [measure_preimage_add_right]
  apply Measure.addHaar_submodule
  intro htop
  have hmem : section3ReflUp Q ∈ LinearMap.ker
      ((section3ReflHeight Q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) := htop ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, section3_refl_height_apply,
    section3_refl_Q_up, WithLp.toLp_snd] at hmem
  exact one_ne_zero hmem

theorem section3_refl_ae_not_plane (r : ℝ) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ j : ℤ, (Q z).snd ≠ 2 * r * j + r := by
  rw [ae_iff]
  simpa only [ne_eq, not_forall, not_not] using section3_refl_planes_null Q r

end Planes

end PaperFormalization.Internal
