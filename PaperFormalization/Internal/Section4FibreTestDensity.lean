module

public import PaperFormalization.Internal.Section4FibreAveraging
public import PaperFormalization.Frozen.WeakGradient
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Section 4 fibre TestDensity

A countable family of smooth interval tests uniformly approximates both values
and first derivatives. Integrable pairings extend from this family to every
test.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace PaperFormalization.Internal

theorem exists_countable_interval_tests (a b : ℝ) :
    ∃ η : ℕ → TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤,
      ∀ φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤,
      ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
        (∀ z ∈ Icc a b, |η k z - φ z| < δ) ∧
        (∀ z ∈ Icc a b,
          |(TestFunction.lineDerivCLM ℝ 1 (η k) : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) z -
            (TestFunction.lineDerivCLM ℝ 1 φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) z| < δ) := by
  classical
  let K := Icc a b
  let T := TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤
  let jet : T → C(K, ℝ) × C(K, ℝ) := fun φ =>
    (⟨fun z => φ z, φ.continuous.comp continuous_subtype_val⟩,
      ⟨fun z => (TestFunction.lineDerivCLM ℝ 1 φ : T) z,
        (TestFunction.lineDerivCLM ℝ 1 φ : T).continuous.comp continuous_subtype_val⟩)
  let J := range jet
  have : Nonempty J := ⟨⟨jet 0, mem_range_self 0⟩⟩
  let η : ℕ → T := fun k => Classical.choose (denseSeq J k).property
  have hη (k : ℕ) : jet (η k) = (denseSeq J k).val :=
    Classical.choose_spec (denseSeq J k).property
  refine ⟨η, ?_⟩
  intro φ δ hδ
  obtain ⟨k, hk⟩ := (denseRange_denseSeq J).exists_dist_lt
    (⟨jet φ, mem_range_self φ⟩ : J) hδ
  have hk' : dist (jet (η k)) (jet φ) < δ := by
    rw [dist_comm] at hk
    simpa only [hη, Subtype.dist_eq] using hk
  have hk₁ : dist (jet (η k)).1 (jet φ).1 < δ :=
    lt_of_le_of_lt (by simp only [Prod.dist_eq]; exact le_max_left _ _) hk'
  have hk₂ : dist (jet (η k)).2 (jet φ).2 < δ :=
    lt_of_le_of_lt (by simp only [Prod.dist_eq]; exact le_max_right _ _) hk'
  refine ⟨k, ?_, ?_⟩
  · intro z hz
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist
      (f := (jet (η k)).1) (g := (jet φ).1) ⟨z, hz⟩) hk₁
  · intro z hz
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist
      (f := (jet (η k)).2) (g := (jet φ).2) ⟨z, hz⟩) hk₂

theorem interval_test_pairing_zero_of_dense {a b : ℝ}
    (η : ℕ → TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤)
    (hdense : ∀ φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤,
      ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
        (∀ z ∈ Icc a b, |η k z - φ z| < δ) ∧
        (∀ z ∈ Icc a b,
          |(TestFunction.lineDerivCLM ℝ 1 (η k) : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) z -
            (TestFunction.lineDerivCLM ℝ 1 φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) z| < δ))
    {f d : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b)) (hd : IntegrableOn d (Ioo a b))
    (hzero : ∀ k : ℕ,
      (∫ x in Ioo a b,
        (TestFunction.lineDerivCLM ℝ 1 (η k) : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) x * f x + η k x * d x) = 0) :
    ∀ φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤,
      (∫ x in Ioo a b,
        (TestFunction.lineDerivCLM ℝ 1 φ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) x * f x + φ x * d x) = 0 := by
  intro φ
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let D (θ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) :
      TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤ := TestFunction.lineDerivCLM ℝ 1 θ
  let H (θ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) : ℝ → ℝ :=
    fun x => D θ x * f x + θ x * d x
  have hH (θ : TestFunction ⟨Ioo a b, isOpen_Ioo⟩ ℝ ⊤) : Integrable (H θ) μ :=
    (hf.mul_of_top_right (D θ).memLp_top).add (hd.mul_of_top_right θ.memLp_top)
  let L : ℝ := ∫ x, H φ x ∂μ
  change L = 0
  by_contra hL
  let C : ℝ := (∫ x, |f x| ∂μ) + ∫ x, |d x| ∂μ
  have hC : 0 ≤ C := add_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)
  let δ : ℝ := |L| / (C + 1)
  have hδ : 0 < δ := div_pos (abs_pos.mpr hL) (by linarith only [hC])
  obtain ⟨k, hk, hDk⟩ := hdense φ δ hδ
  have heq : L = ∫ x, (H φ - H (η k)) x ∂μ := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hH φ) (hH (η k)), hzero k, sub_zero]
  have hbound : ∀ᵐ x ∂μ,
      ‖(H φ - H (η k)) x‖ ≤ δ * (|f x| + |d x|) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hv : |φ x - η k x| ≤ δ := by
      rw [abs_sub_comm]
      exact (hk x (Ioo_subset_Icc_self hx)).le
    have hDv : |D φ x - D (η k) x| ≤ δ := by
      rw [abs_sub_comm]
      exact (hDk x (Ioo_subset_Icc_self hx)).le
    have hsum : (H φ - H (η k)) x =
        (D φ x - D (η k) x) * f x + (φ x - η k x) * d x := by
      dsimp [H]; ring
    rw [hsum, Real.norm_eq_abs]
    calc
      _ ≤ |(D φ x - D (η k) x) * f x| + |(φ x - η k x) * d x| := abs_add_le _ _
      _ = |D φ x - D (η k) x| * |f x| + |φ x - η k x| * |d x| := by rw [abs_mul, abs_mul]
      _ ≤ δ * |f x| + δ * |d x| := add_le_add
        (mul_le_mul_of_nonneg_right hDv (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
      _ = _ := by ring
  have hnorm := norm_integral_le_of_norm_le ((hf.abs.add hd.abs).const_mul δ) hbound
  rw [← heq, Real.norm_eq_abs, integral_const_mul] at hnorm
  simp only [Pi.add_apply] at hnorm
  rw [integral_add hf.abs hd.abs] at hnorm
  have hδC : δ * (C + 1) = |L| := div_mul_cancel₀ _ (by linarith only [hC])
  change |L| ≤ δ * C at hnorm
  nlinarith only [hnorm, hδC, hδ]

end PaperFormalization.Internal
