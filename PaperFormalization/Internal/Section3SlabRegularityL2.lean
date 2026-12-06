module

public import PaperFormalization.Internal.Section3SlabRegularityFold
public import PaperFormalization.Frozen.Section3AverageL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # Slab regularity: layer count and L² control of the folded function -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabL2

variable {n : ℕ} {Fh : Type*} [NormedAddCommGroup Fh] [InnerProductSpace ℝ Fh]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ))

theorem section3_slab_lintegral_biUnion_le (S : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (N : ℕ) :
    ∫⁻ x in ⋃ k ∈ Finset.range N, S k, g x ≤ ∑ k ∈ Finset.range N, ∫⁻ x in S k, g x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert,
      Finset.sum_insert Finset.notMem_range_self]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

theorem section3_slab_column_lintegral {ρ r H : ℝ} {M : ℕ} (hr : 0 < r)
    (hM : H + r ≤ 4 * r * M) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ z in section3ReflBox Q ρ 0 H, g z ≤ ∑ k ∈ Finset.range (4 * M),
      ∫⁻ y in section3ReflBox Q ρ 0 r, g (section3ReflLayerMap Q r M k y) := by
  calc ∫⁻ z in section3ReflBox Q ρ 0 H, g z
      ≤ ∫⁻ z in ⋃ k ∈ Finset.range (4 * M),
          section3ReflBox Q ρ (section3ReflShift r M k) r, g z :=
        lintegral_mono' (Measure.restrict_mono_ae (section3_refl_ae_cover Q hr hM)) le_rfl
    _ ≤ ∑ k ∈ Finset.range (4 * M), ∫⁻ z in section3ReflBox Q ρ (section3ReflShift r M k) r, g z :=
        section3_slab_lintegral_biUnion_le _ g _
    _ = _ := Finset.sum_congr rfl (fun k _ => by
        rw [← section3_refl_layerMap_preimage Q ρ r M k]
        exact ((section3_refl_layerMap_measurePreserving Q r M k).setLIntegral_comp_preimage_emb
          (section3_refl_layerMap_measurableEmbedding Q r M k) g _).symm)

theorem section3_slab_layers_volume {ρ r : ℝ} (M : ℕ) (hr : 0 < r) :
    ((4 * M : ℕ) : ℝ≥0∞) * volume (section3ReflBox Q ρ 0 r) ≤
      volume (section3ReflBox Q ρ 0 (4 * r * M + r)) := by
  have hsub : ∀ k ∈ Finset.range (4 * M), section3ReflBox Q ρ (section3ReflShift r M k) r ⊆
      section3ReflBox Q ρ 0 (4 * r * M + r) := by
    intro k hk z hz
    obtain ⟨h1, h2⟩ := hz
    refine ⟨h1, ?_⟩
    rw [sub_zero]
    have hk' : (k : ℝ) < 4 * M := by exact_mod_cast Finset.mem_range.1 hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [section3ReflShift, abs_lt] at h2
    rw [abs_lt]
    constructor <;> nlinarith
  have hvol : ∀ k, volume (section3ReflBox Q ρ (section3ReflShift r M k) r) =
      volume (section3ReflBox Q ρ 0 r) := by
    intro k
    rw [← section3_refl_layerMap_preimage Q ρ r M k]
    exact ((section3_refl_layerMap_measurePreserving Q r M k).measure_preimage
      (section3_refl_isOpen_box Q ρ _ r).measurableSet.nullMeasurableSet).symm
  calc ((4 * M : ℕ) : ℝ≥0∞) * volume (section3ReflBox Q ρ 0 r)
      = ∑ k ∈ Finset.range (4 * M), volume (section3ReflBox Q ρ (section3ReflShift r M k) r) := by
        rw [Finset.sum_congr rfl (fun k _ => hvol k), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ = volume (⋃ k ∈ Finset.range (4 * M), section3ReflBox Q ρ (section3ReflShift r M k) r) :=
        (measure_biUnion_finset (fun k _ k' _ hkk' => section3_refl_layers_disjoint Q hr M hkk')
          (fun k _ => (section3_refl_isOpen_box Q ρ _ r).measurableSet)).symm
    _ ≤ _ := measure_mono (Set.iUnion₂_subset hsub)

/-- Layer count: the L² mass of the folded function on a column of height `H` is at most the
volume of a column of height `H + 6r` times the squared normalized L² norm on the slab. -/
theorem section3_slab_fold_lintegral {ρ r H : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hrH : r ≤ H)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫⁻ z in section3ReflBox Q ρ 0 H, ‖w (section3ReflFold Q r z)‖ₑ ^ (2 : ℝ) ≤
      volume (section3ReflBox Q ρ 0 (H + 6 * r)) *
        ∫⁻ y, ‖w y‖ₑ ^ (2 : ℝ) ∂((volume (section3ReflBox Q ρ 0 r))⁻¹ •
          volume.restrict (section3ReflBox Q ρ 0 r)) := by
  set M : ℕ := ⌈(H + r) / (4 * r)⌉₊ with hMdef
  have h4r : 0 < 4 * r := by positivity
  have hM : H + r ≤ 4 * r * M := by
    have := Nat.le_ceil ((H + r) / (4 * r))
    rw [div_le_iff₀ h4r] at this
    linarith
  have hM' : 4 * r * M + r ≤ H + 6 * r := by
    have hH : 0 ≤ (H + r) / (4 * r) := div_nonneg (by linarith) h4r.le
    have := Nat.ceil_lt_add_one hH
    rw [← hMdef] at this
    have h2 : (M : ℝ) * (4 * r) < ((H + r) / (4 * r) + 1) * (4 * r) :=
      mul_lt_mul_of_pos_right this h4r
    rw [add_mul, div_mul_cancel₀ _ h4r.ne'] at h2
    linarith
  set P := section3ReflBox Q ρ 0 r
  have hPm : MeasurableSet P := (section3_refl_isOpen_box Q ρ 0 r).measurableSet
  have hP0 : volume P ≠ 0 := by
    refine (section3_refl_isOpen_box Q ρ 0 r).measure_ne_zero volume ⟨0, ?_⟩
    show ‖(Q 0).fst‖ < ρ ∧ |(Q 0).snd - 0| < r
    simp [hρ, hr]
  have hPt : volume P ≠ ⊤ := (section3_refl_box_volume_lt_top Q hr).ne
  have hlayer : ∀ k, ∫⁻ y in P, ‖w (section3ReflFold Q r (section3ReflLayerMap Q r M k y))‖ₑ ^
      (2 : ℝ) = ∫⁻ y in P, ‖w y‖ₑ ^ (2 : ℝ) := by
    intro k
    refine setLIntegral_congr_fun hPm (fun y hy => ?_)
    rw [(section3_slab_layer_fold Q hr M k hy).1]
  calc ∫⁻ z in section3ReflBox Q ρ 0 H, ‖w (section3ReflFold Q r z)‖ₑ ^ (2 : ℝ)
      ≤ ∑ k ∈ Finset.range (4 * M), ∫⁻ y in P,
          ‖w (section3ReflFold Q r (section3ReflLayerMap Q r M k y))‖ₑ ^ (2 : ℝ) :=
        section3_slab_column_lintegral Q hr hM _
    _ = ((4 * M : ℕ) : ℝ≥0∞) * ∫⁻ y in P, ‖w y‖ₑ ^ (2 : ℝ) := by
        rw [Finset.sum_congr rfl (fun k _ => hlayer k), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ = ((4 * M : ℕ) : ℝ≥0∞) * volume P * ((volume P)⁻¹ * ∫⁻ y in P, ‖w y‖ₑ ^ (2 : ℝ)) := by
        rw [mul_assoc, ← mul_assoc (volume P), ENNReal.mul_inv_cancel hP0 hPt, one_mul]
    _ ≤ volume (section3ReflBox Q ρ 0 (H + 6 * r)) *
          ((volume P)⁻¹ * ∫⁻ y in P, ‖w y‖ₑ ^ (2 : ℝ)) := by
        gcongr
        calc ((4 * M : ℕ) : ℝ≥0∞) * volume P ≤ volume (section3ReflBox Q ρ 0 (4 * r * M + r)) :=
              section3_slab_layers_volume Q M hr
          _ ≤ _ := by
              apply measure_mono
              intro z hz
              exact ⟨hz.1, hz.2.trans_le hM'⟩
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

end SlabL2

section SlabL2Ball

open PaperFormalization PaperFormalization.Section3

theorem section3_slab_l2_ball {n : ℕ} {Fh : Type*} [NormedAddCommGroup Fh]
    [InnerProductSpace ℝ Fh] (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ)) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R / 2) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwP : MemLp w 2 (volume.restrict (section3ReflBox Q 2 0 r)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : Metric.ball x 1 ⊆ section3ReflBox Q 2 0 (r + 1))
    (hwB : MemLp (fun z => w (section3ReflFold Q r z)) 2 (volume.restrict (Metric.ball x 1))) :
    (eLpNorm (fun z => w (section3ReflFold Q r z)) 2 (volume.restrict (Metric.ball x 1))).toReal ≤
      max 1 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 + 4 * R))).toReal *
        (section3AverageL2 (section3ReflBox Q 2 0 r) w).toReal := by
  set P := section3ReflBox Q 2 0 r with hPdef
  have hP0 : volume P ≠ 0 := by
    refine (section3_refl_isOpen_box Q 2 0 r).measure_ne_zero volume ⟨0, ?_⟩
    show ‖(Q 0).fst‖ < 2 ∧ |(Q 0).snd - 0| < r
    simp [hr]
  have hwA : MemLp w 2 ((volume P)⁻¹ • volume.restrict P) :=
    hwP.smul_measure (ENNReal.inv_ne_top.2 hP0)
  have hE : eLpNorm (fun z => w (section3ReflFold Q r z)) 2 (volume.restrict (Metric.ball x 1)) ^
      (2 : ℝ) ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 + 4 * R)) *
        section3AverageL2 P w ^ (2 : ℝ) := by
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hwB.aestronglyMeasurable
    have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hwA.aestronglyMeasurable
    simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h1 h2
    rw [h1, section3AverageL2, h2]
    calc ∫⁻ z in Metric.ball x 1, ‖w (section3ReflFold Q r z)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ z in section3ReflBox Q 2 0 (r + 1), ‖w (section3ReflFold Q r z)‖ₑ ^ (2 : ℝ) :=
          lintegral_mono_set hx
      _ ≤ volume (section3ReflBox Q 2 0 (r + 1 + 6 * r)) *
            ∫⁻ y, ‖w y‖ₑ ^ (2 : ℝ) ∂((volume P)⁻¹ • volume.restrict P) :=
          section3_slab_fold_lintegral Q (H := r + 1) two_pos hr (by linarith) w
      _ ≤ _ := by
          have hsub : section3ReflBox Q 2 0 (r + 1 + 6 * r) ⊆
              Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 + 4 * R) :=
            (section3_refl_box_subset_ball Q (ρ := 2) (by positivity)).trans
              (Metric.ball_subset_ball (by linarith))
          exact mul_le_mul' (measure_mono hsub) le_rfl
  have hat : section3AverageL2 P w ≠ ⊤ := hwA.eLpNorm_ne_top
  have hVt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 + 4 * R)) ≠ ⊤ :=
    measure_ball_lt_top.ne
  set VR := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 + 4 * R))).toReal with hVR
  set E := (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
    (volume.restrict (Metric.ball x 1))).toReal with hEdef
  set a := (section3AverageL2 P w).toReal with hadef
  have hreal : E ^ 2 ≤ VR * a ^ 2 := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hVt
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hat)) hE
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, Real.rpow_two,
      Real.rpow_two] at h
    exact h
  have hmax : 1 ≤ max 1 VR := le_max_left _ _
  have hsq : E ^ 2 ≤ (max 1 VR * a) ^ 2 := by
    calc E ^ 2 ≤ VR * a ^ 2 := hreal
      _ ≤ (max 1 VR) ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_self_pow₀ hmax two_ne_zero)) (sq_nonneg _)
      _ = (max 1 VR * a) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg
    (mul_nonneg (zero_le_one.trans hmax) ENNReal.toReal_nonneg) two_ne_zero).1 hsq

end SlabL2Ball

end PaperFormalization.Internal

end
