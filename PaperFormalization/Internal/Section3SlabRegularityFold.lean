module

public import PaperFormalization.Internal.Section3PeriodicReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # Slab regularity: the fold, its sign isometry, and layer facts -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabFold

variable {n : ℕ} {Fh : Type*} [NormedAddCommGroup Fh] [InnerProductSpace ℝ Fh]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ))

/-- Parity index of the sign `σ` of the fold at `z`. -/
@[expose] noncomputable def section3SlabParity (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℕ :=
  if section3ReflSigma r (Q z).snd = 1 then 0 else 1

/-- The vertical flip by the sign `σ` of the fold at `z`, as a linear isometry. -/
@[expose] noncomputable def section3SlabIso (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  section3ReflIso Q (section3SlabParity Q r z)

theorem section3_slab_flipBy_eq (r : ℝ) (z v : EuclideanSpace ℝ (Fin n)) :
    section3ReflFlipBy Q (section3ReflSigma r (Q z).snd) v = section3SlabIso Q r z v := by
  unfold section3SlabIso section3SlabParity
  split_ifs with h
  · rw [h]
    simpa using section3_refl_flipBy_layer Q 0 v
  · have hs : section3ReflSigma r (Q z).snd = -1 := by
      unfold section3ReflSigma at h ⊢
      split_ifs at h ⊢
      · exact absurd rfl h
      · rfl
    rw [hs]
    simpa using section3_refl_flipBy_layer Q 1 v

theorem section3_slab_iso_snd (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    (Q (section3ReflIso Q k v)).snd = (-1 : ℝ) ^ k * (Q v).snd := by
  rw [section3_refl_iso_apply, section3_refl_snd_add]
  ring

theorem section3_slab_iso_iso (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    section3ReflIso Q k (section3ReflIso Q k v) = v := by
  rw [section3_refl_iso_apply Q k (section3ReflIso Q k v), section3_slab_iso_snd,
    section3_refl_iso_apply, add_assoc, ← add_smul]
  have h := section3_refl_neg_one_pow_sq k
  have h0 : ((-1 : ℝ) ^ k - 1) * (Q v).snd + ((-1 : ℝ) ^ k - 1) * ((-1 : ℝ) ^ k * (Q v).snd) = 0 := by
    linear_combination (Q v).snd * h
  rw [h0, zero_smul, add_zero]

theorem section3_slab_slabIso_iso (r : ℝ) (z v : EuclideanSpace ℝ (Fin n)) :
    section3SlabIso Q r z (section3SlabIso Q r z v) = v :=
  section3_slab_iso_iso Q _ v

theorem section3_slab_fold_fst (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (Q (section3ReflFold Q r z)).fst = (Q z).fst := by
  rw [section3ReflFold, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst]

theorem section3_slab_fold_snd (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (Q (section3ReflFold Q r z)).snd = section3ReflTau r (Q z).snd := by
  rw [section3ReflFold, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_snd]

theorem section3_slab_fold_sub (r : ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (h : (Q x).snd = (Q y).snd) :
    section3ReflFold Q r x - section3ReflFold Q r y = x - y := by
  rw [section3ReflFold, section3ReflFold, section3_refl_symm_toLp, section3_refl_symm_toLp, h]
  abel

theorem section3_slab_tau_of_abs_lt {r t : ℝ} (hr : 0 < r) (ht : |t| < r) :
    section3ReflTau r t = t ∧ section3ReflSigma r t = 1 := by
  have hq : section3ReflQ r t = t := by simpa using section3_refl_Q_even hr ht 0
  have hle : t ≤ r := (abs_lt.1 ht).2.le
  simp only [section3ReflTau, section3ReflSigma, hq, if_pos hle, and_self]

theorem section3_slab_fold_of_abs_lt {r : ℝ} (hr : 0 < r) {z : EuclideanSpace ℝ (Fin n)}
    (hz : |(Q z).snd| < r) :
    section3ReflFold Q r z = z ∧ ∀ v, section3SlabIso Q r z v = v := by
  obtain ⟨h1, h2⟩ := section3_slab_tau_of_abs_lt hr hz
  refine ⟨?_, fun v => ?_⟩
  · rw [section3ReflFold, h1, section3_refl_symm_toLp, sub_self, zero_smul, add_zero]
  · rw [← section3_slab_flipBy_eq, h2, section3ReflFlipBy, one_mul, section3_refl_symm_toLp,
      sub_self, zero_smul, add_zero]

/-- Same-height points have the same fold membership in the slab. -/
theorem section3_slab_fold_mem_iff {r : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : (Q x).snd = (Q y).snd) (hx : ‖(Q x).fst‖ < 2) (hy : ‖(Q y).fst‖ < 2) :
    section3ReflFold Q r x ∈ section3ReflBox Q 2 0 r ↔
      section3ReflFold Q r y ∈ section3ReflBox Q 2 0 r := by
  simp only [section3ReflBox, mem_setOf_eq, section3_slab_fold_fst, section3_slab_fold_snd, h,
    hx, hy, true_and]

/-- Almost every point of a column folds into the open slab. -/
theorem section3_slab_ae_fold_mem {ρ r H : ℝ} (hr : 0 < r) (hrH : r ≤ H) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), z ∈ section3ReflBox Q ρ 0 H →
      section3ReflFold Q r z ∈ section3ReflBox Q ρ 0 r := by
  obtain ⟨M, hM'⟩ := exists_nat_ge ((H + r) / (4 * r))
  have h4r : 0 < 4 * r := by positivity
  have hM : H + r ≤ 4 * r * M := by
    rw [div_le_iff₀ h4r] at hM'
    linarith
  filter_upwards [section3_refl_ae_cover Q (ρ := ρ) hr hM] with z hz hzC
  obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 (hz hzC)
  set y := (section3ReflLayerHomeo Q r M k).symm z with hy
  have hzy : section3ReflLayerMap Q r M k y = z := by
    rw [← section3_refl_layerHomeo_coe, hy, Homeomorph.apply_symm_apply]
  have hyP : y ∈ section3ReflBox Q ρ 0 r := by
    rw [← section3_refl_layerMap_preimage Q ρ r M k, mem_preimage, hzy]
    exact hk
  have hy' : |(Q y).snd| < r := by
    have := hyP.2
    rwa [sub_zero] at this
  rw [← hzy, (section3_refl_fold_layer Q hr M k hy').1]
  exact hyP

end SlabFold


section SlabMeas

variable {n : ℕ} {Fh : Type*} [NormedAddCommGroup Fh] [InnerProductSpace ℝ Fh]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (Fh × ℝ))

/-- On the `k`-th layer the fold returns to the slab point and the flip is the `k`-th layer
isometry. -/
theorem section3_slab_layer_fold {r : ℝ} (hr : 0 < r) (M k : ℕ) {ρ : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ section3ReflBox Q ρ 0 r) :
    section3ReflFold Q r (section3ReflLayerMap Q r M k y) = y ∧
      ∀ v, section3SlabIso Q r (section3ReflLayerMap Q r M k y) v = section3ReflIso Q k v := by
  have hy' : |(Q y).snd| < r := by
    have := hy.2
    rwa [sub_zero] at this
  obtain ⟨h1, h2⟩ := section3_refl_fold_layer Q hr M k hy'
  exact ⟨h1, fun v => by rw [← section3_slab_flipBy_eq, h2, section3_refl_flipBy_layer]⟩

/-- A function on a column is a.e. strongly measurable if each of its layer pull-backs agrees on
the slab with an a.e. strongly measurable function. -/
theorem section3_slab_aesm_column {V : Type*} [NormedAddCommGroup V] {ρ r H : ℝ} (hr : 0 < r)
    (g : EuclideanSpace ℝ (Fin n) → V) (φ : ℕ → EuclideanSpace ℝ (Fin n) → V)
    (hφ : ∀ k, AEStronglyMeasurable (φ k) (volume.restrict (section3ReflBox Q ρ 0 r)))
    (hgφ : ∀ M k, ∀ y ∈ section3ReflBox Q ρ 0 r, g (section3ReflLayerMap Q r M k y) = φ k y) :
    AEStronglyMeasurable g (volume.restrict (section3ReflBox Q ρ 0 H)) := by
  obtain ⟨M, hM'⟩ := exists_nat_ge ((H + r) / (4 * r))
  have h4r : 0 < 4 * r := by positivity
  have hM : H + r ≤ 4 * r * M := by
    rw [div_le_iff₀ h4r] at hM'
    linarith
  have hPm : MeasurableSet (section3ReflBox Q ρ 0 r) :=
    (section3_refl_isOpen_box Q ρ 0 r).measurableSet
  rw [← memLp_zero_iff_aestronglyMeasurable]
  refine section3_refl_memLp_column Q hr hM g (fun k _ => ?_)
  rw [memLp_zero_iff_aestronglyMeasurable]
  refine (hφ k).congr ?_
  filter_upwards [ae_restrict_mem hPm] with y hy
  exact (hgφ M k y hy).symm

end SlabMeas

end PaperFormalization.Internal

end
