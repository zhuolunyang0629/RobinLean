module

public import PaperFormalization.Internal.Section3PeriodicReflectionSlab
public import PaperFormalization.Internal.Section3PeriodicReflectionTests
public import PaperFormalization.Internal.Section3PeriodicReflectionAlgebra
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

/-! # The weak-gradient half of R1: the even periodic fold of an H¹ function on the slab is H¹ on every
finite column, with the vertically signed folded gradient. -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section Main

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (F × ℝ))

/-- The `k`-th layer term of the weak-gradient identity, pulled back to the slab. -/
@[expose] noncomputable def section3ReflH1Term (r : ℝ) (M k : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  φ (section3ReflLayerMap Q r M k y) * inner ℝ v (section3ReflIso Q k (Dw y)) +
    fderiv ℝ φ (section3ReflLayerMap Q r M k y) v * w y

/-- The pulled-back weak-gradient identity: the layer terms sum to zero on the slab. -/
theorem section3_refl_h1_layers {ρ r H : ℝ} {M : ℕ} (hr : 0 < r) (hH : 0 < H)
    (hM : H + r ≤ 4 * r * M) (Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hP : (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = section3ReflBox Q ρ 0 r)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : Sobolev.has_weak_gradient_on Pₒ w Dw)
    (hwL : MemLp w 2 (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))))
    (hDL : MemLp Dw 2 (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))))
    (v : EuclideanSpace ℝ (Fin n)) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ section3ReflBox Q ρ 0 H) :
    ∫ y in section3ReflBox Q ρ 0 r,
      ∑ k ∈ Finset.range (4 * M), section3ReflH1Term Q r M k φ v w Dw y = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφ0 : ∀ z, H ≤ |(Q z).snd| → φ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hzt
    have h := (hφs hzt).2
    rw [sub_zero] at h
    linarith
  have hφA : tsupport φ ⊆ {z | ‖(Q z).fst‖ < ρ} := fun z hz => (hφs hz).1
  have hwP : MemLp w 2 (volume.restrict (section3ReflBox Q ρ 0 r)) := hP ▸ hwL
  have hDP : MemLp Dw 2 (volume.restrict (section3ReflBox Q ρ 0 r)) := hP ▸ hDL
  have : IsFiniteMeasure (volume.restrict (section3ReflBox Q ρ 0 r)) :=
    isFiniteMeasure_restrict.mpr (section3_refl_box_volume_lt_top Q hr).ne
  have hvh : (Q (v - (Q v).snd • section3ReflUp Q)).snd = 0 := by
    rw [sub_eq_add_neg, ← neg_smul, section3_refl_snd_add]
    ring
  -- horizontal part
  have hZc := section3_refl_sum_contDiff Q r M (fun _ => 1) hφ
  have hZs := section3_refl_sum_hasCompactSupport Q r M (fun _ => 1) hcφ
  have hZ := section3_refl_slab_ibp Q hr Pₒ hP hw hwL hDL (v - (Q v).snd • section3ReflUp Q)
    hZc hZs (section3_refl_sum_tsupport Q M (fun _ => 1) hφA) le_rfl
    (fun z _ => le_of_eq (by rw [hvh, zero_mul, abs_zero, zero_mul]))
  -- vertical part
  have hΨc := section3_refl_sum_contDiff Q r M (fun k => (-1 : ℝ) ^ k) hφ
  have hΨs := section3_refl_sum_hasCompactSupport Q r M (fun k => (-1 : ℝ) ^ k) hcφ
  obtain ⟨LΨ, hLΨ⟩ := gt836Reflection_test_lipschitz (hΨc.of_le (by simp)) hΨs
  have hΨ := section3_refl_slab_ibp Q hr Pₒ hP hw hwL hDL (section3ReflUp Q)
    hΨc hΨs (section3_refl_sum_tsupport Q M (fun k => (-1 : ℝ) ^ k) hφA) LΨ.coe_nonneg
    (fun z hz => by
      rw [section3_refl_up_snd, one_mul]
      have hz' : |(Q z).snd| < r := by
        have := hz.2
        rwa [sub_zero] at this
      exact section3_refl_face_bound Q hr hLΨ
        (fun y hy => section3_refl_sum_face Q hr hH hM hφ0 y hy) z hz')
  rw [hP] at hZ hΨ
  have hXi := section3_refl_pair_integrable hwP hDP (v - (Q v).snd • section3ReflUp Q)
    (hZc.of_le (by simp)) hZs
  have hYi := section3_refl_pair_integrable hwP hDP (section3ReflUp Q) (hΨc.of_le (by simp)) hΨs
  have hid : ∀ y, ∑ k ∈ Finset.range (4 * M), section3ReflH1Term Q r M k φ v w Dw y =
      (section3ReflSum Q r M (fun _ => 1) φ y *
          inner ℝ (v - (Q v).snd • section3ReflUp Q) (Dw y) +
        fderiv ℝ (section3ReflSum Q r M (fun _ => 1) φ) y
          (v - (Q v).snd • section3ReflUp Q) * w y) +
      (Q v).snd * (section3ReflSum Q r M (fun k => (-1 : ℝ) ^ k) φ y *
          inner ℝ (section3ReflUp Q) (Dw y) +
        fderiv ℝ (section3ReflSum Q r M (fun k => (-1 : ℝ) ^ k) φ) y (section3ReflUp Q) * w y) := by
    intro y
    rw [section3_refl_sum_fderiv Q r M _ hφ1, section3_refl_sum_fderiv Q r M _ hφ1]
    simp only [section3ReflSum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [section3ReflH1Term]
    linear_combination section3_refl_term_split Q k
      (fderiv ℝ φ (section3ReflLayerMap Q r M k y)) (φ (section3ReflLayerMap Q r M k y)) (w y) v
      (Dw y)
  have e0 : ∫ y in section3ReflBox Q ρ 0 r,
      ∑ k ∈ Finset.range (4 * M), section3ReflH1Term Q r M k φ v w Dw y =
      ∫ y in section3ReflBox Q ρ 0 r,
        ((section3ReflSum Q r M (fun _ => 1) φ y *
            inner ℝ (v - (Q v).snd • section3ReflUp Q) (Dw y) +
          fderiv ℝ (section3ReflSum Q r M (fun _ => 1) φ) y
            (v - (Q v).snd • section3ReflUp Q) * w y) +
        (Q v).snd * (section3ReflSum Q r M (fun k => (-1 : ℝ) ^ k) φ y *
            inner ℝ (section3ReflUp Q) (Dw y) +
          fderiv ℝ (section3ReflSum Q r M (fun k => (-1 : ℝ) ^ k) φ) y (section3ReflUp Q) *
            w y)) :=
    integral_congr_ae (ae_of_all _ hid)
  have e1 := integral_add hXi (hYi.const_mul (Q v).snd)
  have e2 := integral_const_mul (μ := volume.restrict (section3ReflBox Q ρ 0 r)) (Q v).snd
    (fun y => section3ReflSum Q r M (fun k => (-1 : ℝ) ^ k) φ y *
            inner ℝ (section3ReflUp Q) (Dw y) +
          fderiv ℝ (section3ReflSum Q r M (fun k => (-1 : ℝ) ^ k) φ) y (section3ReflUp Q) *
            w y)
  rw [e0, e1, e2, hZ, hΨ]
  ring

/-- The weak-gradient half of R1. -/
theorem section3_refl_weak_gradient {ρ r H : ℝ} {M : ℕ} (hr : 0 < r) (hH : 0 < H)
    (hM : H + r ≤ 4 * r * M) (Pₒ Cₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hP : (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = section3ReflBox Q ρ 0 r)
    (hC : (Cₒ : Set (EuclideanSpace ℝ (Fin n))) = section3ReflBox Q ρ 0 H)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : Sobolev.has_weak_gradient_on Pₒ w Dw)
    (hwL : MemLp w 2 (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))))
    (hDL : MemLp Dw 2 (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))))
    (hwC : MemLp (fun z => w (section3ReflFold Q r z)) 2
      (volume.restrict (Cₒ : Set (EuclideanSpace ℝ (Fin n)))))
    (hGC : MemLp (fun z => section3ReflFlipBy Q (section3ReflSigma r (Q z).snd)
      (Dw (section3ReflFold Q r z))) 2 (volume.restrict (Cₒ : Set (EuclideanSpace ℝ (Fin n))))) :
    Sobolev.has_weak_gradient_on Cₒ (fun z => w (section3ReflFold Q r z))
      (fun z => section3ReflFlipBy Q (section3ReflSigma r (Q z).snd)
        (Dw (section3ReflFold Q r z))) := by
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hwC.locallyIntegrable one_le_two),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hGC.locallyIntegrable one_le_two), ?_⟩
  intro v φ
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  have hφs : tsupport φ ⊆ section3ReflBox Q ρ 0 H := hC ▸ φ.tsupport_subset
  have hPmeas : MeasurableSet (section3ReflBox Q ρ 0 r) :=
    (section3_refl_isOpen_box Q ρ 0 r).measurableSet
  have hwP : MemLp w 2 (volume.restrict (section3ReflBox Q ρ 0 r)) := hP ▸ hwL
  have hDP : MemLp Dw 2 (volume.restrict (section3ReflBox Q ρ 0 r)) := hP ▸ hDL
  have : IsFiniteMeasure (volume.restrict (section3ReflBox Q ρ 0 r)) :=
    isFiniteMeasure_restrict.mpr (section3_refl_box_volume_lt_top Q hr).ne
  have : IsFiniteMeasure (volume.restrict (Cₒ : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr (by rw [hC]; exact (section3_refl_box_volume_lt_top Q hH).ne)
  have hwi : Integrable w (volume.restrict (section3ReflBox Q ρ 0 r)) := hwP.integrable one_le_two
  have hdc : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hds : HasCompactSupport (fun z => fderiv ℝ φ z v) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) (by simp)
  have hTi : ∀ k, Integrable (section3ReflH1Term Q r M k φ v w Dw)
      (volume.restrict (section3ReflBox Q ρ 0 r)) := by
    intro k
    have h1 : Integrable (fun y => inner ℝ v (section3ReflIso Q k (Dw y)))
        (volume.restrict (section3ReflBox Q ρ 0 r)) :=
      ((hDP.continuousLinearMap_comp ((section3ReflIso Q k).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).integrable one_le_two).const_inner v
    exact (h1.mul_of_top_right
      (section3_refl_layer_memLp_top Q r M k φ.continuous φ.hasCompactSupport)).add
      (hwi.mul_of_top_right (section3_refl_layer_memLp_top Q r M k hdc hds))
  have hpt : ∀ k, ∀ y ∈ section3ReflBox Q ρ 0 r,
      φ (section3ReflLayerMap Q r M k y) * inner ℝ v (section3ReflFlipBy Q
        (section3ReflSigma r (Q (section3ReflLayerMap Q r M k y)).snd)
        (Dw (section3ReflFold Q r (section3ReflLayerMap Q r M k y)))) +
      fderiv ℝ φ (section3ReflLayerMap Q r M k y) v *
        w (section3ReflFold Q r (section3ReflLayerMap Q r M k y)) =
      section3ReflH1Term Q r M k φ v w Dw y := by
    intro k y hy
    have hy' : |(Q y).snd| < r := by
      have := hy.2
      rwa [sub_zero] at this
    obtain ⟨h1, h2⟩ := section3_refl_fold_layer Q hr M k hy'
    rw [h1, h2, section3_refl_flipBy_layer, section3ReflH1Term]
  have key : ∫ z in (Cₒ : Set (EuclideanSpace ℝ (Fin n))),
      (φ z * inner ℝ v (section3ReflFlipBy Q (section3ReflSigma r (Q z).snd)
        (Dw (section3ReflFold Q r z))) + fderiv ℝ φ z v * w (section3ReflFold Q r z)) = 0 := by
    rw [hC, section3_refl_integral_column Q hr hM]
    · rw [Finset.sum_congr rfl (fun k _ => setIntegral_congr_fun hPmeas (hpt k)),
        ← integral_finsetSum _ (fun k _ => hTi k)]
      exact section3_refl_h1_layers Q hr hH hM Pₒ hP hw hwL hDL v φ.contDiff
        φ.hasCompactSupport hφs
    · intro z hz
      have hzt : z ∉ tsupport φ := fun h => hz (hφs h)
      simp only [image_eq_zero_of_notMem_tsupport hzt, fderiv_of_notMem_tsupport ℝ hzt,
        zero_mul, ContinuousLinearMap.zero_apply, add_zero]
    · intro k _
      refine (hTi k).congr ?_
      filter_upwards [ae_restrict_mem hPmeas] with y hy
      exact (hpt k y hy).symm
  let Lf := fun x => φ x * inner ℝ v (section3ReflFlipBy Q (section3ReflSigma r (Q x).snd)
    (Dw (section3ReflFold Q r x)))
  let Rf := fun x => fderiv ℝ φ x v * w (section3ReflFold Q r x)
  have hlB : IntegrableOn Lf (Cₒ : Set (EuclideanSpace ℝ (Fin n))) :=
    ((hGC.integrable one_le_two).const_inner v).mul_of_top_right
      (φ.continuous.memLp_top_of_hasCompactSupport φ.hasCompactSupport _)
  have hrB : IntegrableOn Rf (Cₒ : Set (EuclideanSpace ℝ (Fin n))) :=
    (hwC.integrable one_le_two).mul_of_top_right
      (gt836Reflection_test_direction_memLp v hφ1 φ.hasCompactSupport _)
  have hzero : (∫ x in (Cₒ : Set (EuclideanSpace ℝ (Fin n))), Lf x) +
      ∫ x in (Cₒ : Set (EuclideanSpace ℝ (Fin n))), Rf x = 0 := by
    rw [← integral_add hlB hrB]
    exact key
  have hleft : (∫ x in (Cₒ : Set (EuclideanSpace ℝ (Fin n))), Lf x) = ∫ x, Lf x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [Lf, φ.zero_on_compl hx, Pi.zero_apply, zero_mul]
  have hDφ (x : EuclideanSpace ℝ (Fin n)) :
      (TestFunction.lineDerivCLM ℝ v φ : TestFunction Cₒ ℝ ⊤) x = fderiv ℝ φ x v := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ le_top]
  have hright : (∫ x in (Cₒ : Set (EuclideanSpace ℝ (Fin n))), Rf x) = ∫ x, Rf x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hh := (TestFunction.lineDerivCLM ℝ v φ : TestFunction Cₒ ℝ ⊤).zero_on_compl hx
    simp only [hDφ] at hh
    simp only [Rf, hh, Pi.zero_apply, zero_mul]
  rw [hleft, hright] at hzero
  simpa only [Lf, Rf, hDφ] using eq_neg_of_add_eq_zero_left hzero

end Main

end PaperFormalization.Internal
