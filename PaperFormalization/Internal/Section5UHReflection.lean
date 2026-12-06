module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Section 5 (Lemma 5.5): coordinate reflection as a linear isometry -/

set_option autoImplicit false

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
@[expose] noncomputable def section5ReflE {m : ℕ} (j : Fin m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun p := p - (2 * p j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin m))
  map_add' p q := by
    ext k; by_cases hk : k = j <;> simp [hk] <;> ring
  map_smul' c p := by
    ext k; by_cases hk : k = j <;> simp [hk] <;> ring
  invFun p := p - (2 * p j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin m))
  left_inv p := by
    ext k; by_cases hk : k = j <;> simp [hk] <;> ring
  right_inv p := by
    ext k; by_cases hk : k = j <;> simp [hk] <;> ring
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = j <;> simp [hk] <;> ring

theorem section5ReflE_apply {m : ℕ} (j : Fin m) (p : EuclideanSpace ℝ (Fin m)) :
    section5ReflE j p = p - (2 * p j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin m)) := rfl

/-- the linear part of the reflection in the hyperplane `{(Q (x-a)).fst j = 0}`. -/
@[expose] noncomputable def section5ReflL {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (j : Fin (n - 1)) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  Q.trans ((LinearIsometryEquiv.withLpProdCongr 2 (section5ReflE j) (LinearIsometryEquiv.refl ℝ ℝ)).trans Q.symm)

theorem section5Refl_eq {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (j : Fin (n - 1)) (x : EuclideanSpace ℝ (Fin n)) :
    a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (x - a)).snd))
      = a + section5ReflL Q j (x - a) := by
  simp [section5ReflL, section5ReflE_apply]

theorem section5Refl_measurePreserving {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (j : Fin (n - 1)) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => a + section5ReflL Q j (x - a)) volume volume :=
  (measurePreserving_add_left volume a).comp
    ((section5ReflL Q j).measurePreserving.comp (measurePreserving_sub_right volume a))

theorem section5_odd_aux {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : MeasurePreserving f volume volume) (hfc : Continuous f)
    (S : Set (EuclideanSpace ℝ (Fin n))) (v w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hS : IsOpen S) (hSi : ∀ x, x ∈ S ↔ f x ∈ S)
    (hv : ContinuousOn v S) (hvw : v =ᵐ[volume.restrict S] w)
    (hw : ∀ᵐ x ∂volume.restrict S, w (f x) = -w x) : ∀ x ∈ S, v (f x) = -v x := by
  have hpre : f ⁻¹' S = S := Set.ext fun x => (hSi x).symm
  have hmp : MeasurePreserving f (volume.restrict S) (volume.restrict S) := by
    have := hf.restrict_preimage hS.measurableSet
    rwa [hpre] at this
  have h1 : (fun x => v (f x)) =ᵐ[volume.restrict S] fun x => w (f x) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hvw
  have h2 : (fun x => v (f x)) =ᵐ[volume.restrict S] fun x => -v x := by
    filter_upwards [h1, hw, hvw] with x a b c
    rw [a, b, c]
  refine Measure.eqOn_open_of_ae_eq h2 hS ?_ (hv.neg)
  exact hv.comp hfc.continuousOn (fun x hx => (hSi x).1 hx)

end PaperFormalization.Internal
