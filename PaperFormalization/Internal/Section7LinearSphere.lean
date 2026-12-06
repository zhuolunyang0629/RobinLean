module

public import PaperFormalization.Internal.GT836NormalizedFrame
public import PaperFormalization.Internal.GraphMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! # Section 7, Lemma 7.3: coordinate frames and null equators

`section7_linear_frame`: for every coordinate `j` there is a linear isometry
`K: ℝ^{n-1} × ℝ ≃ ℝⁿ` with `(K (y, t)) j = t` (the GT 8.36 frame composed with a coordinate swap).
`section7_linear_sphere_equator_null`: the equator `∂B_r(c) ∩ {x_j = c_j}` is `H^{n-1}`-null (it is the
graph of `0` over a sphere of `ℝ^{n-1}`, which is Lebesgue-null). -/

set_option autoImplicit false

public section

open MeasureTheory Set Metric

namespace PaperFormalization.Internal

/-- A coordinate frame with distinguished coordinate `j`. -/
theorem section7_linear_frame {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    ∃ K : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t := by
  obtain ⟨j₀, K, hK, -⟩ := gt836_frame n hn
  refine ⟨K.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j₀ j)), fun y t => ?_⟩
  have e : (K.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j₀ j)))
      (WithLp.toLp 2 (y, t)) j = K (WithLp.toLp 2 (y, t)) (Equiv.swap j₀ j j) := rfl
  rw [e, Equiv.swap_apply_right]
  exact hK y t

/-- In a frame, the distinguished coordinate of `x` is the second component of `K⁻¹ x`. -/
theorem section7_linear_frame_snd {n : ℕ} {j : Fin n}
    {K : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hK : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (x : EuclideanSpace ℝ (Fin n)) : (K.symm x).snd = x j := by
  have h := hK (K.symm x).fst (K.symm x).snd
  have e : WithLp.toLp 2 ((K.symm x).fst, (K.symm x).snd) = K.symm x := rfl
  rw [e, K.apply_symm_apply] at h
  exact h.symm

/-- The equator of a sphere orthogonal to a coordinate axis is `H^{n-1}`-null. -/
theorem section7_linear_sphere_equator_null {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
      (sphere c r ∩ {x | x j = c j}) = 0 := by
  obtain ⟨K, hK⟩ := section7_linear_frame hn j
  haveI : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have hsub : sphere c r ∩ {x | x j = c j} ⊆
      (fun y => c + K.symm.symm (WithLp.toLp 2 (y, (fun _ : EuclideanSpace ℝ (Fin (n - 1)) =>
        (0 : ℝ)) y))) '' sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) r := by
    rintro x ⟨hx1, hx2⟩
    set p := K.symm (x - c) with hp
    have hsnd : p.snd = 0 := by
      rw [hp, section7_linear_frame_snd hK (x - c)]
      simp only [PiLp.sub_apply]
      exact sub_eq_zero.mpr hx2
    have hpe : WithLp.toLp 2 (p.fst, (0 : ℝ)) = p := by
      rw [← hsnd]
      rfl
    have hnorm : ‖p‖ = r := by
      rw [hp, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      exact mem_sphere.mp hx1
    have hsq := WithLp.prod_norm_sq_eq_of_L2 p
    rw [hnorm, hsnd, norm_zero] at hsq
    have hr : 0 ≤ r := hnorm ▸ norm_nonneg p
    refine ⟨p.fst, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      have h2 : ‖p.fst‖ ^ 2 = r ^ 2 := by linarith
      exact (sq_eq_sq₀ (norm_nonneg _) hr).mp h2
    · simp only [LinearIsometryEquiv.symm_symm]
      rw [hpe, hp, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]
  have hle := euclideanHausdorffMeasure_graph_image_le_volume (n - 1) c K.symm
    (φ := fun _ : EuclideanSpace ℝ (Fin (n - 1)) => (0 : ℝ))
    (s := sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) r) (LipschitzWith.const 0).lipschitzOnWith
  rw [Measure.addHaar_sphere, mul_zero] at hle
  exact le_antisymm ((measure_mono hsub).trans hle) (by simp)

end PaperFormalization.Internal

end
