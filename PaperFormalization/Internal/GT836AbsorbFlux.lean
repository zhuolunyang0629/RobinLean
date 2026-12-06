module

public import PaperFormalization.Internal.GT836AbsorbRay
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Flux absorption: the flat flux identity

Fubini on vertical rays of the upper half ball: the flat flux `∫_T q ψ dμHE[n-1]` equals the
integral over the upper half ball of the divergence datum `-q(Px) ∂_jψ`. The volume of `ℝ^{m+1}` is
the product of `ℝ` (normal coordinate) and `ℝ^m` (plane), and `μHE[m]` on the plane is the image of
Lebesgue measure under an isometry. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

/-- Fubini on vertical rays: the flat flux is the divergence datum `-q(Px) e_j`. -/
theorem gt836V05b_flux_identity {n : ℕ} (j : Fin n) {r : ℝ} (hr : 0 < r)
    {q ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : ContinuousOn q (closure {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j = 0}))
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψB : tsupport ψ ⊆ Metric.ball 0 r) :
    (∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
        {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | x j = 0}) =
      ∫ x in {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r | 0 < x j},
        -q (WithLp.toLp 2 (fun i => if i = j then 0 else x i)) *
          fderiv ℝ ψ x (PiLp.single 2 j (1 : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.pos; omega⟩
  simp only [Nat.add_sub_cancel]
  set T : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r | x j = 0} with hT
  set W : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r | 0 < x j} with hW
  set P : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x => WithLp.toLp 2 (fun i => if i = j then 0 else x i) with hP
  set e : EuclideanSpace ℝ (Fin (m + 1)) := PiLp.single 2 j (1 : ℝ) with he
  set G : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => -q (P x) * fderiv ℝ ψ x e with hG
  have hcj : Continuous fun x : EuclideanSpace ℝ (Fin (m + 1)) => x j :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  have hTm : MeasurableSet T :=
    Metric.isOpen_ball.measurableSet.inter (isClosed_eq hcj continuous_const).measurableSet
  have hWm : MeasurableSet W :=
    Metric.isOpen_ball.measurableSet.inter (isOpen_lt continuous_const hcj).measurableSet
  have hGint : IntegrableOn G W := gt836V05b_datum_integrableOn j hq hψ hψc
  -- the measure-preserving vertical-ray parametrisation of `ℝ^{m+1}`
  let Φe : ℝ × (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
  have hΦ : MeasurePreserving Φe (volume.prod volume) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm.comp
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm
  have hΦapp : ∀ p : ℝ × (Fin m → ℝ), Φe p = WithLp.toLp 2 (Fin.insertNth j p.1 p.2) :=
    fun p => rfl
  have hrhs : (∫ x in W, G x) = ∫ y : Fin m → ℝ, ∫ t : ℝ,
      W.indicator G (WithLp.toLp 2 (Fin.insertNth j t y)) := by
    have hint : Integrable (fun p => W.indicator G (Φe p)) (volume.prod volume) :=
      (hΦ.integrable_comp_emb Φe.measurableEmbedding).2 ((integrable_indicator_iff hWm).2 hGint)
    rw [← integral_indicator hWm, ← hΦ.integral_comp' (W.indicator G), integral_prod_symm _ hint]
    rfl
  -- the plane measure
  set ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z => WithLp.toLp 2 (Fin.insertNth j 0 (WithLp.ofLp z)) with hι
  have hιi : Isometry ι := gt836V05b_isometry_insert j
  have hrange : T ⊆ range ι := by
    intro x hx
    refine ⟨WithLp.toLp 2 (Fin.removeNth j (WithLp.ofLp x)), ?_⟩
    have h0 : (0 : ℝ) = WithLp.ofLp x j := hx.2.symm
    simp only [ι]
    rw [h0, Fin.insertNth_self_removeNth]
  have hlhs : (∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure m :
        Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict T) =
      ∫ y : Fin m → ℝ, T.indicator (fun x => q x * ψ x) (WithLp.toLp 2 (Fin.insertNth j 0 y)) := by
    have hres : (Measure.euclideanHausdorffMeasure m :
          Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict T =
        ((Measure.euclideanHausdorffMeasure m :
          Measure (EuclideanSpace ℝ (Fin m))).map ι).restrict T := by
      rw [hιi.map_euclideanHausdorffMeasure, Measure.restrict_restrict hTm,
        inter_eq_left.2 hrange]
    rw [hres, ← integral_indicator hTm,
      hιi.isClosedEmbedding.measurableEmbedding.integral_map,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm.integral_comp']
    rfl
  rw [hlhs]
  change _ = ∫ x in W, G x
  rw [hrhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  -- one vertical ray
  set a : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.insertNth j 0 y) with ha
  have hΦt : ∀ t : ℝ, (WithLp.toLp 2 (Fin.insertNth j t y) : EuclideanSpace ℝ (Fin (m + 1))) =
      a + t • e := fun t => gt836V05b_insert_eq_add j t y
  have hPt : ∀ t : ℝ, P (a + t • e) = a := by
    intro t
    rw [← hΦt]
    exact gt836V05b_proj_insert j t y
  have haj : a j = 0 := by simp [a]
  have hcoord : ∀ t : ℝ, (a + t • e) j = t := by
    intro t
    simp [e, haj]
  simp only [hΦt, zero_smul, add_zero]
  by_cases haB : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r
  · have haT : a ∈ T := ⟨haB, haj⟩
    have hray : ∀ t : ℝ, W.indicator G (a + t • e) =
        (Ioi (0 : ℝ)).indicator (fun t => -q a * fderiv ℝ ψ (a + t • e) e) t := by
      intro t
      by_cases ht : 0 < t
      · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
        by_cases hB : a + t • e ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r
        · rw [indicator_of_mem (show a + t • e ∈ W from ⟨hB, by rw [hcoord]; exact ht⟩)]
          simp only [G, hPt]
        · rw [indicator_of_notMem (show a + t • e ∉ W from fun h => hB h.1),
            fderiv_of_notMem_tsupport ℝ (fun h => hB (hψB h))]
          simp
      · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
          indicator_of_notMem (show a + t • e ∉ W from fun h => ht (by rw [← hcoord t]; exact h.2))]
    simp only [hray]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      gt836V05b_ray_ftc j hr hψ hψB a haj, indicator_of_mem haT]
    ring
  · have hzero : ∀ t : ℝ, W.indicator G (a + t • e) = 0 := by
      intro t
      refine indicator_of_notMem (show a + t • e ∉ W from fun h => haB ?_) _
      have h1 : a + t • e ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r := h.1
      rw [mem_ball_zero_iff] at h1 ⊢
      rw [← hPt t]
      exact (gt836V05b_norm_proj_le j _).trans_lt h1
    simp only [hzero, integral_zero]
    exact indicator_of_notMem (show a ∉ T from fun h => haB h.1) _

end PaperFormalization.Internal

end
