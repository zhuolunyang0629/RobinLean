module

public import PaperFormalization.Internal.Section7LinearNodeStatements
public import PaperFormalization.Internal.Section7LinearReflBasic
public import PaperFormalization.Internal.H1SmoothDensity
public import PaperFormalization.Internal.H1Representative
public import PaperFormalization.Internal.Section2AdequacyHelpers
public import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic.Linarith

/-! # Section 7, Lemma 7.3: the boundary trace commutes with the reflection

Composition with `R` is a continuous linear map of `H¹(W)` (rigid-motion invariance of weak gradients) and of
`L²(H^{n-1}⌊∂W)` (isometry invariance of the Hausdorff measure, `R(∂W) = ∂W`). Both `Tr ∘ (· ∘ R)` and
`(· ∘ R) ∘ Tr` agree with `φ ∘ R` on the dense range of smooth compactly supported functions. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ContDiff

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- The scaled reflection `u ↦ s · u ∘ R` as a continuous linear map on `H¹(W)`. -/
theorem section7_linear_exists_refl_clm {n : ℕ} (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (W : Set (EuclideanSpace ℝ (Fin n)))) (s : ℝ) :
    ∃ C : ↥(h1_subspace W) →L[ℝ] ↥(h1_subspace W), ∀ u,
      ((C u).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (W : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x => s * (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) (gt836ReflectionIsometry j x)) ∧
      ((C u).val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
        (W : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x => s • (gt836ReflectionIsometry j).symm
          ((u.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
            (gt836ReflectionIsometry j x))) := by
  let R := gt836ReflectionIsometry j
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))
  have hmp : MeasurePreserving R μ μ :=
    section7_linear_refl_measurePreserving j W.isOpen.measurableSet hWR
  let S₀ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (Lp.compMeasurePreservingₗᵢ ℝ R hmp).toContinuousLinearMap
  let S' : Lp (EuclideanSpace ℝ (Fin n)) 2 μ →ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℝ R hmp
  let Rl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    R.symm.toLinearIsometry.toContinuousLinearMap
  let G₀ : Lp (EuclideanSpace ℝ (Fin n)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 2 μ :=
    (Rl.compLpL 2 μ).comp S'.toContinuousLinearMap
  let S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := s • S₀
  let G : Lp (EuclideanSpace ℝ (Fin n)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 2 μ := s • G₀
  have hS (f : Lp ℝ 2 μ) : (S f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] fun x => s * f (R x) := by
    change ((s • S₀) f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] _
    rw [ContinuousLinearMap.smul_apply]
    filter_upwards [Lp.coeFn_smul s (S₀ f), Lp.coeFn_compMeasurePreserving f hmp] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    exact congrArg (s * ·) h2
  have hG (g : Lp (EuclideanSpace ℝ (Fin n)) 2 μ) :
      (G g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μ]
        fun x => s • R.symm (g (R x)) := by
    change ((s • G₀) g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μ] _
    rw [ContinuousLinearMap.smul_apply]
    filter_upwards [Lp.coeFn_smul s (G₀ g), Rl.coeFn_compLpL (p := 2) (μ := μ) (S' g),
      Lp.coeFn_compMeasurePreserving g hmp] with x h0 h1 h2
    rw [h0, Pi.smul_apply]
    refine congrArg (s • ·) ?_
    change (Rl.compLpL 2 μ (S' g) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = _
    rw [h1]
    exact congrArg R.symm h2
  have hS₀n : ‖S₀‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hG₀n : ‖G₀‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖Rl.compLpL 2 μ‖ * ‖S'.toContinuousLinearMap‖ ≤ 1 * 1 :=
          mul_le_mul ((Rl.norm_compLpL_le).trans (LinearIsometry.norm_toContinuousLinearMap_le _))
            (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hSb (f : Lp ℝ 2 μ) : ‖S f‖ ≤ |s| * ‖f‖ :=
    (S.le_opNorm f).trans (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_smul_le s S₀).trans
      (by rw [Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg s) hS₀n)) (norm_nonneg _))
  have hGb (g : Lp (EuclideanSpace ℝ (Fin n)) 2 μ) : ‖G g‖ ≤ |s| * ‖g‖ :=
    (G.le_opNorm g).trans (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_smul_le s G₀).trans
      (by rw [Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg s) hG₀n)) (norm_nonneg _))
  let L := ((S.toLinearMap.prodMap G.toLinearMap).withLpMap 2).comp
    (h1_subspace W).toSubmodule.subtype
  have hW' := section7_linear_refl_image j hWR
  have hL (u : h1_subspace W) : has_weak_gradient_on W (L u).fst (L u).snd := by
    have hrig := (section2_rigid_weak_gradient n R 0 W W hW' u.val.fst u.val.snd).mp u.property
    simp only [add_zero] at hrig
    exact (has_weak_gradient_on_congr_ae (hS u.val.fst).symm (hG u.val.snd).symm).mp
      (has_weak_gradient_on_smul s hrig)
  let C₀ := L.codRestrict (h1_subspace W).toSubmodule hL
  have hb (u : h1_subspace W) : ‖C₀ u‖ ≤ |s| * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg s) (norm_nonneg _))).mp
    change ‖L u‖ ^ 2 ≤ (|s| * ‖u.val‖) ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hSb u.val.fst) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hGb u.val.snd) 2
    rw [mul_pow] at h1 h2
    change ‖S u.val.fst‖ ^ 2 + ‖G u.val.snd‖ ^ 2 ≤ |s| ^ 2 * (‖u.val.fst‖ ^ 2 + ‖u.val.snd‖ ^ 2)
    linarith
  exact ⟨C₀.mkContinuous |s| hb, fun u => ⟨hS u.val.fst, hG u.val.snd⟩⟩

/-- Two `H¹` elements with a.e. equal first components coincide. -/
theorem section7_linear_h1_eq_of_fst {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (v w : ↥(h1_subspace W))
    (h : (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (W : Set (EuclideanSpace ℝ (Fin n)))] w.val.fst) : v = w := by
  have hs : v.val.fst = w.val.fst := Lp.ext h
  have hweak : has_weak_gradient_on W v.val.fst w.val.snd :=
    (has_weak_gradient_on_congr_ae h.symm (ae_eq_refl _)).mp w.property
  have hg := lp_eq_of_has_weak_gradient_on v.val.fst v.property hweak
  exact Subtype.ext ((WithLp.ofLp_injective 2) (Prod.ext hs hg))

/-- The two continuous maps `Tr ∘ C` and `A ∘ Tr` agree (density of smooth functions). -/
theorem section7_linear_trace_comm {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hWR : ∀ x, gt836ReflectionIsometry j x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) ↔
      x ∈ (W : Set (EuclideanSpace ℝ (Fin n))))
    (s : ℝ) (C : ↥(h1_subspace W) →L[ℝ] ↥(h1_subspace W))
    (hC : ∀ u, ((C u).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (W : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x => s * (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) (gt836ReflectionIsometry j x)))
    (A : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) →L[ℝ]
      Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))))
    (hA : ∀ g, (A g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
      fun x => s * (g : EuclideanSpace ℝ (Fin n) → ℝ) (gt836ReflectionIsometry j x))
    (u : ↥(h1_subspace W)) :
    Section2.boundary_trace n hn W hb hl (C u) = A (Section2.boundary_trace n hn W hb hl u) := by
  have hmp : MeasurePreserving (gt836ReflectionIsometry j)
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))))
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    section7_linear_refl_measurePreserving j W.isOpen.measurableSet hWR
  have hσ := section7_linear_refl_hausdorff_mp j (n - 1) hWR
  have hTchar := Section2Adequacy.boundary_trace_has_characterization n hn W hb hl
  refine (exists_denseRange_linearMap_testFunction_h1_subspace hb hl).elim fun e he => ?_
  have hcont1 : Continuous fun z : ↥(h1_subspace W) => Section2.boundary_trace n hn W hb hl (C z) :=
    (Section2.boundary_trace n hn W hb hl).continuous.comp C.continuous
  have hcont2 : Continuous fun z : ↥(h1_subspace W) => A (Section2.boundary_trace n hn W hb hl z) :=
    A.continuous.comp (Section2.boundary_trace n hn W hb hl).continuous
  have key : (fun z : ↥(h1_subspace W) => Section2.boundary_trace n hn W hb hl (C z)) =
      fun z => A (Section2.boundary_trace n hn W hb hl z) := by
    refine he.2.2.equalizer hcont1 hcont2 ?_
    funext φ
    show Section2.boundary_trace n hn W hb hl (C (e φ)) = A (Section2.boundary_trace n hn W hb hl (e φ))
    apply Lp.ext
    have h1 := (he.1 φ).1
    have hφR : ContDiff ℝ ∞ (fun x => s * φ (gt836ReflectionIsometry j x)) :=
      contDiff_const.mul (φ.contDiff.comp (gt836ReflectionIsometry j).contDiff)
    have hcR : HasCompactSupport (fun x => s * φ (gt836ReflectionIsometry j x)) :=
      (φ.hasCompactSupport.comp_homeomorph (gt836ReflectionIsometry j).toHomeomorph).mul_left
    have h1R := hmp.quasiMeasurePreserving.ae_eq_comp h1
    have hCφ : ((C (e φ)).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (W : Set (EuclideanSpace ℝ (Fin n)))] fun x => s * φ (gt836ReflectionIsometry j x) := by
      filter_upwards [hC (e φ), h1R] with x a b
      exact a.trans (congrArg (s * ·) b)
    have hT1 := hTchar (fun x => s * φ (gt836ReflectionIsometry j x)) hφR hcR (C (e φ)) hCφ
    have hT2 := hTchar φ φ.contDiff φ.hasCompactSupport (e φ) h1
    have hT2R := hσ.quasiMeasurePreserving.ae_eq_comp hT2
    filter_upwards [hT1, hA (Section2.boundary_trace n hn W hb hl (e φ)), hT2R] with x a b c
    exact a.trans (b.trans (congrArg (s * ·) c)).symm
  exact congrFun key u

/-- The boundary trace commutes with the (scaled) reflection. -/
theorem section7_linear_trace_reflection : section7_linear_trace_reflection_statement := by
  intro n hn j W hb hl hWR s u v hv
  obtain ⟨C, hC⟩ := section7_linear_exists_refl_clm j hWR s
  have hσ := section7_linear_refl_hausdorff_mp j (n - 1) hWR
  let A₁ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) →L[ℝ]
      Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) :=
    (Lp.compMeasurePreservingₗᵢ ℝ (gt836ReflectionIsometry j) hσ).toContinuousLinearMap
  have hA : ∀ g, ((s • A₁) g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
      fun x => s * (g : EuclideanSpace ℝ (Fin n) → ℝ) (gt836ReflectionIsometry j x) := fun g => by
    have e : (s • A₁) g = s • A₁ g := rfl
    rw [e]
    filter_upwards [Lp.coeFn_smul s (A₁ g), Lp.coeFn_compMeasurePreserving g hσ] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    exact congrArg (s * ·) h2
  have hvC : v = C u := section7_linear_h1_eq_of_fst v (C u) (hv.trans (hC u).1.symm)
  have hk := section7_linear_trace_comm hn j hb hl hWR s C (fun w => (hC w).1) (s • A₁) hA u
  rw [hvC, hk]
  exact hA (Section2.boundary_trace n hn W hb hl u)

end PaperFormalization.Internal

end
