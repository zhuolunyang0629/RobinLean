module

public import PaperFormalization.Internal.GT836GraphAreaCoordFrame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Graph area (coordinate `j`): derivative facts for the plane inclusion

The plane `{x_j = 0}` is the image of the linear isometry `gt836PlaneIncl`. A function `b` with `b ∘ P = b` has
`fderiv b x e = 0`, hence `‖fderiv (b ∘ ι) y‖ = ‖fderiv b (ι y)‖`.
-/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- The inclusion of the plane `{x_j = 0}` as a linear isometry. -/
noncomputable def gt836PlaneIncl (m : ℕ) (j : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun y := gt836FrameAt m j (WithLp.toLp 2 (y, 0))
  map_add' y y' := by
    rw [← map_add]
    congr 1
    apply WithLp.ofLp_injective
    simp
  map_smul' c y := by
    rw [← map_smul]
    congr 1
    apply WithLp.ofLp_injective
    simp
  norm_map' y := by
    show ‖gt836FrameAt m j (WithLp.toLp 2 (y, 0))‖ = ‖y‖
    rw [LinearIsometryEquiv.norm_map]
    simp

theorem gt836PlaneIncl_apply (m : ℕ) (j : Fin (m + 1)) (y : EuclideanSpace ℝ (Fin m)) :
    gt836PlaneIncl m j y = gt836FrameAt m j (WithLp.toLp 2 (y, 0)) := rfl

theorem gt836PlaneIncl_exists (m : ℕ) (j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1)))
    (hx : x j = 0) : ∃ y, gt836PlaneIncl m j y = x := by
  set z := (gt836FrameAt m j).symm x with hzdef
  have hz : WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) = z := by rw [Prod.mk.eta, WithLp.toLp_ofLp]
  have hxz : gt836FrameAt m j z = x := by simp [hzdef]
  have ht : z.ofLp.2 = 0 := by
    have := gt836FrameAt_apply_same m j z.ofLp.1 z.ofLp.2
    rw [hz, hxz, hx] at this
    exact this.symm
  refine ⟨z.ofLp.1, ?_⟩
  rw [gt836PlaneIncl_apply, ← hxz, ← hz, ht]

/-- `e = single j 1`. -/
theorem gt836_fderiv_e (m : ℕ) (j : Fin (m + 1)) (O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (b : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (hb : ContDiffOn ℝ 1 b (O : Set _))
    (hP : ∀ x ∈ (O : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      (WithLp.toLp 2 (fun i => if i = j then 0 else x i) : EuclideanSpace ℝ (Fin (m + 1))) ∈ (O : Set _) ∧
      b (WithLp.toLp 2 (fun i => if i = j then 0 else x i)) = b x)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ (O : Set _)) :
    fderiv ℝ b x (PiLp.single 2 j (1 : ℝ)) = 0 := by
  have hd : DifferentiableAt ℝ b x :=
    (hb.differentiableOn (by norm_num)).differentiableAt (O.isOpen.mem_nhds hx)
  let g : ℝ → ℝ := fun t => b (x + t • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))))
  have hline : HasDerivAt (fun t : ℝ => x + t • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))))
      (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))).const_add x
  have hd' : HasFDerivAt b (fderiv ℝ b x)
      (x + (0 : ℝ) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))) := by
    simpa using hd.hasFDerivAt
  have h1 : HasDerivAt g (fderiv ℝ b x (PiLp.single 2 j (1 : ℝ))) 0 :=
    hd'.comp_hasDerivAt (0 : ℝ) hline
  have hev : g =ᶠ[nhds 0] fun _ => b x := by
    have hc : Continuous fun t : ℝ => x + t • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))) := by fun_prop
    have hmem : ∀ᶠ t in nhds (0 : ℝ),
        x + t • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))) ∈ (O : Set _) := by
      apply hc.continuousAt.eventually_mem (O.isOpen.mem_nhds (by simpa using hx))
    filter_upwards [hmem] with t ht
    have := (hP _ ht).2
    have hPe : (WithLp.toLp 2 (fun i => if i = j then 0 else
        (x + t • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))) i) :
          EuclideanSpace ℝ (Fin (m + 1))) = WithLp.toLp 2 (fun i => if i = j then 0 else x i) := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    rw [hPe, (hP x hx).2] at this
    exact this.symm
  have h3 : HasDerivAt g 0 0 := (hasDerivAt_const (0 : ℝ) (b x)).congr_of_eventuallyEq hev
  exact h1.unique h3

theorem gt836_norm_comp_incl (m : ℕ) (j : Fin (m + 1))
    (D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) (hD : D (PiLp.single 2 j (1 : ℝ)) = 0) :
    ‖D.comp (gt836PlaneIncl m j).toContinuousLinearMap‖ = ‖D‖ := by
  apply le_antisymm
  · calc _ ≤ ‖D‖ * ‖(gt836PlaneIncl m j).toContinuousLinearMap‖ := D.opNorm_comp_le _
      _ ≤ ‖D‖ * 1 := by
        gcongr
        exact LinearIsometry.norm_toContinuousLinearMap_le _
      _ = ‖D‖ := mul_one _
  · refine D.opNorm_le_bound (norm_nonneg _) (fun v => ?_)
    set z := (gt836FrameAt m j).symm v with hzdef
    have hz : WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) = z := by rw [Prod.mk.eta, WithLp.toLp_ofLp]
    have hv : v = gt836PlaneIncl m j z.ofLp.1 + z.ofLp.2 • (PiLp.single 2 j (1 : ℝ) :
        EuclideanSpace ℝ (Fin (m + 1))) := by
      have h1 : gt836FrameAt m j z = v := by simp [hzdef]
      rw [← h1, ← hz, gt836FrameAt_apply_eq]
      rfl
    have hDv : D v = (D.comp (gt836PlaneIncl m j).toContinuousLinearMap) z.ofLp.1 := by
      conv_lhs => rw [hv]
      simp [hD]
    have hzn : ‖z.ofLp.1‖ ≤ ‖v‖ := by
      have : ‖z‖ = ‖v‖ := by simp [hzdef]
      rw [← this]
      apply WithLp.norm_fst_le
    rw [hDv]
    calc _ ≤ ‖D.comp (gt836PlaneIncl m j).toContinuousLinearMap‖ * ‖z.ofLp.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by gcongr

/-- The norm of the derivative of `b ∘ ι` is the norm of the derivative of `b` (it kills `e`). -/
theorem gt836_norm_fderiv_comp_incl (m : ℕ) (j : Fin (m + 1))
    (O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (b : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (hb : ContDiffOn ℝ 1 b (O : Set _))
    (hP : ∀ x ∈ (O : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      (WithLp.toLp 2 (fun i => if i = j then 0 else x i) : EuclideanSpace ℝ (Fin (m + 1))) ∈ (O : Set _) ∧
      b (WithLp.toLp 2 (fun i => if i = j then 0 else x i)) = b x)
    {y : EuclideanSpace ℝ (Fin m)} (hy : gt836PlaneIncl m j y ∈ (O : Set _)) :
    ‖fderiv ℝ (fun y => b (gt836PlaneIncl m j y)) y‖ = ‖fderiv ℝ b (gt836PlaneIncl m j y)‖ := by
  have hd : DifferentiableAt ℝ b (gt836PlaneIncl m j y) :=
    (hb.differentiableOn (by norm_num)).differentiableAt (O.isOpen.mem_nhds hy)
  have h := (hd.hasFDerivAt.comp y (gt836PlaneIncl m j).toContinuousLinearMap.hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun y => b (gt836PlaneIncl m j y)) y =
      (fderiv ℝ b (gt836PlaneIncl m j y)).comp (gt836PlaneIncl m j).toContinuousLinearMap := h
  rw [h']
  exact gt836_norm_comp_incl m j _ (gt836_fderiv_e m j O b hb hP hy)

end PaperFormalization.Internal
