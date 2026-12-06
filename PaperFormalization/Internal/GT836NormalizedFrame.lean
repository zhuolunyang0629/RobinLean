module

public import PaperFormalization.Internal.GT836NormalizedFrameStatement

/-!
# Frame normalisation

The coordinate frame is `K (y, t) = (y_0, …, y_{m-1}, t)` (`Fin.snoc`), with distinguished coordinate
`j = Fin.last m`; `K` is a linear isometry equivalence because the squared norms are the sums of the squares.
-/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- The frame `K (y, t) = (y, t)` reindexed along `Fin.snoc`. -/
noncomputable def gt836FrameEquiv (m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun v := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => v.ofLp.1 i) v.ofLp.2)
  map_add' v w := by
    ext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
  map_smul' c v := by
    ext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
  invFun w := WithLp.toLp 2 (WithLp.toLp 2 (fun i => w i.castSucc), w (Fin.last m))
  left_inv v := by
    simp
    rfl
  right_inv w := by
    ext i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp

theorem gt836FrameEquiv_apply (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) (i : Fin (m + 1)) :
    gt836FrameEquiv m (WithLp.toLp 2 (y, t)) i =
      Fin.snoc (α := fun _ => ℝ) (fun k => y k) t i := rfl

/-- Frame normalisation. -/
theorem gt836_frame : gt836_frame_statement := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨Fin.last m, gt836FrameEquiv m, ?_, ?_⟩
  · intro y t
    simp [gt836FrameEquiv_apply]
  · intro y t
    ext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [gt836FrameEquiv_apply]
    · have hk : k.castSucc ≠ Fin.last m := Fin.castSucc_ne_last k
      simp [gt836FrameEquiv_apply, hk]

end PaperFormalization.Internal
