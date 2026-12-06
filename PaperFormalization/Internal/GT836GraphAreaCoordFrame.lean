module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Graph area (coordinate `j`): the coordinate frame with distinguished coordinate `j`

`gt836FrameAt m j (y, t)` inserts `t` as the `j`-th coordinate of `y`; it is a linear isometry equivalence
from the product frame onto `ℝ^{m+1}`.
-/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

noncomputable def gt836FrameAt (m : ℕ) (j : Fin (m + 1)) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun v := WithLp.toLp 2 (Fin.insertNth j v.ofLp.2 (fun i => v.ofLp.1 i))
  map_add' v w := by
    ext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp
  map_smul' c v := by
    ext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp
  invFun w := WithLp.toLp 2 (WithLp.toLp 2 (fun k => w (j.succAbove k)), w j)
  left_inv v := by
    simp
    rfl
  right_inv w := by
    ext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ j]
    simp [add_comm]

theorem gt836FrameAt_apply_same (m : ℕ) (j : Fin (m + 1)) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    gt836FrameAt m j (WithLp.toLp 2 (y, t)) j = t := by
  show (Fin.insertNth (α := fun _ => ℝ) j t (fun i => y i)) j = t
  simp

theorem gt836FrameAt_apply_succAbove (m : ℕ) (j : Fin (m + 1)) (y : EuclideanSpace ℝ (Fin m))
    (t : ℝ) (k : Fin m) :
    gt836FrameAt m j (WithLp.toLp 2 (y, t)) (j.succAbove k) = y k := by
  show (Fin.insertNth (α := fun _ => ℝ) j t (fun i => y i)) (j.succAbove k) = y k
  simp

theorem gt836FrameAt_apply_eq (m : ℕ) (j : Fin (m + 1)) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    gt836FrameAt m j (WithLp.toLp 2 (y, t)) =
      gt836FrameAt m j (WithLp.toLp 2 (y, 0)) + t • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))) := by
  ext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simp [gt836FrameAt_apply_same]
  · simp [gt836FrameAt_apply_succAbove, Fin.succAbove_ne]

end PaperFormalization.Internal
