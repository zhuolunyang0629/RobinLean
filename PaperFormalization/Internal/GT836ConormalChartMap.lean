module

public import PaperFormalization.Internal.GT836ConormalChartCoord
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Conormal chart: the chart map, its derivative and the boundary Gram identity -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

/-- The conormal chart `y ↦ y + b(y) e_j + ∑ᵢ wᵢ(y) eᵢ`. -/
@[expose] noncomputable def gt836_chartMap {n : ℕ} (j : Fin n) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  y + b y • PiLp.single 2 j (1 : ℝ) + ∑ i, w i y • PiLp.single 2 i (1 : ℝ)

/-- The explicit derivative of the conormal chart. -/
@[expose] noncomputable def gt836_chartDeriv {n : ℕ} (j : Fin n) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ + (fderiv ℝ b y).smulRight (PiLp.single 2 j (1 : ℝ)) +
    ∑ i, (fderiv ℝ (w i) y).smulRight (PiLp.single 2 i (1 : ℝ))

theorem gt836_chartMap_hasFDerivAt {n : ℕ} (j : Fin n) {b : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hb : DifferentiableAt ℝ b y) (hw : ∀ i, DifferentiableAt ℝ (w i) y) :
    HasFDerivAt (gt836_chartMap j b w) (gt836_chartDeriv j b w y) y := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
        y + b y • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin n)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        (fderiv ℝ b y).smulRight (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin n))) y :=
    (hasFDerivAt_id y).add (hb.hasFDerivAt.smul_const _)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
        ∑ i, w i y • (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin n)))
      (∑ i, (fderiv ℝ (w i) y).smulRight
        (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) y :=
    HasFDerivAt.fun_sum fun i _ => (hw i).hasFDerivAt.smul_const _
  exact h1.add h2

theorem gt836_chartMap_contDiffOn {n : ℕ} (j : Fin n) {b : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hb : ContDiffOn ℝ 1 b U) (hw : ∀ i, ContDiffOn ℝ 1 (w i) U) :
    ContDiffOn ℝ 1 (gt836_chartMap j b w) U := by
  have h1 : ContDiffOn ℝ 1
      (fun y : EuclideanSpace ℝ (Fin n) => y + b y • PiLp.single 2 j (1 : ℝ)) U :=
    contDiffOn_id.add (hb.smul_const _)
  have h2 : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) =>
      ∑ i, w i y • (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) U :=
    ContDiffOn.sum fun i _ => (hw i).smul_const _
  exact h1.add h2

theorem gt836_chartMap_of_zero {n : ℕ} (j : Fin n) {b : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ i, w i y = 0) :
    gt836_chartMap j b w y = y + b y • PiLp.single 2 j (1 : ℝ) := by
  simp [gt836_chartMap, hw]

theorem gt836_chartDeriv_apply_of_jet {n : ℕ} (j : Fin n) {b : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hjet : ∀ i k, fderiv ℝ (w i) y (PiLp.single 2 k (1 : ℝ)) =
      if k = j then -fderiv ℝ b y (PiLp.single 2 i (1 : ℝ)) else 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    gt836_chartDeriv j b w y v =
      v + fderiv ℝ b y v • PiLp.single 2 j (1 : ℝ) - v j • gradient b y := by
  have hw : ∀ i, fderiv ℝ (w i) y v = -(v j * fderiv ℝ b y (PiLp.single 2 i (1 : ℝ))) := by
    intro i
    rw [gt836_chart_scalar_apply_eq_sum (fderiv ℝ (w i) y) v]
    simp [hjet]
  have hsum : ∑ i, fderiv ℝ (w i) y v • (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) =
      -(v j • gradient b y) := by
    rw [gt836_chart_gradient_eq_sum b y, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i, smul_smul, neg_smul]
  simp only [gt836_chartDeriv, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.sum_apply]
  rw [hsum, sub_eq_add_neg]

theorem gt836_chart_single_norm {n : ℕ} (i : Fin n) :
    ‖(PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp

theorem gt836_chartDeriv_norm_le {n : ℕ} (j : Fin n) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖gt836_chartDeriv j b w y‖ ≤ 1 + ‖fderiv ℝ b y‖ + ∑ i, ‖fderiv ℝ (w i) y‖ := by
  unfold gt836_chartDeriv
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ContinuousLinearMap.norm_id_le (le_of_eq ?_))) ?_)
  · rw [ContinuousLinearMap.norm_smulRight_apply, gt836_chart_single_norm, mul_one]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, gt836_chart_single_norm, mul_one]

theorem gt836_chartDeriv_sub_norm_le {n : ℕ} (j : Fin n) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (y y' : EuclideanSpace ℝ (Fin n)) :
    ‖gt836_chartDeriv j b w y - gt836_chartDeriv j b w y'‖ ≤
      ‖fderiv ℝ b y - fderiv ℝ b y'‖ + ∑ i, ‖fderiv ℝ (w i) y - fderiv ℝ (w i) y'‖ := by
  have hid : gt836_chartDeriv j b w y - gt836_chartDeriv j b w y' =
      (fderiv ℝ b y - fderiv ℝ b y').smulRight (PiLp.single 2 j (1 : ℝ)) +
        ∑ i, (fderiv ℝ (w i) y - fderiv ℝ (w i) y').smulRight
          (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [gt836_chartDeriv, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.sum_apply, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [ContinuousLinearMap.norm_smulRight_apply, gt836_chart_single_norm, mul_one]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, gt836_chart_single_norm, mul_one]

/-! ## Boundary Gram identity -/

theorem gt836_chart_boundary_inner {n : ℕ} (j : Fin n)
    (Db : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (g : EuclideanSpace ℝ (Fin n))
    (hg : ∀ v, inner ℝ g v = Db v) (hgj : g j = 0)
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hM : ∀ v, M v = v + Db v • PiLp.single 2 j (1 : ℝ) - v j • g)
    (z : EuclideanSpace ℝ (Fin n)) :
    M (PiLp.single 2 j (1 : ℝ)) = PiLp.single 2 j (1 : ℝ) - g ∧
    inner ℝ (M z) (M (PiLp.single 2 j (1 : ℝ))) =
      z j * ‖M (PiLp.single 2 j (1 : ℝ))‖ ^ 2 := by
  set e : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j (1 : ℝ)
  have hej : e j = 1 := by simp [e]
  have hDbe : Db e = 0 := by
    rw [← hg, EuclideanSpace.inner_single_right]
    simp [hgj]
  have hMe : M e = e - g := by
    rw [hM, hDbe, hej]
    simp
  refine ⟨hMe, ?_⟩
  have h1 : inner ℝ z e = z j := by
    simp [e, EuclideanSpace.inner_single_right]
  have h2 : inner ℝ z g = Db z := by rw [real_inner_comm, hg]
  have h3 : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, gt836_chart_single_norm]
    norm_num
  have h4 : inner ℝ e g = 0 := by
    simp [e, EuclideanSpace.inner_single_left, hgj]
  have h5 : inner ℝ g e = 0 := by rw [real_inner_comm, h4]
  have h6 : inner ℝ g g = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
  rw [hMe, hM, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_add_left, inner_sub_right, real_inner_smul_left,
    h1, h2, h3, h4, h5, h6]
  ring

end PaperFormalization.Internal

end
