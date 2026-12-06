module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Multiplication by a bounded function on `L²`

A bounded almost-everywhere strongly measurable multiplier acts as a continuous linear map on `L²`. -/

set_option autoImplicit false

open MeasureTheory

public section

namespace PaperFormalization.Internal

theorem section5UH_exists_lp_mul_clm {α : Type*} [MeasurableSpace α] (μ : Measure α) {χ : α → ℝ}
    (hχ : AEStronglyMeasurable χ μ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C) :
    ∃ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ, (A f : α → ℝ) =ᵐ[μ] fun x => χ x * f x := by
  have hχm : MemLp χ ⊤ μ := memLp_top_of_bound hχ C (Filter.Eventually.of_forall hC)
  have hmem : ∀ f : Lp ℝ 2 μ, MemLp (fun x => χ x * f x) 2 μ := fun f => by
    exact hχm.mul (Lp.memLp f)
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)] with x h1 h2 h3 h4 h5
        refine h1.trans ?_
        refine Eq.trans ?_ h5.symm
        rw [Pi.add_apply, h2, h3, h4]; simp [mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((hmem f).toLp _)] with x h1 h2 h3 h4
        refine h1.trans ?_
        refine Eq.trans ?_ h4.symm
        rw [Pi.smul_apply, h2, h3]; simp [mul_left_comm] }
  have hL : ∀ f, (L f : α → ℝ) =ᵐ[μ] fun x => χ x * f x := fun f => (hmem f).coeFn_toLp
  refine ⟨L.mkContinuous C (fun f => ?_), hL⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hL f] with x hx
  change ‖(L f : α → ℝ) x‖ ≤ C * ‖(f : α → ℝ) x‖
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

end PaperFormalization.Internal
