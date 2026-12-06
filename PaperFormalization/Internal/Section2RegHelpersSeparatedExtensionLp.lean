module

public import PaperFormalization.Frozen.H1Subspace
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Restrict

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

private theorem section2_lp_zero_extend_indicator_memLp
    {n : ℕ} (W V : O n) (hWV : W ≤ V) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Lp F 2 (volume.restrict (W : Set (E n)))) :
    MemLp ((W : Set (E n)).indicator (f : E n → F)) 2
      (volume.restrict (V : Set (E n))) := by
  rw [memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet]
  rw [Measure.restrict_restrict_of_subset hWV]
  exact Lp.memLp f

/-- Extend an L² representative by zero from an open subset of an open domain. -/
@[expose] noncomputable def section2_lp_zero_extend
    {n : ℕ} (W V : O n) (hWV : W ≤ V) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Lp F 2 (volume.restrict (W : Set (E n))) →L[ℝ]
      Lp F 2 (volume.restrict (V : Set (E n))) := by
  let μ : Measure (E n) := volume.restrict (V : Set (E n))
  let ν : Measure (E n) := volume.restrict (W : Set (E n))
  have hμν : μ.restrict (W : Set (E n)) = ν :=
    Measure.restrict_restrict_of_subset hWV
  let memExtend (f : Lp F 2 ν) :
      MemLp ((W : Set (E n)).indicator (f : E n → F)) 2 μ := by
    change MemLp ((W : Set (E n)).indicator (f : E n → F)) 2
      (volume.restrict (V : Set (E n)))
    exact section2_lp_zero_extend_indicator_memLp W V hWV F f
  let F₀ : Lp F 2 ν →ₗ[ℝ] Lp F 2 μ := {
    toFun := fun f => MemLp.toLp ((W : Set (E n)).indicator (f : E n → F)) (memExtend f)
    map_add' := by
      intro f g
      apply Lp.ext
      have hf : ((f + g : Lp F 2 ν) : E n → F) =ᵐ[ν]
          (f : E n → F) + (g : E n → F) := Lp.coeFn_add f g
      have hfi : (W : Set (E n)).indicator ((f + g : Lp F 2 ν) : E n → F) =ᵐ[μ]
          (W : Set (E n)).indicator (f : E n → F) +
            (W : Set (E n)).indicator (g : E n → F) := by
        have hfae : ((f + g : Lp F 2 ν) : E n → F) =ᵐ[
            μ.restrict (W : Set (E n))] (f : E n → F) + (g : E n → F) := by
          rw [hμν]
          exact hf
        have hfae' : ∀ᵐ x ∂μ, x ∈ (W : Set (E n)) →
            ((f + g : Lp F 2 ν) : E n → F) x = f x + g x :=
          (ae_restrict_iff' W.isOpen.measurableSet).1 hfae
        filter_upwards [hfae'] with x hx
        by_cases hxW : x ∈ (W : Set (E n))
        · simpa only [Set.indicator_of_mem hxW, Pi.add_apply] using hx hxW
        · simp only [Set.indicator_of_notMem hxW, Pi.add_apply, add_zero]
      change ((MemLp.toLp _ (memExtend (f + g)) : Lp F 2 μ) : E n → F) =ᵐ[μ]
        (((MemLp.toLp _ (memExtend f) + MemLp.toLp _ (memExtend g) : Lp F 2 μ) : E n → F))
      have hsum : (W : Set (E n)).indicator (f : E n → F) +
          (W : Set (E n)).indicator (g : E n → F) =ᵐ[μ]
          ((MemLp.toLp _ (memExtend f) : Lp F 2 μ) : E n → F) +
            ((MemLp.toLp _ (memExtend g) : Lp F 2 μ) : E n → F) := by
        filter_upwards [MemLp.coeFn_toLp (memExtend f),
          MemLp.coeFn_toLp (memExtend g)] with x hfx hgx
        simp only [Pi.add_apply]
        rw [← hfx, ← hgx]
      exact (MemLp.coeFn_toLp (memExtend (f + g))).trans
        (hfi.trans (hsum.trans ((Lp.coeFn_add
          (MemLp.toLp _ (memExtend f)) (MemLp.toLp _ (memExtend g))).symm)))
    map_smul' := by
      intro c f
      apply Lp.ext
      have hfi : (W : Set (E n)).indicator ((c • f : Lp F 2 ν) : E n → F) =ᵐ[μ]
          c • (W : Set (E n)).indicator (f : E n → F) := by
        have hcoe : ((c • f : Lp F 2 ν) : E n → F) =ᵐ[ν]
            c • (f : E n → F) := Lp.coeFn_smul c f
        have hcoe' : ∀ᵐ x ∂μ, x ∈ (W : Set (E n)) →
            ((c • f : Lp F 2 ν) : E n → F) x = c • f x := by
          have hrestr : ((c • f : Lp F 2 ν) : E n → F) =ᵐ[
              μ.restrict (W : Set (E n))] c • (f : E n → F) := by
            rw [hμν]
            exact hcoe
          exact (ae_restrict_iff' W.isOpen.measurableSet).1 hrestr
        filter_upwards [hcoe'] with x hx
        by_cases hxW : x ∈ (W : Set (E n))
        · simp only [Set.indicator_of_mem hxW, Pi.smul_apply, hx hxW]
        · simp [Set.indicator_of_notMem hxW]
      change ((MemLp.toLp _ (memExtend (c • f)) : Lp F 2 μ) : E n → F) =ᵐ[μ]
        (((c • MemLp.toLp _ (memExtend f) : Lp F 2 μ) : E n → F))
      have hsmul : c • (W : Set (E n)).indicator (f : E n → F) =ᵐ[μ]
          c • ((MemLp.toLp _ (memExtend f) : Lp F 2 μ) : E n → F) := by
        filter_upwards [MemLp.coeFn_toLp (memExtend f)] with x hfx
        simp only [Pi.smul_apply]
        rw [← hfx]
      exact (MemLp.coeFn_toLp _).trans
        (hfi.trans (hsmul.trans ((Lp.coeFn_smul
          c (MemLp.toLp _ (memExtend f))).symm)))
    }
  have hnormEq (f : Lp F 2 ν) : ‖F₀ f‖ = ‖f‖ := by
    calc
      ‖F₀ f‖ = ENNReal.toReal (eLpNorm ((W : Set (E n)).indicator
          (f : E n → F)) 2 μ) := by
        change ‖MemLp.toLp _ (memExtend f)‖ = _
        exact Lp.norm_toLp _ (memExtend f)
      _ = ENNReal.toReal (eLpNorm (f : E n → F) 2 (μ.restrict (W : Set (E n)))) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict W.isOpen.measurableSet.nullMeasurableSet]
      _ = ENNReal.toReal (eLpNorm (f : E n → F) 2 ν) := by rw [hμν]
      _ = ‖f‖ := by rw [Lp.norm_def]
  exact F₀.mkContinuous 1 (by intro f; simpa only [one_mul] using (hnormEq f).le)

theorem section2_lp_zero_extend_norm_le
    {n : ℕ} (W V : O n) (hWV : W ≤ V) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖section2_lp_zero_extend W V hWV F‖ ≤ 1 := by
  unfold section2_lp_zero_extend
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _

theorem section2_lp_zero_extend_apply_ae
    {n : ℕ} (W V : O n) (hWV : W ≤ V) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Lp F 2 (volume.restrict (W : Set (E n)))) :
    ((section2_lp_zero_extend W V hWV F f :
      Lp F 2 (volume.restrict (V : Set (E n)))) : E n → F) =ᵐ[
        volume.restrict (V : Set (E n))]
      (W : Set (E n)).indicator (f : E n → F) := by
  unfold section2_lp_zero_extend
  simpa only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] using
    (MemLp.coeFn_toLp (section2_lp_zero_extend_indicator_memLp W V hWV F f))

end PaperFormalization.Internal

end
