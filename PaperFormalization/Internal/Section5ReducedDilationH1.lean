module

public import PaperFormalization.Internal.Section5ReducedDilationLp
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5H10
import PaperFormalization.Internal.WeakGradientBasic

/-! # The dilation `H¹(B_R) → H¹(B_1)`

`section5DilationH1 d R hR u` has scalar part `u(R ·)` and gradient part `R (∇u)(R ·)`. It is
continuous, maps compactly supported smooth representatives to compactly supported smooth
representatives, hence preserves `H¹₀` (closure of that set), and preserves the essential
supremum of the scalar part.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

/-- The dilation `H¹(B_R) → H¹(B_1)`: scalar part `u(R ·)`, gradient part `R ∇u(R ·)`. -/
noncomputable def section5DilationH1 (d : ℕ) (R : ℝ) (hR : 0 < R)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (E d)))) :
    ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (E d))) :=
  ⟨WithLp.toLp 2 (section5DilationLp d ℝ R hR u.val.fst,
      R • section5DilationLp d (E d) R hR u.val.snd), by
    have hfst := section5DilationLp_coeFn d ℝ R hR u.val.fst
    have hsnd : (⇑(R • section5DilationLp d (E d) R hR u.val.snd) : E d → E d)
        =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)] fun t => R • u.val.snd (R • t) := by
      filter_upwards [Lp.coeFn_smul R (section5DilationLp d (E d) R hR u.val.snd),
        section5DilationLp_coeFn d (E d) R hR u.val.snd] with t h1 h2
      rw [h1, Pi.smul_apply, h2]
    have hu : Sobolev.has_weak_gradient_on ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
        (u.val.fst : E d → ℝ) (u.val.snd : E d → E d) := u.property
    have h := section5_dilation_has_weak_gradient d R hR _ _ (Lp.memLp u.val.fst)
      (Lp.memLp u.val.snd) hu
    change Sobolev.has_weak_gradient_on ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      (⇑(section5DilationLp d ℝ R hR u.val.fst))
      (⇑(R • section5DilationLp d (E d) R hR u.val.snd))
    exact (has_weak_gradient_on_congr_ae hfst hsnd).mpr h⟩

theorem section5DilationH1_fst (d : ℕ) (R : ℝ) (hR : 0 < R)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (E d)))) :
    ((section5DilationH1 d R hR u).val.fst : E d → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)] fun t => u.val.fst (R • t) :=
  section5DilationLp_coeFn d ℝ R hR u.val.fst

theorem section5DilationH1_snd (d : ℕ) (R : ℝ) (hR : 0 < R)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (E d)))) :
    ((section5DilationH1 d R hR u).val.snd : E d → E d)
      =ᵐ[volume.restrict (Metric.ball (0 : E d) 1)] fun t => R • u.val.snd (R • t) := by
  filter_upwards [Lp.coeFn_smul R (section5DilationLp d (E d) R hR u.val.snd),
    section5DilationLp_coeFn d (E d) R hR u.val.snd] with t h1 h2
  change (⇑(R • section5DilationLp d (E d) R hR u.val.snd)) t = _
  rw [h1, Pi.smul_apply, h2]

theorem section5DilationH1_continuous (d : ℕ) (R : ℝ) (hR : 0 < R) :
    Continuous (section5DilationH1 d R hR) := by
  refine Continuous.subtype_mk ?_ _
  refine (WithLp.prod_continuous_toLp ..).comp (Continuous.prodMk ?_ ?_)
  · exact (section5DilationLp_continuous d ℝ R hR).comp
      ((WithLp.continuous_fst ..).comp continuous_subtype_val)
  · exact ((section5DilationLp_continuous d (E d) R hR).comp
      ((WithLp.continuous_snd ..).comp continuous_subtype_val)).const_smul R

/-- The dilation preserves the zero-boundary space `H¹₀`. -/
theorem section5DilationH1_mem_h10 (d : ℕ) (R : ℝ) (hR : 0 < R)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (E d))))
    (hu : section5_mem_h10 ⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩ u) :
    section5_mem_h10 ⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩
      (section5DilationH1 d R hR u) := by
  refine map_mem_closure (section5DilationH1_continuous d R hR) hu ?_
  rintro w ⟨f, hf, hfc, hfs, hfw⟩
  refine ⟨fun t => f (R • t), hf.comp (contDiff_id.const_smul R), ?_, ?_, ?_⟩
  · exact hfc.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.2 hR.ne').unit)
  · refine (tsupport_comp_subset_preimage f (continuous_const_smul R)).trans ?_
    intro x hx
    have h1 : R • x ∈ Metric.ball (0 : E d) R := hfs hx
    change x ∈ Metric.ball (0 : E d) 1
    rw [← section5_dilation_preimage_ball d R hR]
    exact h1
  · exact (section5_dilation_ae_eq_ball d R hR hfw).trans
      (section5DilationH1_fst d R hR w).symm

/-- The dilation preserves the essential supremum of the scalar part. -/
theorem section5DilationH1_eLpNorm_top (d : ℕ) (R : ℝ) (hR : 0 < R)
    (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) R, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (E d)))) :
    eLpNorm (section5DilationH1 d R hR u).val.fst ∞ (volume.restrict (Metric.ball (0 : E d) 1)) =
      eLpNorm u.val.fst ∞ (volume.restrict (Metric.ball (0 : E d) R)) := by
  rw [eLpNorm_congr_ae (section5DilationH1_fst d R hR u)]
  exact section5_dilation_eLpNorm_top_ball d R hR (⇑u.val.fst)

end PaperFormalization.Internal

end
