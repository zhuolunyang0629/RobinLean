module

public import PaperFormalization.Internal.GT836BundleRLDist
public import PaperFormalization.Frozen.Section2BoundaryTraceCharacterization
public import PaperFormalization.Internal.TraceLocalityRestriction
public import PaperFormalization.Internal.H1SmoothDensity

/-! # Trace locality for H1 functions vanishing outside a closed ball -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ContDiff

namespace PaperFormalization.Internal.GT836Bundle

theorem rl_approx {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hUl : Geometry.has_lipschitz_boundary U)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ρ' : ℝ) (hρ : ρ' < ρ)
    (v : ↥(Sobolev.h1_subspace U))
    (hv : (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      ((U : Set (EuclideanSpace ℝ (Fin n))) \ Metric.closedBall x₀ ρ')] 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (w : ↥(Sobolev.h1_subspace U)) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] f ∧
      (∀ x, x ∉ Metric.ball x₀ ρ → f x = 0) ∧ dist v w < ε := by
  obtain ⟨χ, hχ, hcχ, h01, hχ0, hχ1⟩ := rl_exists_cutoff x₀ ρ ρ' hρ
  have hχ1' : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hgc : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hχ1'.continuous_fderiv one_ne_zero)
  have hgcs : HasCompactSupport (gradient χ) :=
    (hcχ.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm)
  obtain ⟨B, hB⟩ := hgc.bounded_above_of_compact_support hgcs
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  obtain ⟨hrep1, hrep2⟩ := rl_rep U x₀ ρ' χ hχ1 v hv
  obtain ⟨e, he1, -, hdense⟩ := exists_denseRange_linearMap_testFunction_h1_subspace hUb hUl
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp hdense v (ε / (3 + B)) (by positivity)
  let ψ' : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤ :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) hχ ψ
  have hψ'eq : (ψ' : EuclideanSpace ℝ (Fin n) → ℝ) = fun x => ψ x * χ x :=
    TestFunction.bilinLeftCLM_apply (ContinuousLinearMap.mul ℝ ℝ) hχ ψ
  refine ⟨e ψ', ψ', ψ'.contDiff, ψ'.hasCompactSupport, (he1 ψ').1, ?_, ?_⟩
  · intro x hx
    rw [hψ'eq]
    show ψ x * χ x = 0
    rw [hχ0 x hx, mul_zero]
  · have hdist := rl_dist U χ hχ h01 B hB0 hB v (e ψ) (e ψ') ψ ψ' ψ.contDiff hψ'eq
      (he1 ψ).1 (he1 ψ).2 (he1 ψ').1 (he1 ψ').2 hrep1 hrep2
    have hd0 := dist_nonneg (x := v) (y := e ψ)
    calc dist v (e ψ') ≤ (2 + B) * dist v (e ψ) := hdist
      _ ≤ (3 + B) * dist v (e ψ) := mul_le_mul_of_nonneg_right (by linarith) hd0
      _ < (3 + B) * (ε / (3 + B)) := mul_lt_mul_of_pos_left hψ (by positivity)
      _ = ε := by field_simp

theorem rl_trace_zero_of_test {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (T : ↥(Sobolev.h1_subspace U) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (U : Set (EuclideanSpace ℝ (Fin n))))))
    (hTc : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ u : ↥(Sobolev.h1_subspace U),
        (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] f →
        (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (U : Set (EuclideanSpace ℝ (Fin n))))] f)
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : MeasurableSet S)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (w : ↥(Sobolev.h1_subspace U))
    (hw : (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] f)
    (h0 : ∀ x ∈ S, f x = 0) :
    (T w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (S ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))] 0 := by
  have hle : (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (S ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n)))) ≤ (Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (U : Set (EuclideanSpace ℝ (Fin n)))) :=
    Measure.restrict_mono_set _ Set.inter_subset_right
  have h2 := (hTc f hf hcf w hw).filter_mono (ae_mono hle)
  have h3 : f =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (S ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))] 0 := by
    filter_upwards [ae_restrict_mem (hS.inter isClosed_frontier.measurableSet)] with x hx
    exact h0 x hx.1
  exact h2.trans h3

theorem rl_mem_closed {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X →L[ℝ] Y) (v : X) (h : ∀ ε > 0, ∃ w, F w = 0 ∧ dist v w < ε) : F v = 0 := by
  have hZ : IsClosed {w | F w = 0} := isClosed_eq F.continuous continuous_const
  have : v ∈ {w | F w = 0} := by
    rw [← hZ.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, hw, hd⟩ := h ε hε
    exact ⟨w, hw, hd⟩
  exact this

theorem rl_restr {n : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    ∃ R : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (U : Set (EuclideanSpace ℝ (Fin n))))) →L[ℝ]
      Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))),
      ‖R‖ ≤ 1 ∧ ∀ u, (R u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))] u :=
  exists_lp_restriction_clm (E := ℝ) (Measure.restrict_mono_set _ Set.inter_subset_right)

theorem rl_Rz {n : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (T : ↥(Sobolev.h1_subspace U) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (U : Set (EuclideanSpace ℝ (Fin n))))))
    {R : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (U : Set (EuclideanSpace ℝ (Fin n))))) →L[ℝ]
      Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n)))))}
    (hR : ‖R‖ ≤ 1 ∧ ∀ u, (R u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))] u)
    {w : ↥(Sobolev.h1_subspace U)}
    (hz : (T w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))] 0) :
    (R.comp T) w = 0 := by
  apply Lp.ext
  exact (hR.2 (T w)).trans (hz.trans (Lp.coeFn_zero _ _ _).symm)

theorem rl_ae_of_Rz {n : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (T : ↥(Sobolev.h1_subspace U) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (U : Set (EuclideanSpace ℝ (Fin n))))))
    {R : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (U : Set (EuclideanSpace ℝ (Fin n))))) →L[ℝ]
      Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n)))))}
    (hR : ‖R‖ ≤ 1 ∧ ∀ u, (R u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))] u)
    (v : ↥(Sobolev.h1_subspace U)) (h : (R.comp T) v = 0) :
    (T v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))] 0 := by
  have : ((R.comp T) v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))] 0 := by
    rw [h]; exact Lp.coeFn_zero _ _ _
  exact (hR.2 (T v)).symm.trans this

theorem rl_exists_approx_Rz {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hUl : Geometry.has_lipschitz_boundary U)
    (T : ↥(Sobolev.h1_subspace U) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (U : Set (EuclideanSpace ℝ (Fin n))))))
    (hTc : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ u : ↥(Sobolev.h1_subspace U),
        (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] f →
        (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (U : Set (EuclideanSpace ℝ (Fin n))))] f)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ρ' : ℝ) (hρ : ρ' < ρ)
    (v : ↥(Sobolev.h1_subspace U))
    (hv : (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      ((U : Set (EuclideanSpace ℝ (Fin n))) \ Metric.closedBall x₀ ρ')] 0)
    (R : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (U : Set (EuclideanSpace ℝ (Fin n))))) →L[ℝ]
      Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))))
    (hR : ‖R‖ ≤ 1 ∧ ∀ u, (R u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))] u)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ↥(Sobolev.h1_subspace U), (R.comp T) w = 0 ∧ dist v w < ε := by
  obtain ⟨w, f, hf, hcf, hw, hf0, hd⟩ := rl_approx U hUb hUl x₀ ρ ρ' hρ v hv ε hε
  exact ⟨w, rl_Rz U T hR (rl_trace_zero_of_test U T hTc ((Metric.ball x₀ ρ)ᶜ)
      Metric.isOpen_ball.isClosed_compl.measurableSet f hf hcf w hw hf0), hd⟩

theorem rl_trace_ae_zero_of_char {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hUl : Geometry.has_lipschitz_boundary U)
    (T : ↥(Sobolev.h1_subspace U) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (U : Set (EuclideanSpace ℝ (Fin n))))))
    (hTc : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ u : ↥(Sobolev.h1_subspace U),
        (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] f →
        (T u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (U : Set (EuclideanSpace ℝ (Fin n))))] f)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ρ' : ℝ) (hρ : ρ' < ρ)
    (v : ↥(Sobolev.h1_subspace U))
    (hv : (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      ((U : Set (EuclideanSpace ℝ (Fin n))) \ Metric.closedBall x₀ ρ')] 0) :
    (T v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))] 0 := by
  obtain ⟨R, hR⟩ := rl_restr U x₀ ρ
  have hcl : (R.comp T) v = 0 := rl_mem_closed (R.comp T) v
    (fun ε hε => rl_exists_approx_Rz U hUb hUl T hTc x₀ ρ ρ' hρ v hv R hR ε hε)
  exact rl_ae_of_Rz U T hR v hcl

theorem rl_trace_ae_zero {n : ℕ} (hn : 2 ≤ n)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hUl : Geometry.has_lipschitz_boundary U)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ρ' : ℝ) (hρ : ρ' < ρ)
    (v : ↥(Sobolev.h1_subspace U))
    (hv : (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      ((U : Set (EuclideanSpace ℝ (Fin n))) \ Metric.closedBall x₀ ρ')] 0) :
    (Section2.boundary_trace n hn U hUb hUl v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((Metric.ball x₀ ρ)ᶜ ∩ frontier (U : Set (EuclideanSpace ℝ (Fin n))))] 0 :=
  rl_trace_ae_zero_of_char U hUb hUl _
    ((Section2.boundary_trace_characterization n hn U hUb hUl _).mpr rfl) x₀ ρ ρ' hρ v hv

end PaperFormalization.Internal.GT836Bundle
