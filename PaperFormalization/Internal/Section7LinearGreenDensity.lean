module

public import PaperFormalization.Internal.H1SmoothDensity
public import PaperFormalization.Internal.Section2AdequacyHelpers
public import PaperFormalization.Internal.GT836HalfBallTracePairing
public import PaperFormalization.Internal.GT836HalfBallTraceGreen
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Section 7, Lemma 7.3 (generic part): Green identities extend from smooth functions to `H¹`

If `∫_S ∂_e φ = ∫ g φ dσ_W` for every smooth compactly supported `φ` (`S ⊆ W` measurable, `g ∈ L²(σ_W)`), then
`∫_S ⟪e, ∇f⟫ = ∫ g Tr f dσ_W` for every `f ∈ H¹(W)`: both sides are continuous on `H¹(W)` and agree on the dense
range of smooth functions. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ContDiff

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev

/-- Continuity of `f ↦ ∫_S ⟪e, ∇f⟫` on `H¹(W)`. -/
theorem section7_linear_green_lhs_continuous {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))) (e : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))} (hSm : MeasurableSet S)
    (hSW : S ⊆ (W : Set (EuclideanSpace ℝ (Fin n)))) :
    Continuous fun z : ↥(h1_subspace W) => ∫ x in S, inner ℝ e (z.val.snd x) := by
  haveI : IsFiniteMeasure (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hc : MemLp (S.indicator fun _ : EuclideanSpace ℝ (Fin n) => e) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    (memLp_const e).indicator hSm.nullMeasurableSet
  have hsnd : Continuous fun z : ↥(h1_subspace W) => z.val.snd :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      simpa using (GT836TraceChart.dist_comp_le a b).2).continuous
  have hrestr : volume.restrict S = (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))).restrict S := by
    rw [Measure.restrict_restrict hSm, Set.inter_eq_left.2 hSW]
  have heq : (fun z : ↥(h1_subspace W) => ∫ x in S, inner ℝ e (z.val.snd x)) =
      fun z => inner ℝ (hc.toLp _) z.val.snd := by
    funext z
    rw [MeasureTheory.L2.inner_def, hrestr, ← integral_indicator hSm]
    refine integral_congr_ae ?_
    filter_upwards [hc.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_mem hxS]
    · simp only [Set.indicator_of_notMem hxS, inner_zero_left]
  rw [heq]
  exact continuous_const.inner hsnd

/-- The identity on a smooth element. -/
theorem section7_linear_green_on_smooth {n : ℕ} (hn : 2 ≤ n) {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))) (hl : Geometry.has_lipschitz_boundary W) (e : EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSW : S ⊆ (W : Set (EuclideanSpace ℝ (Fin n)))) (g : EuclideanSpace ℝ (Fin n) → ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ)
    (hsm : ∫ x in S, fderiv ℝ φ x e = ∫ x, g x * φ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))))
    (z : ↥(h1_subspace W)) (hz1 : (z.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] φ)
    (hz2 : (z.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] gradient φ) :
    ∫ x in S, inner ℝ e (z.val.snd x) =
      ∫ x, g x * (Section2.boundary_trace n hn W hb hl z : EuclideanSpace ℝ (Fin n) → ℝ) x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) := by
  have h1 : ∫ x in S, inner ℝ e (z.val.snd x) = ∫ x in S, fderiv ℝ φ x e := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSW hz2] with x hx
    rw [hx, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  have h2 : ∫ x, g x * (Section2.boundary_trace n hn W hb hl z : EuclideanSpace ℝ (Fin n) → ℝ) x
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, g x * φ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine integral_congr_ae ?_
    filter_upwards [Section2Adequacy.boundary_trace_has_characterization n hn W hb hl φ hφ hφc z hz1]
      with x hx
    rw [hx]
  rw [h1, h2]
  exact hsm

/-- Density extension of a constant-field Green identity from smooth functions to `H¹(W)`. -/
theorem section7_linear_green_density {n : ℕ} (hn : 2 ≤ n)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (e : EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSm : MeasurableSet S) (hSW : S ⊆ (W : Set (EuclideanSpace ℝ (Fin n))))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))))
    (hsmooth : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in S, fderiv ℝ φ x e = ∫ x, g x * φ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))))
    (f : ↥(h1_subspace W)) :
    ∫ x in S, inner ℝ e (f.val.snd x) =
      ∫ x, g x * (Section2.boundary_trace n hn W hb hl f : EuclideanSpace ℝ (Fin n) → ℝ) x
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hL := section7_linear_green_lhs_continuous hb e hSm hSW
  have hR := GT836TraceChart.continuous_pairing_comp hg
    (Section2.boundary_trace n hn W hb hl).continuous
  obtain ⟨E₀, hE₀, -, hdense⟩ := exists_denseRange_linearMap_testFunction_h1_subspace hb hl
  have key := hdense.equalizer hL hR (funext fun φ =>
    section7_linear_green_on_smooth hn hb hl e hSW g φ φ.contDiff φ.hasCompactSupport
      (hsmooth φ φ.contDiff φ.hasCompactSupport) (E₀ φ) (hE₀ φ).1 (hE₀ φ).2)
  exact congrFun key f

end PaperFormalization.Internal

end
