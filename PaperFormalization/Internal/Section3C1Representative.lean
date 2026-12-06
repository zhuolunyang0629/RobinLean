module

public import PaperFormalization.Internal.Section3RepresentativeStatements
public import PaperFormalization.Internal.Section3RepresentativeLocal
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# C¹ representative from a continuous weak gradient

The mollifications have locally uniformly convergent gradients (the mollified continuous weak
gradient) and converge at one point of every small ball, hence everywhere on the domain; the
pointwise limit is C¹ with gradient the weak gradient and agrees with the function a.e.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Convolution ContDiff Topology
open ContinuousLinearMap
open PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- The C¹ representative lemma with implicit data: the pointwise limit of the mollifications is the C¹
representative. -/
theorem section3_c1_representative_aux {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfG : has_weak_gradient_on U f G)
    (hGc : ContinuousOn G (U : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 v (U : Set (EuclideanSpace ℝ (Fin n))) ∧
      v =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] f ∧
      ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))), ∀ e : EuclideanSpace ℝ (Fin n),
        fderiv ℝ v x e = inner ℝ (G x) e := by
  set m : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k => section3RepMollify f k with hm
  set g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun k z => ∫ w, (section3RepBump (d := n) k).normed volume w • G (z - w) with hg
  set T := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) with hT
  have hae := section3_rep_ae_tendsto hfG
  have hloc : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))), ∃ δ : ℝ, 0 < δ ∧
      ball x δ ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) ∧
      TendstoUniformlyOn (fun k z => T (g k z)) (fun z => T (G z)) atTop (ball x δ) ∧
      (∀ᶠ k in atTop, ∀ z ∈ ball x δ, HasFDerivAt (m k) (T (g k z)) z) ∧
      ∀ z ∈ ball x δ, ∃ a, Tendsto (fun k => m k z) atTop (𝓝 a) := by
    intro x hx
    obtain ⟨δ, hδ, hsub, hsmooth, -⟩ :=
      section3_rep_local hfG isCompact_singleton (singleton_subset_iff.2 hx)
    simp only [thickening_singleton] at hsub hsmooth
    have hball : ball x δ ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) :=
      (ball_subset_ball (by linarith)).trans hsub
    have hCU : closedBall x (3 / 2 * δ) ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) :=
      (closedBall_subset_ball (by linarith)).trans hsub
    have hUC : UniformContinuousOn G (closedBall x (3 / 2 * δ)) :=
      (isCompact_closedBall x _).uniformContinuousOn_of_continuous (hGc.mono hCU)
    have hunifG : TendstoUniformlyOn g G atTop (ball x δ) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨η, hη, hηG⟩ := Metric.uniformContinuousOn_iff.1 hUC (ε / 2) (by positivity)
      filter_upwards [eventually_section3RepBump_rOut_lt (d := n)
        (lt_min (half_pos hδ) hη)] with k hk z hz
      have hk1 : (section3RepBump (d := n) k).rOut < δ / 2 := hk.trans_le (min_le_left _ _)
      have hk2 : (section3RepBump (d := n) k).rOut < η := hk.trans_le (min_le_right _ _)
      have hzd : dist z x < δ := mem_ball.1 hz
      have hzC : z ∈ closedBall x (3 / 2 * δ) := by
        rw [mem_closedBall]; linarith
      have hb := section3_rep_conv_sub_norm_le k z (G z) (ε / 2)
        (hsmooth k (by linarith) z hz).1
        (ae_restrict_of_forall_mem measurableSet_ball fun u hu => by
          have hud : dist u z < (section3RepBump (d := n) k).rOut := mem_ball.1 hu
          have huC : u ∈ closedBall x (3 / 2 * δ) := by
            rw [mem_closedBall]
            linarith [dist_triangle u z x]
          rw [← dist_eq_norm]
          exact (hηG u huC z hzC (hud.trans hk2)).le)
      rw [dist_comm, dist_eq_norm]
      exact hb.trans_lt (by linarith)
    have hunif : TendstoUniformlyOn (fun k z => T (g k z)) (fun z => T (G z)) atTop
        (ball x δ) :=
      T.isometry.uniformContinuous.comp_tendstoUniformlyOn hunifG
    have hev : ∀ᶠ k in atTop, ∀ z ∈ ball x δ, HasFDerivAt (m k) (T (g k z)) z := by
      filter_upwards [eventually_section3RepBump_rOut_lt (d := n) hδ] with k hk z hz
      exact hasGradientAt_iff_hasFDerivAt.1 (hsmooth k hk z hz).2
    refine ⟨δ, hδ, hball, hunif, hev, ?_⟩
    obtain ⟨x₀, hx₀, hx₀t⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae (measure_ball_pos volume x hδ).ne'
        (ae_restrict_of_ae_restrict_of_subset hball hae)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    intro z hz
    have hunifN : TendstoUniformlyOn (fun j z => T (g (j + N) z)) (fun z => T (G z)) atTop
        (ball x δ) := by
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
      intro ε hε
      exact (tendsto_add_atTop_nat N).eventually (hunif ε hε)
    have hcau := cauchy_map_of_uniformCauchySeqOn_fderiv (f := fun j => m (j + N))
      isOpen_ball (convex_ball x δ).isPreconnected hunifN.uniformCauchySeqOn
      (fun j y hy => hN (j + N) (Nat.le_add_left N j) y hy) hx₀ hz
      ((hx₀t.comp (tendsto_add_atTop_nat N)).cauchy_map)
    obtain ⟨a, ha⟩ := cauchy_map_iff_exists_tendsto.1 hcau
    exact ⟨a, (tendsto_add_atTop_iff_nat (f := fun k => m k z) N).1 ha⟩
  have hconv : ∀ z ∈ (U : Set (EuclideanSpace ℝ (Fin n))),
      ∃ a, Tendsto (fun k => m k z) atTop (𝓝 a) := fun z hz => by
    obtain ⟨δ, hδ, -, -, -, h⟩ := hloc z hz
    exact h z (mem_ball_self hδ)
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => limUnder atTop (fun k => m k z) with hv
  have hvt : ∀ z ∈ (U : Set (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun k => m k z) atTop (𝓝 (v z)) := fun z hz =>
    tendsto_nhds_limUnder (hconv z hz)
  have hderiv : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))), HasFDerivAt v (T (G x)) x := by
    intro x hx
    obtain ⟨δ, hδ, -, hunif, hev, -⟩ := hloc x hx
    have hballN : ball x δ ∈ 𝓝 x := ball_mem_nhds x hδ
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := atTop) (f := m)
      (f' := fun k z => T (g k z)) (g' := fun z => T (G z)) ?_ ?_ ?_
    · exact (tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1 hunif).mono_right
        (le_principal_iff.2 hballN)
    · exact (hev.prod_mk hballN).mono fun p hp => hp.1 p.2 hp.2
    · filter_upwards [U.isOpen.mem_nhds hx] with z hz using hvt z hz
  refine ⟨v, ?_, ?_, ?_⟩
  · have hcont : ContinuousOn (fderiv ℝ v) (U : Set (EuclideanSpace ℝ (Fin n))) :=
      (T.continuous.comp_continuousOn hGc).congr fun z hz => (hderiv z hz).fderiv
    have h := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (f := v) (n := 0)
      U.isOpen).2 ⟨fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt,
        fun h => absurd h (by simp), contDiffOn_zero.2 hcont⟩
    simpa using h
  · filter_upwards [hae, ae_restrict_mem U.isOpen.measurableSet] with z hz hzU
    exact tendsto_nhds_unique (hvt z hzU) hz
  · intro x hx e
    rw [(hderiv x hx).fderiv, hT, InnerProductSpace.toDual_apply_apply]

/-- Statement of the C¹ representative lemma. -/
theorem section3_c1_representative : section3_c1_representative_statement :=
  fun _ _ _ _ hfG hGc => section3_c1_representative_aux hfG hGc

end PaperFormalization.Internal

end
