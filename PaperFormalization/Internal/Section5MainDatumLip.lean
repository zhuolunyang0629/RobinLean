module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Algebra.Order.Group
public import PaperFormalization.Internal.Section5UHContactChart
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # DATUM: Lipschitz bound along a face from interior paths (Theorems 1.1 / 1.5)

If `v` is continuous on `closure D` with `‖Dv‖ ≤ L` on `D`, the face `t ↦ c + Qᵀ(t, k t)` lies in `closure D`
with `‖Dk‖ ≤ M`, and locally uniformly the shifted face points `face(t) + s w` (`s > 0` small) lie in `D`, then
`v ∘ face` is `(1 + M) L`-Lipschitz on the ball: compactness of the segment gives one shift `s` for the whole
segment, the mean value inequality runs along the shifted segment inside `D`, and `s → 0⁺` by continuity. -/

set_option autoImplicit false

public section

open Filter Set
open scoped Topology

namespace PaperFormalization.Internal

variable {n : ℕ}

/-- The Lipschitz bound of `v ∘ face`. -/
theorem section5_main_datum_lip {D : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {L M R₀ : ℝ} (hL : 0 ≤ L)
    (hvc : ContinuousOn v (closure D)) (hvd : ∀ x ∈ D, DifferentiableAt ℝ v x)
    (hvL : ∀ x ∈ D, ‖fderiv ℝ v x‖ ≤ L)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (c : EuclideanSpace ℝ (Fin n)) {k : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hkd : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, DifferentiableAt ℝ k t)
    (hkM : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, ‖fderiv ℝ k t‖ ≤ M)
    (hcl : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      c + Q.symm (WithLp.toLp 2 (t, k t)) ∈ closure D)
    (w : EuclideanSpace ℝ (Fin n))
    (hside : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin (n - 1)) in 𝓝 (0, t), 0 < z.1 →
        c + Q.symm (WithLp.toLp 2 (z.2, k z.2)) + z.1 • w ∈ D)
    {t t' : EuclideanSpace ℝ (Fin (n - 1))} (ht : t ∈ Metric.ball 0 R₀) (ht' : t' ∈ Metric.ball 0 R₀) :
    |v (c + Q.symm (WithLp.toLp 2 (t, k t))) - v (c + Q.symm (WithLp.toLp 2 (t', k t')))| ≤
      (1 + M) * L * ‖t - t'‖ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun θ => t' + θ • (t - t')
  have hγc : Continuous γ := by fun_prop
  have hseg : ∀ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀ :=
    fun θ hθ => (convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀).add_smul_sub_mem ht' ht hθ
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image hγc
  have hKsub : γ '' Icc 0 1 ⊆ Metric.ball 0 R₀ := by
    rintro _ ⟨θ, hθ, rfl⟩; exact hseg θ hθ
  have hγ0 : γ 0 = t' := by simp [γ]
  have hγ1 : γ 1 = t := by simp [γ]
  have htK : t ∈ γ '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩
  have ht'K : t' ∈ γ '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩
  have hunif : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ τ ∈ γ '' Icc 0 1, 0 < s →
      c + Q.symm (WithLp.toLp 2 (τ, k τ)) + s • w ∈ D :=
    hK.eventually_forall_of_forall_eventually (fun τ hτ => hside τ (hKsub hτ))
  have hunif' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ τ ∈ γ '' Icc 0 1,
      c + Q.symm (WithLp.toLp 2 (τ, k τ)) + s • w ∈ D := by
    filter_upwards [nhdsWithin_le_nhds hunif, self_mem_nhdsWithin] with s hs hs0
    exact fun τ hτ => hs τ hτ hs0
  -- the derivative of the shifted face along the segment
  let Ψ : (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.toContinuousLinearMap
  have hP : ∀ (s θ : ℝ), θ ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun θ : ℝ => c + Q.symm (WithLp.toLp 2 (γ θ, k (γ θ))) + s • w)
        (Q.symm (WithLp.toLp 2 (t - t', fderiv ℝ k (γ θ) (t - t')))) θ := by
    intro s θ hθ
    have hy : HasDerivAt γ (t - t') θ := by
      have h1 := ((hasDerivAt_id θ).smul_const (t - t')).const_add t'
      simp only [id_eq, one_smul] at h1
      exact h1
    have hky := (hkd _ (hseg θ hθ)).hasFDerivAt.comp_hasDerivAt θ hy
    have hpair := hy.prodMk hky
    exact ((Ψ.hasFDerivAt.comp_hasDerivAt θ hpair).const_add c).add_const (s • w)
  have hbound : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖Q.symm (WithLp.toLp 2 (t - t', fderiv ℝ k (γ θ) (t - t')))‖ ≤ (1 + M) * ‖t - t'‖ := by
    intro θ hθ
    refine (section5F_norm_le Q _ _).trans ?_
    have h0 := (fderiv ℝ k (γ θ)).le_opNorm (t - t')
    have h1 : |fderiv ℝ k (γ θ) (t - t')| ≤ M * ‖t - t'‖ := by
      rw [← Real.norm_eq_abs]
      exact h0.trans (mul_le_mul_of_nonneg_right (hkM _ (hseg θ hθ)) (norm_nonneg _))
    nlinarith [norm_nonneg (t - t')]
  have hest : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |v (c + Q.symm (WithLp.toLp 2 (t, k t)) + s • w) - v (c + Q.symm (WithLp.toLp 2 (t', k t')) + s • w)| ≤
        (1 + M) * L * ‖t - t'‖ := by
    filter_upwards [hunif'] with s hs
    have hin : ∀ θ ∈ Icc (0 : ℝ) 1, c + Q.symm (WithLp.toLp 2 (γ θ, k (γ θ))) + s • w ∈ D :=
      fun θ hθ => hs (γ θ) ⟨θ, hθ, rfl⟩
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun θ : ℝ => v (c + Q.symm (WithLp.toLp 2 (γ θ, k (γ θ))) + s • w))
      (f' := fun θ => fderiv ℝ v (c + Q.symm (WithLp.toLp 2 (γ θ, k (γ θ))) + s • w)
        (Q.symm (WithLp.toLp 2 (t - t', fderiv ℝ k (γ θ) (t - t')))))
      (C := (1 + M) * L * ‖t - t'‖)
      (fun θ hθ => ((hvd _ (hin θ hθ)).hasFDerivAt.comp_hasDerivAt θ (hP s θ hθ)).hasDerivWithinAt)
      (fun θ hθ => by
        have hθ' : θ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hθ
        refine ((fderiv ℝ v _).le_opNorm _).trans ?_
        calc ‖fderiv ℝ v (c + Q.symm (WithLp.toLp 2 (γ θ, k (γ θ))) + s • w)‖ *
              ‖Q.symm (WithLp.toLp 2 (t - t', fderiv ℝ k (γ θ) (t - t')))‖
            ≤ L * ((1 + M) * ‖t - t'‖) :=
              mul_le_mul (hvL _ (hin θ hθ')) (hbound θ hθ') (norm_nonneg _) hL
          _ = (1 + M) * L * ‖t - t'‖ := by ring)
    simp only [hγ0, hγ1, Real.norm_eq_abs] at hmv
    exact hmv
  have hlim : ∀ τ ∈ γ '' Icc 0 1,
      Tendsto (fun s : ℝ => v (c + Q.symm (WithLp.toLp 2 (τ, k τ)) + s • w)) (𝓝[>] 0)
        (𝓝 (v (c + Q.symm (WithLp.toLp 2 (τ, k τ))))) := by
    intro τ hτ
    have h1 : Tendsto (fun s : ℝ => c + Q.symm (WithLp.toLp 2 (τ, k τ)) + s • w) (𝓝[>] 0)
        (𝓝[closure D] (c + Q.symm (WithLp.toLp 2 (τ, k τ)))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Tendsto (fun s : ℝ => c + Q.symm (WithLp.toLp 2 (τ, k τ)) + s • w) (𝓝 0)
            (𝓝 (c + Q.symm (WithLp.toLp 2 (τ, k τ)) + (0 : ℝ) • w)) :=
          ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0)
        rw [zero_smul, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [hunif'] with s hs
        exact subset_closure (hs τ hτ)
    exact (hvc _ (hcl τ (hKsub hτ))).tendsto.comp h1
  have hdiff := ((continuous_abs.tendsto _).comp ((hlim t htK).sub (hlim t' ht'K)))
  exact le_of_tendsto hdiff hest

end PaperFormalization.Internal

end
