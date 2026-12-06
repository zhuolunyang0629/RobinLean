module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Lemma 5.6: differentiability of the boundary values through an upper collar

`v` is `C¹` on the open set `D` with a derivative that extends `β`-Hölder continuously (`Ψ`) to `closure D`; `vM`
agrees with `v` on `D` and is continuous on `closure D`. If `p t + s ν ∈ D` for `0 < s < ρ` and `t` near `t₀`, then
`t ↦ vM (p t)` is differentiable at `t₀` with derivative `Ψ (p t₀) ∘ Dp t₀` (uniform limit of the derivatives of
`t ↦ v (p t + s_m ν)`, `s_m = ρ / (m + 2)`). -/

set_option autoImplicit false

public section

open Filter Topology
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

theorem section5_l56_face_limit
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : IsOpen D) {v vM : E → ℝ} (hv : ContDiffOn ℝ 1 v D)
    (hvM : ∀ x ∈ D, vM x = v x) (hvMc : ContinuousOn vM (closure D))
    {Ψ : E → (E →L[ℝ] ℝ)} (hΨ : ∀ x ∈ D, Ψ x = fderiv ℝ v x) {L : ℝ} (hL : 0 ≤ L)
    {β : ℝ≥0} (hβ : 0 < β)
    (hΨH : ∀ x ∈ closure D, ∀ y ∈ closure D, ‖Ψ x - Ψ y‖ ≤ L * ‖x - y‖ ^ (β : ℝ))
    {p : F → E} {Dp : F → (F →L[ℝ] E)} {A : ℝ} {t₀ : F} {ν : E} (hν : ‖ν‖ = 1) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hp : ∀ t ∈ Metric.ball t₀ ρ, HasFDerivAt p (Dp t) t)
    (hDp : ∀ t ∈ Metric.ball t₀ ρ, ‖Dp t‖ ≤ A)
    (hcol : ∀ t ∈ Metric.ball t₀ ρ, ∀ s : ℝ, 0 < s → s < ρ → p t + s • ν ∈ D) :
    p t₀ ∈ closure D ∧ (∀ K : ℝ, (∀ x ∈ D, |vM x| ≤ K) → |vM (p t₀)| ≤ K) ∧
      HasFDerivAt (fun t => vM (p t)) ((Ψ (p t₀)).comp (Dp t₀)) t₀ := by
  let s : ℕ → ℝ := fun m => ρ / ((m + 2 : ℕ) : ℝ)
  have hs_pos : ∀ m, 0 < s m := fun m => div_pos hρ (by positivity)
  have hs_lt : ∀ m, s m < ρ := fun m => by
    have h1 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    show ρ / ((m + 2 : ℕ) : ℝ) < ρ
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hs_tend : Tendsto s atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat ρ).comp (tendsto_add_atTop_nat 2)
  have hmem : ∀ t ∈ Metric.ball t₀ ρ, ∀ m, p t + s m • ν ∈ D :=
    fun t ht m => hcol t ht (s m) (hs_pos m) (hs_lt m)
  have hconv : ∀ t, Tendsto (fun m => p t + s m • ν) atTop (𝓝 (p t)) := by
    intro t
    have h1 := (tendsto_const_nhds (x := p t)).add (hs_tend.smul_const ν)
    simpa using h1
  have hcl : ∀ t ∈ Metric.ball t₀ ρ, p t ∈ closure D := fun t ht =>
    mem_closure_of_tendsto (hconv t) (Eventually.of_forall (hmem t ht))
  have hlim : ∀ t ∈ Metric.ball t₀ ρ,
      Tendsto (fun m => vM (p t + s m • ν)) atTop (𝓝 (vM (p t))) := by
    intro t ht
    have h1 : Tendsto (fun m => p t + s m • ν) atTop (𝓝[closure D] (p t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hconv t, Eventually.of_forall fun m => subset_closure (hmem t ht m)⟩
    exact ((hvMc (p t) (hcl t ht)).tendsto).comp h1
  have ht₀ : t₀ ∈ Metric.ball t₀ ρ := Metric.mem_ball_self hρ
  refine ⟨hcl t₀ ht₀, fun K hK => ?_, ?_⟩
  · exact le_of_tendsto (hlim t₀ ht₀).abs
      (Eventually.of_forall fun m => hK _ (hmem t₀ ht₀ m))
  have hvd : ∀ x ∈ D, HasFDerivAt v (fderiv ℝ v x) x := fun x hx =>
    ((hv.differentiableOn (by norm_num)).differentiableAt (hD.mem_nhds hx)).hasFDerivAt
  refine hasFDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fun m t => v (p t + s m • ν))
    (f' := fun m t => (fderiv ℝ v (p t + s m • ν)).comp (Dp t))
    (g' := fun t => (Ψ (p t)).comp (Dp t)) Metric.isOpen_ball ?_ ?_ ?_ ht₀
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hb : Tendsto (fun m => L * s m ^ (β : ℝ) * A) atTop (𝓝 0) := by
      have h1 := ((Real.continuous_rpow_const β.coe_nonneg).tendsto 0).comp hs_tend
      rw [Real.zero_rpow (by exact_mod_cast hβ.ne')] at h1
      simpa using (h1.const_mul L).mul_const A
    filter_upwards [(tendsto_order.1 hb).2 ε hε] with m hm t ht
    have hΨm := hΨ _ (hmem t ht m)
    rw [dist_eq_norm, ← hΨm, ← ContinuousLinearMap.sub_comp]
    have hH := hΨH _ (hcl t ht) _ (subset_closure (hmem t ht m))
    rw [sub_add_cancel_left, norm_neg, norm_smul, hν, mul_one,
      Real.norm_of_nonneg (hs_pos m).le] at hH
    calc ‖(Ψ (p t) - Ψ (p t + s m • ν)).comp (Dp t)‖
        ≤ ‖Ψ (p t) - Ψ (p t + s m • ν)‖ * ‖Dp t‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (L * s m ^ (β : ℝ)) * A :=
          mul_le_mul hH (hDp t ht) (norm_nonneg _)
            (mul_nonneg hL (Real.rpow_nonneg (hs_pos m).le _))
      _ < ε := hm
  · intro m t ht
    exact (hvd _ (hmem t ht m)).comp t ((hp t ht).add_const _)
  · intro t ht
    exact (hlim t ht).congr fun m => hvM _ (hmem t ht m)

end PaperFormalization.Internal

end
