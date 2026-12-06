module

public import PaperFormalization.Internal.Section5UHFaceCoreExt
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Face step of Lemma 5.5: gluing the exterior representative and the gap estimate

Abstract configuration: `U = Ω \ closure (D₀ ∪ D₁)`; `v` is differentiable on `U`, bounded by `A`, with
`‖Dv‖ ≤ C_T A` on `{x ∈ U | d(x, D₀ ∪ D₁) < 1/4} \ G₈`; `vP` is continuous on `U` with `‖vP‖_{C^β(G₄)} ≤ C_n A`,
`G₈ ⊆ G₄ ⊆ U`; both represent `g` on `U`. Then the one-sided extension of `v` is continuous on `U ∪ ∂Dᵢ` and
`‖w‖_{C^β(∂Dᵢ)} ≤ (1 + max (2 C_T (1+L) ρ^{1-β} + C_n (1+L)^β) (2/ρ^β)) A`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

variable {n : ℕ}

/-- A Hölder bound on `S ⊆ U` passes to `closure S ∩ U` for `v` continuous on the open set `U`. -/
theorem section5_uh_face_holder_closure {S U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v U) {K : ℝ} {β : ℝ≥0}
    (h : ∀ x ∈ S, ∀ y ∈ S, |v x - v y| ≤ K * ‖x - y‖ ^ (β : ℝ)) :
    ∀ x ∈ U, x ∈ closure S → ∀ y ∈ U, y ∈ closure S → |v x - v y| ≤ K * ‖x - y‖ ^ (β : ℝ) := by
  intro x hxU hxS y hyU hyS
  have hxy : (x, y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hxS, hyS⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 hxy
  have h1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => v p.1) (x, y) :=
    (hv.continuousAt (hU.mem_nhds hxU)).comp continuousAt_fst
  have h2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => v p.2) (x, y) :=
    (hv.continuousAt (hU.mem_nhds hyU)).comp continuousAt_snd
  have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      K * ‖p.1 - p.2‖ ^ (β : ℝ)) :=
    continuous_const.mul ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ => Or.inr β.coe_nonneg)
  have hc : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      |v p.1 - v p.2| - K * ‖p.1 - p.2‖ ^ (β : ℝ)) (x, y) :=
    (continuous_abs.continuousAt.comp (h1.sub h2)).sub h3.continuousAt
  have hle := le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := S ×ˢ S) fun p hp => by
      have := h p.1 hp.1 p.2 hp.2
      show |v p.1 - v p.2| - K * ‖p.1 - p.2‖ ^ (β : ℝ) ≤ 0
      linarith)
  simp only at hle
  linarith

/-- Pointwise form of a `C^β` norm bound. -/
theorem section5_uh_face_holder_pointwise {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ≥0} {K : ℝ} (hK : 0 ≤ K)
    (h : section3HolderNorm β S f ≤ ENNReal.ofReal K) :
    ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * ‖x - y‖ ^ (β : ℝ) := by
  have hs : section3HolderSeminorm β S f ≤ ENNReal.ofReal K := le_add_self.trans h
  have := (section3HolderSeminorm_le_iff_all_pairs β S f K hK).1 hs
  intro x hx y hy
  have hxy := this ⟨x, hx⟩ ⟨y, hy⟩
  rw [edist_dist, edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg,
    ← ENNReal.ofReal_mul hK] at hxy
  rw [← dist_eq_norm]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hxy

end PaperFormalization.Internal
