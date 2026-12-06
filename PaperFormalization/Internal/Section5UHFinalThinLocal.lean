module

public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Internal.Section5UHFinalThinEst
public import PaperFormalization.Internal.Section5AffineBridge
public import PaperFormalization.Internal.Section5UHInclusionNorms
public import PaperFormalization.Internal.NormCharacterization
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3SupNorm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Lemma 5.5, thin branch: the reduced local problem (datum decomposition and affine bridge with `b = 0`)

`section5_uh_final_thin_local`: given the local Robin problem on the gap chart `W` with datum `g`, the output of
the datum decomposition for `g` (the affine part `A + bₙ xₙ` and the new datum), and a `C¹` representative `v` of the local solution
with `|v| ≤ K₀`, the affine bridge (`section5_affine_local_bridge`) produces the reduced problem `(w', gN)` for
`V = v - (A + bₙ (Q (x - a)).2)`, with `gN i 0 = 0`, `‖gN i‖_{C^σ} ≤ c_A K₀`, `|V| ≤ c_A K₀` on `W`,
`|bₙ| ≤ c_g / γ₀ · K₀`, where `c_A = C_B c_g + 1 + c_g + c_g / γ₀ · Z`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section5_uh_final_thin_local {n : ℕ} (hn : 2 ≤ n) (σ : ℝ≥0) {γ₀ γ ε R₀ c₁ c₂ K₀ cg CB Zm cA : ℝ}
    (hγ₀ : 0 < γ₀) (hγγ₀ : γ₀ ≤ γ) (hε : 0 < ε) (hR₀ : 0 < R₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hK₀ : 0 ≤ K₀) (hcg : 0 ≤ cg) (hCB : 0 < CB) (hZm : ε / 2 + c₂ * R₀ ^ 2 ≤ Zm)
    (hcA : cA = CB * cg + (1 + cg + cg / γ₀ * Zm))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (hgeo : section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W))
    (hwsol : section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ (fun i => (h i).val) g w)
    (Aff bₙ : ℝ)
    (hg0 : ∀ i, g i 0 - Aff - bₙ * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val 0) -
      γ * ((if i = 0 then bₙ else -bₙ) / Real.sqrt (1 + ‖fderiv ℝ (h i).val 0‖ ^ 2)) = 0)
    (hAbd : |Aff| ≤ cg * K₀) (hbbd : γ * |bₙ| ≤ cg * K₀)
    (hgNew : ∀ i, section3HolderNorm σ (Metric.ball 0 R₀) (fun t => g i t - Aff -
      bₙ * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
      γ * ((if i = 0 then bₙ else -bₙ) / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2))) ≤
        ENNReal.ofReal (CB * (cg * K₀)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hvW : ContDiffOn ℝ 1 v (W : Set (EuclideanSpace ℝ (Fin n))))
    (hvw : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (hv_abs : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |v x| ≤ K₀) :
    ∃ (w' : ↥(Sobolev.h1_subspace W)) (gN : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
      (V : EuclideanSpace ℝ (Fin n) → ℝ),
      |bₙ| ≤ cg / γ₀ * K₀ ∧ (∀ x, V x = v x - (Aff + bₙ * (Q (x - a)).snd)) ∧
      section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ (fun i => (h i).val) gN w' ∧
      ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) ∧
      V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w'.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ cA * K₀) ∧ (∀ i, gN i 0 = 0) ∧
      ∀ i, section3HolderNorm σ (Metric.ball 0 R₀) (gN i) ≤ ENNReal.ofReal (cA * K₀) := by
  have hγ : 0 < γ := lt_of_lt_of_le hγ₀ hγγ₀
  have hbr := section5_affine_local_bridge n hn ε γ R₀ c₁ c₂ hε hγ hR₀ hc₁ hc₂ h hgeo a Q W hb hl hW
    g w hwsol Aff bₙ 0
  obtain ⟨w', gN, hw'ae, hgN, hw'sol⟩ := hbr
  have hgN_eq : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      gN i t = g i t - Aff - bₙ * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
        γ * ((if i = 0 then bₙ else -bₙ) / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)) := by
    intro i t ht
    rw [hgN i t ht]
    simp only [inner_zero_left, sub_zero, neg_zero, zero_add, zero_sub]
  have hgN0 : ∀ i, gN i 0 = 0 := fun i => by
    rw [hgN_eq i 0 (Metric.mem_ball_self hR₀)]
    exact hg0 i
  have hcAe : cA * K₀ = CB * (cg * K₀) + (1 + cg + cg / γ₀ * Zm) * K₀ := by rw [hcA]; ring
  have hgNH : ∀ i, section3HolderNorm σ (Metric.ball 0 R₀) (gN i) ≤ ENNReal.ofReal (cA * K₀) := by
    intro i
    have hcongr := hgN_eq i
    rw [section3HolderNorm_eq_sum, section5_incl_supNorm_congr hcongr,
      section5_incl_holderSeminorm_congr σ hcongr, ← section3HolderNorm_eq_sum]
    refine (hgNew i).trans (ENNReal.ofReal_le_ofReal ?_)
    have hZm0 : 0 ≤ Zm := le_trans (by positivity) hZm
    have hp : 0 ≤ (1 + cg + cg / γ₀ * Zm) * K₀ := by positivity
    linarith only [hcAe, hp]
  have hbₙ_abs : |bₙ| ≤ cg / γ₀ * K₀ := by
    have h1 : γ₀ * |bₙ| ≤ γ * |bₙ| := mul_le_mul_of_nonneg_right hγγ₀ (abs_nonneg bₙ)
    have h2 : |bₙ| * γ₀ ≤ cg * K₀ := by rw [mul_comm |bₙ| γ₀]; exact h1.trans hbbd
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ₀]
    exact h2
  have hsnd_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).snd) :=
    ((WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
      (contDiff_id.sub contDiff_const)
  refine ⟨w', gN, fun x => v x - (Aff + bₙ * (Q (x - a)).snd), hbₙ_abs, fun x => rfl, hw'sol,
    hvW.sub (contDiff_const.add (contDiff_const.mul hsnd_cd)).contDiffOn, ?_, ?_, hgN0, hgNH⟩
  · filter_upwards [hvw, hw'ae] with x h1 h3
    rw [h3, ← h1]
    simp only [inner_zero_left, add_zero]
  · intro x hx
    have hx' : x ∈ section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ := by rw [← hW]; exact hx
    have hz0 := section5_uh_final_gap_snd_le hgeo hc₂ a Q hx'
    have hz : |(Q (x - a)).snd| ≤ Zm := hz0.trans hZm
    have hle := section5_uh_final_affine_abs_le (hv_abs x hx) hAbd hbₙ_abs hz
    have hp : 0 ≤ CB * (cg * K₀) := mul_nonneg hCB.le (mul_nonneg hcg hK₀)
    have he : (1 + cg + cg / γ₀ * Zm) * K₀ = K₀ + cg * K₀ + cg / γ₀ * K₀ * Zm := by ring
    linarith only [hle, hcAe, hp, he]

end PaperFormalization.Internal

end
