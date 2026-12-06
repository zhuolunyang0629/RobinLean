module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section5UHFinalThinEst
public import PaperFormalization.Internal.Section5UHInclusionNorms
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # The variable Lemma 5.5 thin branch: the reduced variable local problem (vertical affine datum + affine bridge with `b = 0`)

`section8_l55_thin_local`: copy of the Section 5 `section5_uh_final_thin_local` with the affine local bridge replaced by the variable affine bridge
(`s8_affine_bridge_statement`, face coefficients `Γᵢ(t)` in the Robin shift) and the vertical affine datum by
`section8_l55_vertical_affine_datum` ( `|A| ≤ 3 c_g K₀`, `|bₙ| ≤ c_g K₀/γ₀`). Given the variable local Robin problem
on the gap chart `W` with datum `g` and a `C¹` representative `v` with `|v| ≤ K₀`, it produces the reduced problem
`(w', gN)` for `V = v - (A + bₙ (Q (x - a)).2)`, with `gN i 0 = 0`, `‖gN i‖_{C^θ} ≤ c_A K₀`, `|V| ≤ c_A K₀` on `W`,
where `c_A = C_B c_g + 1 + 3 c_g + c_g/γ₀ · Z`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_l55_thin_local (hAFF : s8_affine_bridge_statement) {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0)
    {γ₀ Λ ε R₀ c₁ c₂ K₀ cg CB Zm cA : ℝ}
    (hγ₀ : 0 < γ₀) (hε : 0 < ε) (hR₀ : 0 < R₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hK₀ : 0 ≤ K₀) (hcg : 0 ≤ cg) (hCB : 0 < CB) (hZm : ε / 2 + c₂ * R₀ ^ 2 ≤ Zm)
    (hcA : cA = CB * cg + (1 + 3 * cg + cg / γ₀ * Zm))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (hgeo : section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀)
    (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W))
    (hFB : s8FaceBonding R₀ γ₀ Λ Γ)
    (hwsol : s8LocalSol n hn W hb hl a Q ε R₀ Γ (fun i => (h i).val) g w)
    (Aff bₙ : ℝ)
    (hg0 : ∀ i, g i 0 - Aff - bₙ * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val 0) -
      Γ i 0 * ((if i = 0 then bₙ else -bₙ) / Real.sqrt (1 + ‖fderiv ℝ (h i).val 0‖ ^ 2)) = 0)
    (hAbd : |Aff| ≤ 3 * (cg * K₀)) (hbbd : |bₙ| ≤ cg * K₀ / γ₀)
    (hgNew : ∀ i, section3HolderNorm θ (Metric.ball 0 R₀) (fun t => g i t - Aff -
      bₙ * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
      Γ i t * ((if i = 0 then bₙ else -bₙ) / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2))) ≤
        ENNReal.ofReal (CB * (cg * K₀)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hvW : ContDiffOn ℝ 1 v (W : Set (EuclideanSpace ℝ (Fin n))))
    (hvw : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (hv_abs : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |v x| ≤ K₀) :
    ∃ (w' : ↥(Sobolev.h1_subspace W)) (gN : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
      (V : EuclideanSpace ℝ (Fin n) → ℝ),
      |bₙ| ≤ cg / γ₀ * K₀ ∧ (∀ x, V x = v x - (Aff + bₙ * (Q (x - a)).snd)) ∧
      s8LocalSol n hn W hb hl a Q ε R₀ Γ (fun i => (h i).val) gN w' ∧
      ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))) ∧
      V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (w'.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      (∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), |V x| ≤ cA * K₀) ∧ (∀ i, gN i 0 = 0) ∧
      ∀ i, section3HolderNorm θ (Metric.ball 0 R₀) (gN i) ≤ ENNReal.ofReal (cA * K₀) := by
  have hbr := hAFF n hn ε R₀ c₁ c₂ γ₀ Λ hε hγ₀ hR₀ hc₁ hc₂ h hgeo a Q W hb hl hW Γ g w hFB hwsol Aff bₙ 0
  obtain ⟨w', gN, hw'ae, hgN, hw'sol⟩ := hbr
  have hgN_eq : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      gN i t = g i t - Aff - bₙ * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
        Γ i t * ((if i = 0 then bₙ else -bₙ) / Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)) := by
    intro i t ht
    rw [hgN i t ht]
    simp only [inner_zero_left, sub_zero, neg_zero, zero_add, zero_sub]
  have hgN0 : ∀ i, gN i 0 = 0 := fun i => by
    rw [hgN_eq i 0 (Metric.mem_ball_self hR₀)]
    exact hg0 i
  have hcAe : cA * K₀ = CB * (cg * K₀) + (1 + 3 * cg + cg / γ₀ * Zm) * K₀ := by rw [hcA]; ring
  have hgNH : ∀ i, section3HolderNorm θ (Metric.ball 0 R₀) (gN i) ≤ ENNReal.ofReal (cA * K₀) := by
    intro i
    have hcongr := hgN_eq i
    rw [section3HolderNorm_eq_sum, section5_incl_supNorm_congr hcongr,
      section5_incl_holderSeminorm_congr θ hcongr, ← section3HolderNorm_eq_sum]
    refine (hgNew i).trans (ENNReal.ofReal_le_ofReal ?_)
    have hZm0 : 0 ≤ Zm := le_trans (by positivity) hZm
    have hp : 0 ≤ (1 + 3 * cg + cg / γ₀ * Zm) * K₀ := by positivity
    linarith only [hcAe, hp]
  have hbₙ_abs : |bₙ| ≤ cg / γ₀ * K₀ := by rw [div_mul_eq_mul_div]; exact hbbd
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
    have hAbd' : |Aff| ≤ 3 * cg * K₀ := by rw [mul_assoc]; exact hAbd
    have hle := section5_uh_final_affine_abs_le (hv_abs x hx) hAbd' hbₙ_abs hz
    have hp : 0 ≤ CB * (cg * K₀) := mul_nonneg hCB.le (mul_nonneg hcg hK₀)
    have he : (1 + 3 * cg + cg / γ₀ * Zm) * K₀ = K₀ + 3 * cg * K₀ + cg / γ₀ * K₀ * Zm := by ring
    linarith only [hle, hcAe, hp, he]

end PaperFormalization.Internal

end
