module

public import PaperFormalization.Internal.Section5UHFaceExtension
public import PaperFormalization.Internal.NormCharacterization
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-! # Face step of Lemma 5.5: continuity and `C^β` norm of the one-sided extension -/

set_option autoImplicit false

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Local pair bound and sup bound give the all-pairs `β`-Hölder bound. -/
theorem section5_uh_face_all_pairs {β : ℝ≥0} {K₀ A ρ d s : ℝ} (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A)
    (hρ : 0 < ρ) (hd : 0 ≤ d) (hs : |s| ≤ 2 * K₀) (hnear : d < ρ → |s| ≤ A * d ^ (β : ℝ)) :
    |s| ≤ max A (2 * K₀ / ρ ^ (β : ℝ)) * d ^ (β : ℝ) := by
  by_cases hdρ : d < ρ
  · exact (hnear hdρ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd _))
  · have hρd : ρ ≤ d := le_of_not_gt hdρ
    have hρpow : 0 < ρ ^ (β : ℝ) := Real.rpow_pos_of_pos hρ _
    have hpow : ρ ^ (β : ℝ) ≤ d ^ (β : ℝ) := Real.rpow_le_rpow hρ.le hρd β.coe_nonneg
    have h2 : 2 * K₀ ≤ 2 * K₀ / ρ ^ (β : ℝ) * d ^ (β : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρpow]
      exact mul_le_mul_of_nonneg_left hpow (by linarith)
    exact hs.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd _)))

/-- Continuity on `U ∪ Γ` and the `C^β` norm on `Γ` of the one-sided extension. -/
theorem section5_uh_face_extension {n : ℕ} {U Γ : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ≥0} (hβ : 0 < β) {K₀ A ρ : ℝ}
    (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A) (hρ : 0 < ρ)
    (hU : IsOpen U) (hΓU : ∀ x ∈ Γ, x ∉ U)
    (hvc : ContinuousOn v U) (hvb : ∀ x ∈ U, |v x| ≤ K₀)
    (hcl : ∀ x ∈ Γ, x ∈ closure U)
    (hcauchy : ∀ x ∈ Γ, ∀ ζ > 0, ∃ θ > 0, ∀ y ∈ U, ∀ y' ∈ U, dist y x < θ → dist y' x < θ →
      |v y - v y'| < ζ)
    (hpair : ∀ x ∈ Γ, ∀ x' ∈ Γ, dist x x' < ρ → ∀ θ > 0, ∃ y ∈ U, ∃ y' ∈ U,
      dist y x < θ ∧ dist y' x' < θ ∧ |v y - v y'| ≤ A * dist x x' ^ (β : ℝ)) :
    ContinuousOn (section5_uh_face_ext U v) (U ∪ Γ) ∧
    section3HolderNorm β Γ (section5_uh_face_ext U v) ≤
      ENNReal.ofReal (K₀ + max A (2 * K₀ / ρ ^ (β : ℝ))) := by
  set w := section5_uh_face_ext U v with hw
  set D := max A (2 * K₀ / ρ ^ (β : ℝ)) with hD
  have hD0 : 0 ≤ D := hA.trans (le_max_left _ _)
  have hT : ∀ x ∈ Γ, Tendsto v (𝓝[U] x) (𝓝 (w x)) := fun x hx =>
    section5_uh_face_ext_tendsto (hΓU x hx) (hcl x hx) (hcauchy x hx)
  have hsup : ∀ x ∈ Γ, |w x| ≤ K₀ := by
    intro x hx
    have := mem_closure_iff_nhdsWithin_neBot.1 (hcl x hx)
    exact le_of_tendsto ((continuous_abs.tendsto _).comp (hT x hx))
      (eventually_nhdsWithin_of_forall fun y hy => hvb y hy)
  have hall : ∀ x ∈ Γ, ∀ x' ∈ Γ, |w x - w x'| ≤ D * dist x x' ^ (β : ℝ) := by
    intro x hx x' hx'
    refine section5_uh_face_all_pairs hK₀ hA hρ dist_nonneg ?_ fun hlt =>
      section5_uh_face_ext_pair (hT x hx) (hT x' hx') (hpair x hx x' hx' hlt)
    have t := abs_sub_le (w x) 0 (w x')
    rw [sub_zero, zero_sub, abs_neg] at t
    linarith [hsup x hx, hsup x' hx']
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hx with hxU | hxΓ
    · have hc : ContinuousAt w x := (hvc.continuousAt (hU.mem_nhds hxU)).congr
        (Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy =>
          (section5_uh_face_ext_of_mem v hy).symm)
      exact hc.continuousWithinAt
    · refine ContinuousWithinAt.union ?_ ?_
      · exact (hT x hxΓ).congr' (eventually_nhdsWithin_of_forall fun y hy =>
          (section5_uh_face_ext_of_mem v hy).symm)
      · have hg : Tendsto (fun y => D * dist y x ^ (β : ℝ)) (𝓝[Γ] x) (𝓝 0) := by
          have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) => D * dist y x ^ (β : ℝ)) :=
            ((continuous_id.dist continuous_const).rpow_const fun _ => Or.inr β.coe_nonneg).const_mul D
          have h0 : D * dist x x ^ (β : ℝ) = 0 := by
            rw [dist_self, Real.zero_rpow (x := (β : ℝ)) (by exact_mod_cast hβ.ne'), mul_zero]
          exact h0 ▸ (hc.tendsto x).mono_left nhdsWithin_le_nhds
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun y => dist_nonneg)
          (eventually_nhdsWithin_of_forall fun y hy => ?_) hg)
        rw [Real.dist_eq]
        exact hall y hy x hxΓ
  · have hs : section3SupNorm Γ w ≤ ENNReal.ofReal K₀ :=
      (section3SupNorm_le_iff Γ w K₀ hK₀).2 fun x hx => by rw [Real.norm_eq_abs]; exact hsup x hx
    have hh : section3HolderSeminorm β Γ w ≤ ENNReal.ofReal D := by
      refine (section3HolderSeminorm_le_iff_all_pairs β Γ w D hD0).2 fun x y => ?_
      rw [edist_dist, edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg,
        ← ENNReal.ofReal_mul hD0]
      exact ENNReal.ofReal_le_ofReal (hall x x.2 y y.2)
    rw [section3HolderNorm, ENNReal.ofReal_add hK₀ hD0]
    exact add_le_add hs hh

end PaperFormalization.Internal
