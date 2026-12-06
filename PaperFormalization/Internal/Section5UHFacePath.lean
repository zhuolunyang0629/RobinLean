module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Face step of Lemma 5.5: the path estimate

A function `v` differentiable on `W` with `‖Dv‖ ≤ K₁` on `W \ G` (`G` closed) and with a `β`-Hölder
bound `K₂` between points of `W ∩ G` changes by at most `2 K₁ ℓ + K₂ ℓ^β` along a `C¹` path in `W` of speed
`≤ ℓ` on `[0, 1]`: the path is in `W \ G` before its first and after its last visit of `G`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gradient bound before `b`: `|v (p b) - v (p 0)| ≤ K₁ ℓ b` when `p [0, b)` avoids `G`. -/
theorem section5_uh_face_path_piece {v : E → ℝ} {W G : Set E} {K₁ ℓ : ℝ} (hK₁ : 0 ≤ K₁)
    (hv : ∀ x ∈ W, DifferentiableAt ℝ v x) (hgrad : ∀ x ∈ W, x ∉ G → ‖fderiv ℝ v x‖ ≤ K₁)
    {p p' : ℝ → E} (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p (p' t) t)
    (hp' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p' t‖ ≤ ℓ) (hpW : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ W)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hG : ∀ t ∈ Set.Ico (0 : ℝ) b, p t ∉ G) :
    |v (p b) - v (p 0)| ≤ K₁ * ℓ * b := by
  have hsub : Set.Icc (0 : ℝ) b ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc le_rfl hb.2
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) b, HasDerivWithinAt (fun s => v (p s))
      (fderiv ℝ v (p t) (p' t)) (Set.Icc 0 b) t := fun t ht =>
    ((hv (p t) (hpW t (hsub ht))).hasFDerivAt.comp_hasDerivAt t (hp t (hsub ht))).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) b, ‖fderiv ℝ v (p t) (p' t)‖ ≤ K₁ * ℓ := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := hsub (Set.Ico_subset_Icc_self ht)
    exact ((fderiv ℝ v (p t)).le_opNorm (p' t)).trans
      (mul_le_mul (hgrad _ (hpW t htI) (hG t ht)) (hp' t htI) (norm_nonneg _) hK₁)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b (Set.right_mem_Icc.2 hb.1)
  rw [Real.norm_eq_abs, sub_zero] at this
  exact this

/-- The path estimate. -/
theorem section5_uh_face_path_estimate {v : E → ℝ} {W G : Set E} {β : ℝ≥0} {K₁ K₂ ℓ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hℓ : 0 ≤ ℓ)
    (hv : ∀ x ∈ W, DifferentiableAt ℝ v x) (hgrad : ∀ x ∈ W, x ∉ G → ‖fderiv ℝ v x‖ ≤ K₁)
    (hhol : ∀ x ∈ W, x ∈ G → ∀ y ∈ W, y ∈ G → |v x - v y| ≤ K₂ * ‖x - y‖ ^ (β : ℝ))
    (hGc : IsClosed G)
    {p p' : ℝ → E} (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p (p' t) t)
    (hp' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p' t‖ ≤ ℓ) (hpW : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ W) :
    |v (p 1) - v (p 0)| ≤ 2 * K₁ * ℓ + K₂ * ℓ ^ (β : ℝ) := by
  have hKℓ : 0 ≤ K₁ * ℓ := mul_nonneg hK₁ hℓ
  have hK₂ℓ : 0 ≤ K₂ * ℓ ^ (β : ℝ) := mul_nonneg hK₂ (Real.rpow_nonneg hℓ _)
  by_cases hT : ∃ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ G
  · -- first and last visits of `G`
    let T : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ p ⁻¹' G
    have hpc : ContinuousOn p (Set.Icc (0 : ℝ) 1) := fun t ht => (hp t ht).continuousAt.continuousWithinAt
    have hTc : IsClosed T := hpc.preimage_isClosed_of_isClosed isClosed_Icc hGc
    have hTne : T.Nonempty := by
      have h := hT
      exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩
    have hTb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
    have hTa : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
    have h1 : sInf T ∈ T := hTc.csInf_mem hTne hTb
    have h2 : sSup T ∈ T := hTc.csSup_mem hTne hTa
    have h12 : sInf T ≤ sSup T := csInf_le_csSup hTne hTb hTa
    -- before the first visit
    have hA : |v (p (sInf T)) - v (p 0)| ≤ K₁ * ℓ * sInf T :=
      section5_uh_face_path_piece hK₁ hv hgrad hp hp' hpW h1.1 (fun t ht hpt =>
        absurd (csInf_le hTb ⟨⟨ht.1, ht.2.le.trans h1.1.2⟩, hpt⟩) (not_le.2 ht.2))
    -- after the last visit (reversed path)
    have hq : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => p (1 - s)) ((-1 : ℝ) • p' (1 - s)) s := by
      intro s hs
      have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact (hp (1 - s) hs').scomp s ((hasDerivAt_id s).const_sub 1)
    have hq' : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(-1 : ℝ) • p' (1 - s)‖ ≤ ℓ := by
      intro s hs
      rw [norm_smul, norm_neg, norm_one, one_mul]
      exact hp' _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hqW : ∀ s ∈ Set.Icc (0 : ℝ) 1, p (1 - s) ∈ W := fun s hs =>
      hpW _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hB := section5_uh_face_path_piece (p := fun s => p (1 - s)) hK₁ hv hgrad hq hq' hqW
      (b := 1 - sSup T) ⟨by linarith [h2.1.2], by linarith [h2.1.1]⟩ (fun s hs hps =>
        absurd (le_csSup hTa ⟨⟨by linarith [hs.2, h2.1.1], by linarith [hs.1]⟩, hps⟩)
          (not_le.2 (by linarith [hs.2])))
    simp only [sub_sub_cancel, sub_zero] at hB
    -- between the visits
    have hpd : ‖p (sSup T) - p (sInf T)‖ ≤ ℓ * (sSup T - sInf T) := by
      have hsub : Set.Icc (sInf T) (sSup T) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc h1.1.1 h2.1.2
      exact norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t ht => (hp t (hsub ht)).hasDerivWithinAt)
        (fun t ht => hp' t (hsub (Set.Ico_subset_Icc_self ht))) (sSup T) (Set.right_mem_Icc.2 h12)
    have hpd' : ‖p (sInf T) - p (sSup T)‖ ≤ ℓ := by
      rw [norm_sub_rev]
      refine hpd.trans ?_
      have : sSup T - sInf T ≤ 1 := by linarith [h1.1.1, h2.1.2]
      nlinarith
    have hC : |v (p (sInf T)) - v (p (sSup T))| ≤ K₂ * ℓ ^ (β : ℝ) :=
      (hhol _ (hpW _ h1.1) h1.2 _ (hpW _ h2.1) h2.2).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hpd' β.coe_nonneg) hK₂)
    have hA' : K₁ * ℓ * sInf T ≤ K₁ * ℓ := mul_le_of_le_one_right hKℓ h1.1.2
    have hB' : K₁ * ℓ * (1 - sSup T) ≤ K₁ * ℓ :=
      mul_le_of_le_one_right hKℓ (by linarith [h2.1.1])
    have t1 := abs_sub_le (v (p 1)) (v (p (sSup T))) (v (p 0))
    have t2 := abs_sub_le (v (p (sSup T))) (v (p (sInf T))) (v (p 0))
    have e1 := abs_sub_comm (v (p 1)) (v (p (sSup T)))
    have e2 := abs_sub_comm (v (p (sSup T))) (v (p (sInf T)))
    linarith
  · push Not at hT
    have h := section5_uh_face_path_piece hK₁ hv hgrad hp hp' hpW (Set.right_mem_Icc.2 zero_le_one)
      (fun t ht => hT t (Set.Ico_subset_Icc_self ht))
    rw [mul_one] at h
    linarith

end PaperFormalization.Internal
