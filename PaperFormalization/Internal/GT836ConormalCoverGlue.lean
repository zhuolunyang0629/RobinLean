module

public import PaperFormalization.Internal.GT836BundleRepresentativesGluing
public import PaperFormalization.Internal.Section2NormGluing

/-! # Local conormal estimate: gluing local `C¹,β` patches -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization.Section2

/-- Pointwise consequences of a `section2C1BetaNorm` bound by a finite real `K`. -/
theorem gt836_v10_norm_le_bounds {n : ℕ} {β : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {hv : ∀ x ∈ S, DifferentiableAt ℝ v x} {K : ℝ}
    (hK : 0 ≤ K) (h : section2C1BetaNorm β S ⟨v, hv⟩ ≤ ENNReal.ofReal K) :
    (∀ z ∈ S, |v z| ≤ K) ∧ (∀ z ∈ S, ‖fderiv ℝ v z‖ ≤ K) ∧
      ∀ z ∈ S, ∀ z' ∈ S, ‖fderiv ℝ v z - fderiv ℝ v z'‖ ≤ K * dist z z' ^ (β : ℝ) := by
  unfold section2C1BetaNorm at h
  have h1 : Section3.section3SupNorm S v ≤ ENNReal.ofReal K :=
    le_trans (le_trans le_self_add le_self_add) h
  have h2 : Section3.section3SupNorm S (fderiv ℝ v) ≤ ENNReal.ofReal K :=
    le_trans (le_trans le_add_self le_self_add) h
  have h3 : Section3.section3HolderSeminorm β S (fderiv ℝ v) ≤ ENNReal.ofReal K :=
    le_trans le_add_self h
  refine ⟨fun z hz => ?_, (section3SupNorm_le_iff S _ K hK).1 h2, ?_⟩
  · simpa [Real.norm_eq_abs] using (section3SupNorm_le_iff S v K hK).1 h1 z hz
  · intro z hz z' hz'
    have hH := (section3HolderSeminorm_le_iff_holderWith β S (fderiv ℝ v) K hK).1 h3
    have := hH.dist_le (⟨z, hz⟩ : S) ⟨z', hz'⟩
    simp only [Subtype.dist_eq] at this
    rw [dist_eq_norm (fderiv ℝ v z)] at this
    exact this

/-- Gluing of local `C¹,β` patches: if every point of the open set `S` has an open patch containing
all points of `S` at distance `< s₀`, with a `C¹` representative of `f` whose `section2C1BetaNorm`
on the patch is at most `K`, then `f` has a `C¹` representative on `S` with norm
`≤ (3 + 2 / s₀^β) K` (gluing of representatives for the representative, all-pairs gluing for the estimate). -/
theorem gt836_v10_glue {n : ℕ} (β : ℝ≥0) (hβ : 0 < β) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : IsOpen S) (f : EuclideanSpace ℝ (Fin n) → ℝ) (s₀ : ℝ) (hs₀ : 0 < s₀) (K : ℝ≥0∞)
    (hpatch : ∀ x ∈ S, ∃ (O : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen O ∧ (∀ x' ∈ S, dist x x' < s₀ → x' ∈ O) ∧ ContDiffOn ℝ 1 v O ∧
      v =ᵐ[volume.restrict O] f ∧
      ∃ hv : ∀ z ∈ O, DifferentiableAt ℝ v z, section2C1BetaNorm β O ⟨v, hv⟩ ≤ K) :
    ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : ∀ x ∈ S, DifferentiableAt ℝ w x),
      ContDiffOn ℝ 1 w S ∧ w =ᵐ[volume.restrict S] f ∧
      section2C1BetaNorm β S ⟨w, hw⟩ ≤ ENNReal.ofReal (3 + 2 / s₀ ^ (β : ℝ)) * K := by
  classical
  choose! O v hO hcl hC hae hK using hpatch
  have hxO : ∀ x ∈ S, x ∈ O x := fun x hx => hcl x hx x hx (by simpa using hs₀)
  obtain ⟨w, hwC, hwae, hweq⟩ := GT836Bundle.representatives_gluing n S ⟨S, hS⟩
    (fun x => ⟨O x ∩ S, (hO x x.2).inter hS⟩) f (fun x => v x)
    (fun x => show O x ∩ S ⊆ S from Set.inter_subset_right)
    (fun x hx => ⟨⟨x, hx⟩, hxO x hx, hx⟩)
    (fun x => (hC x x.2).mono Set.inter_subset_left)
    (fun x => ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hae x x.2))
  have hw : ∀ x ∈ S, DifferentiableAt ℝ w x := fun x hx =>
    (hwC.differentiableOn one_ne_zero x hx).differentiableAt (hS.mem_nhds hx)
  have heq : ∀ x ∈ S, ∀ z ∈ O x ∩ S, w z = v x z := fun x hx z hz => hweq ⟨x, hx⟩ hz
  have hfd : ∀ x ∈ S, ∀ z ∈ O x ∩ S, fderiv ℝ w z = fderiv ℝ (v x) z := by
    intro x hx z hz
    have hnhds : O x ∩ S ∈ 𝓝 z := ((hO x hx).inter hS).mem_nhds hz
    exact Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem hnhds (heq x hx))
  refine ⟨w, hw, hwC, hwae, ?_⟩
  have hc0 : 0 < 3 + 2 / s₀ ^ (β : ℝ) := by positivity
  by_cases hKt : K = ⊤
  · rw [hKt, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne']
    exact le_top
  set K' := K.toReal with hK'def
  have hK'0 : 0 ≤ K' := ENNReal.toReal_nonneg
  have hKK : K = ENNReal.ofReal K' := (ENNReal.ofReal_toReal hKt).symm
  have hb : ∀ x ∈ S, (∀ z ∈ O x, |v x z| ≤ K') ∧ (∀ z ∈ O x, ‖fderiv ℝ (v x) z‖ ≤ K') ∧
      ∀ z ∈ O x, ∀ z' ∈ O x, ‖fderiv ℝ (v x) z - fderiv ℝ (v x) z'‖ ≤ K' * dist z z' ^ (β : ℝ) := by
    intro x hx
    obtain ⟨hvx, hbx⟩ := hK x hx
    exact gt836_v10_norm_le_bounds hK'0 (hbx.trans_eq hKK)
  have hA := section2_all_pairs_gluing n β hβ s₀ K' K' K' hs₀ hK'0 hK'0 hK'0 S w hw
    (fun x hx => by
      rw [heq x hx x ⟨hxO x hx, hx⟩, Real.norm_eq_abs]
      exact (hb x hx).1 x (hxO x hx))
    (fun x hx => by
      rw [hfd x hx x ⟨hxO x hx, hx⟩]
      exact (hb x hx).2.1 x (hxO x hx))
    (fun x hx y hy hxy => by
      have hyO : y ∈ O x := hcl x hx y hy hxy
      rw [hfd x hx x ⟨hxO x hx, hx⟩, hfd x hx y ⟨hyO, hy⟩]
      exact (hb x hx).2.2 x (hxO x hx) y hyO)
  refine hA.trans ?_
  rw [hKK, ← ENNReal.ofReal_mul hc0.le]
  apply ENNReal.ofReal_le_ofReal
  have hm : max K' (2 * K' / s₀ ^ (β : ℝ)) ≤ K' + 2 * K' / s₀ ^ (β : ℝ) :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hK'0)
  have he : (3 + 2 / s₀ ^ (β : ℝ)) * K' = 3 * K' + 2 * K' / s₀ ^ (β : ℝ) := by ring
  linarith

end PaperFormalization.Internal

end
