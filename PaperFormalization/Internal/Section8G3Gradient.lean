module

public import PaperFormalization.Internal.Section8StatementsSep
public import PaperFormalization.Internal.Section8G3Flux
public import PaperFormalization.Internal.Section8G3Step
import PaperFormalization.Internal.Section5UHInclusionNorms
import PaperFormalization.Internal.Section2PhaseBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Section 8, the inclusion gradient estimate: the variable-bonding inclusion-gradient assembly

`section8_inclusion_gradient : A52.s8_inclusion_gradient_statement` (the inclusion Neumann `C^{1,β}` estimate is the statement's own premise).
Per inclusion: flux (`section8_g3_inclusion_flux`), then the inclusion Neumann `C^{1,β}` estimate through `section8_g3_gradient_step`; the two
local functions are glued on the disjoint open sets. Constant `CN₀ + CN₁` times
`L^β + (2 + 1/k₀)/γ₀ + 2 max(Λ,0) L^{1-β}/γ₀²`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators
open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_inclusion_gradient : A52.s8_inclusion_gradient_statement := by
  classical
  intro hNeu n hn σ β hβ0 hβ1 γ₀ Λ k₀ hγ₀ hk₀ B hBb hBc
  choose CN hCN hNeuB using fun i : Fin 2 => hNeu n hn σ β hβ0 hβ1 (B i) (hBb i) (hBc i)
  choose LB hLB using fun i : Fin 2 => Metric.isBounded_iff.mp (hBb i)
  set L : ℝ := max (max (LB 0) (LB 1)) 0 with hLdef
  have hL0 : 0 ≤ L := le_max_right _ _
  have hLi : ∀ i, LB i ≤ L := by
    intro i
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  set Λ₁ : ℝ := max Λ 0 with hΛ₁
  have hΛ₁0 : 0 ≤ Λ₁ := le_max_right _ _
  set A : ℝ := L ^ (β : ℝ) + ((2 + 1 / k₀) / γ₀ + 2 * Λ₁ * L ^ (1 - (β : ℝ)) / γ₀ ^ 2) with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  have hCN0 : 0 < CN 0 + CN 1 := add_pos (hCN 0) (hCN 1)
  refine ⟨(CN 0 + CN 1) * A, mul_pos hCN0 hA0, ?_⟩
  intro Ω D c hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u
    hγb hγlip hkk₀ hDc hsol U K vPlus vM hK hvPc hvPae hvPH hvMc hvMae hvMsup hvMsemi
  have hcldis := section2_closure_inclusions_disjoint n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have hd01 : Disjoint (D 0 : Set (EuclideanSpace ℝ (Fin n))) (D 1 : Set _) :=
    hcldis.mono subset_closure subset_closure
  have hsubV : ∀ i, D i ≤ D 0 ⊔ D 1 := by
    intro i
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  have hsubVs : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 := by
    intro i x hx
    fin_cases i
    · exact Or.inl hx
    · exact Or.inr hx
  have key : ∀ i, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ∃ a : ℝ,
      ContDiffOn ℝ 1 v (D i : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∀ᵐ x ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n))),
        v x + a = (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) x) ∧
      section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ v) +
          section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ v) ≤
        ENNReal.ofReal (CN i * (K / k i * A)) := by
    intro i
    have hDib : Bornology.IsBounded (D i : Set (EuclideanSpace ℝ (Fin n))) :=
      hΩ_bounded.subset (hD_inside i)
    have hLD : ∀ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D i : Set (EuclideanSpace ℝ (Fin n))), dist x y ≤ L := by
      rw [hDc i]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      show dist (x + c i) (y + c i) ≤ L
      rw [dist_add_right]
      exact (hLB i hx hy).trans (hLi i)
    have hflux := section8_g3_inclusion_flux n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u hsol vPlus vM hvPc hvPae hvMc hvMae i
    exact section8_g3_gradient_step β (D i) (D 0 ⊔ D 1) (hsubV i) hDib
      ⟨u.val.snd, u.property.2⟩ vPlus vM K (k i) γ₀ Λ₁ k₀ L (CN i) (γ i) (by exact_mod_cast hβ1) hΛ₁0
      hK (hk i) hγ₀ hk₀ (fun x hx => (hγb i x hx).1)
      (fun x hx y hy => (hγlip i x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
      (hkk₀ i) hL0 hLD ((hvPc i).mono Set.subset_union_right) (hvPH i) (hvMc i)
      (hvMae.filter_mono (ae_mono (Measure.restrict_mono_set _ (hsubVs i)))) (hvMsup i)
      (hvMsemi i) hflux (hNeuB i (c i) (D i) (hDc i))
  choose v a hvC hvae hvb using key
  have hnot1 : ∀ x ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), x ∉ (D 0 : Set _) :=
    fun x hx h0 => Set.disjoint_left.mp hd01 h0 hx
  let vMinus : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => if x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) then v 0 x + a 0 else v 1 x + a 1
  have hvM0 : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))), vMinus x = v 0 x + a 0 :=
    fun x hx => by simp only [vMinus, hx, ↓reduceIte]
  have hvM1 : ∀ x ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), vMinus x = v 1 x + a 1 :=
    fun x hx => by simp only [vMinus, hnot1 x hx, ↓reduceIte]
  have hvMi : ∀ i, ∀ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))), vMinus x = v i x + a i := by
    intro i
    fin_cases i
    · exact hvM0
    · exact hvM1
  refine ⟨vMinus, ?_, ?_, ?_⟩
  · rw [Filter.EventuallyEq, ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hvae 0, ae_restrict_mem (D 0).isOpen.measurableSet] with x h1 hx
      rw [hvMi 0 x hx, h1]
    · filter_upwards [hvae 1, ae_restrict_mem (D 1).isOpen.measurableSet] with x h1 hx
      rw [hvMi 1 x hx, h1]
  · intro i
    exact ((hvC i).add (contDiffOn_const (c := a i))).congr (hvMi i)
  · intro i
    have hfd : ∀ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))),
        fderiv ℝ vMinus x = fderiv ℝ (v i) x := by
      intro x hx
      have hev : vMinus =ᶠ[𝓝 x] fun y => v i y + a i :=
        Filter.eventually_of_mem ((D i).isOpen.mem_nhds hx) (hvMi i)
      rw [hev.fderiv_eq, fderiv_add_const]
    rw [section5_incl_supNorm_congr hfd, section5_incl_holderSeminorm_congr β hfd]
    refine (hvb i).trans (ENNReal.ofReal_le_ofReal ?_)
    have hKk : 0 ≤ K / k i := div_nonneg hK (hk i).le
    have hCi : CN i ≤ CN 0 + CN 1 := by
      fin_cases i
      · exact le_add_of_nonneg_right (hCN 1).le
      · exact le_add_of_nonneg_left (hCN 0).le
    calc CN i * (K / k i * A) ≤ (CN 0 + CN 1) * (K / k i * A) :=
          mul_le_mul_of_nonneg_right hCi (by positivity)
      _ = (CN 0 + CN 1) * A * (K / k i) := by ring

end PaperFormalization.Internal

end
