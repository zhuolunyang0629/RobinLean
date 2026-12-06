module

public import PaperFormalization.Internal.Section2LocalRegularityOfInputsStatement
public import PaperFormalization.Internal.Section2SepRegularityStatement
public import PaperFormalization.Internal.Section2FixedFamilyStatement
import PaperFormalization.Internal.Section2LocalRegularityOfInputsPatch
import PaperFormalization.Internal.Section2LocalRegularityOfInputsAux
import PaperFormalization.Internal.Section2SepHolderPoint
import PaperFormalization.Internal.Section2SepHolderRobin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Local regularity from separated regularity and fixed-family separation

Fixed-family separation (`s = R₀/8`) gives `r₁`; `r = min(r₁/16, ρ₀/8)`; the separated regularity is
used at `r` and the interior `C¹,β` estimate at `r/8`; the `C¹` representative on all of `U` is the
glued interior representative (`section2_sep_holder_c1_rep`); the bound on `S` follows from the
local estimates at scale `r/8`. `C = (3 + 2/(r/8)^β) max(C_SEP, C₂)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open GT836V12 (gt836_variable_statement)
open Section2FixedFamily

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Local regularity from its parts: separated regularity (`section2_separated_local_regularity_statement`)
and fixed-family separation (`fixed_family_separation_statement`), plus the interior estimate,
gluing of representatives and collar clearance (used directly). -/
theorem section2_tl_of_parts (hSEP : section2_separated_local_regularity_statement)
    (hG02 : fixed_family_separation_statement) : section2_local_regularity_of_inputs_statement := by
  intro hGT hE1 hE2 n hn β hβ0 hβ1 γ₀ hγ₀ R₀ hR₀ B hBb hBc hBβ ρ₀ δ hρ₀ hδ hδρ
  obtain ⟨r₁, hr₁, hG⟩ := hG02 n hn β R₀ (R₀ / 8) B hR₀ (by positivity) (by linarith) hBb hBc
    hBβ
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (r₁ / 16) (ρ₀ / 8) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact lt_min (by positivity) (by positivity)
  have hr1 : r ≤ r₁ / 16 := by rw [hrdef]; exact min_le_left _ _
  have hr2 : r ≤ ρ₀ / 8 := by rw [hrdef]; exact min_le_right _ _
  obtain ⟨CS, hCS, hS⟩ := hSEP hGT hE1 hE2 n hn β hβ0 hβ1 γ₀ hγ₀ B hBb hBc hBβ r hr
  obtain ⟨C₂, hC₂, hI⟩ := section2_sep_holder_v12 hGT n hn β hβ0 hβ1 (r / 8) (by positivity)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max CS C₂ := ⟨_, rfl⟩
  have hK1 : CS ≤ K := hKdef ▸ le_max_left _ _
  have hK2 : C₂ ≤ K := hKdef ▸ le_max_right _ _
  have hK0 : 0 < K := hCS.trans_le hK1
  have hs₀ : 0 < r / 8 := by positivity
  have hc3 : 0 < 3 + 2 / (r / 8) ^ (β : ℝ) := by positivity
  refine ⟨(3 + 2 / (r / 8) ^ (β : ℝ)) * K, mul_pos hc3 hK0, ?_⟩
  intro Q h c₁ c₂ hc₁ hc₂ hgraphs hcontact hfaces ε hε a D hpl Ω hΩb hΩL hDL hDin hclear hΩc
    hDc hgapv hΩβ hclu γ hγ hγ₀γ k hk φ f hf hfβ u hsol U Nδ S
  have hUo : IsOpen ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :=
    Ω.isOpen.sdiff isClosed_closure
  obtain ⟨w, hwC, hwae⟩ := section2_sep_holder_c1_rep hGT β hβ0 hβ1 hsol
  have hw : ∀ x ∈ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
      DifferentiableAt ℝ w x :=
    fun x hx => (hwC.differentiableOn one_ne_zero x hx).differentiableAt (hUo.mem_nhds hx)
  refine ⟨w, hw, hwC, hwae, ?_⟩
  have hk0 := hk 0
  have hk1 := hk 1
  have hCk : 0 < (3 + 2 / (r / 8) ^ (β : ℝ)) * K * (1 + 1 / k 0 + 1 / k 1) := by positivity
  by_cases hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))) = ⊤
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCk).ne']
    exact le_top
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ, (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n))))).toReal = Φ := ⟨_, rfl⟩
  have hΦ0 : 0 ≤ Φ := hΦdef ▸ ENNReal.toReal_nonneg
  have hΦ : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ := by
    rw [← hΦdef, ENNReal.ofReal_toReal hfin]
  obtain ⟨c, hc⟩ : ∃ (c : Fin 2 → EuclideanSpace ℝ (Fin n)), c = fun j => a + (if j = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := ⟨_, rfl⟩
  have hpl' : ∀ j, (D j : Set (𝔼 n)) = (fun x => x + c j) '' (B j : Set (𝔼 n)) := by
    intro j
    rw [hpl j, hc]
    congr 1
    funext x
    dsimp only
    abel
  have hSG : ∀ x ∈ S, r₁ ≤ Metric.infDist x (D 0 : Set (𝔼 n)) ∨
      r₁ ≤ Metric.infDist x (D 1 : Set (𝔼 n)) := fun x hx =>
    hG Q h c₁ c₂ hc₁ hc₂ hgraphs hcontact hfaces ε hε a D hpl hgapv x
      ⟨hx.1.1.2, fun hg => hx.2 ⟨hx.1.1, hg.2⟩⟩
  have hglue := section2_tl_glue β hβ0 ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) S
    hUo (fun x hx => hx.1.1) (u.val.fst.fst : 𝔼 n → ℝ) w hwC hwae (r / 8) hs₀
    (K * (1 + 1 / k 0 + 1 / k 1) * Φ) (by positivity)
    (section2_tl_patch hsol hΩc hDc β ρ₀ δ r r₁ hρ₀ hδ hδρ hr hr1 hr2 hclu CS C₂ K hCS.le hC₂.le
      hK1 hK2 (fun i z hz hb hd => hS c D hpl' Ω hΩb hΩL hDL hDin hclear hΩc hDc ⟨ε, hε, hgapv⟩
        hΩβ γ hγ hγ₀γ k hk φ f hf hfβ u hsol i z hz hb hd)
      hI Φ hΦ0 hΦ S (fun x hx => hx.1.1) (fun x hx => hx.1.2) hSG)
    (fun x hx => hw x hx.1.1)
  refine hglue.trans (le_of_eq ?_)
  rw [hΦ, ← ENNReal.ofReal_mul hCk.le]
  congr 1
  ring

end PaperFormalization.Internal

end
