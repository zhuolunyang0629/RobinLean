module

public import PaperFormalization.Internal.Section8StatementsSep
public import PaperFormalization.Internal.Section8StatementsTinV
public import PaperFormalization.Internal.Section8StatementsGlobal
public import PaperFormalization.Internal.Section8SepVFinite
import PaperFormalization.Internal.Section8SepVAux
import PaperFormalization.Internal.Section2SepRegularityProps
import PaperFormalization.Internal.Section2SepRegularityAux
import PaperFormalization.Internal.Section2SepHolderPoint
import PaperFormalization.Internal.GT836LocalConormal
import PaperFormalization.Internal.Section5UHLocalTrace
import PaperFormalization.Internal.Section2FixedShapeCharacter
import PaperFormalization.Internal.Section2InclusionNeumannTranslate
import PaperFormalization.Internal.Section5UHStatementsT1A5
import PaperFormalization.Internal.Section2FixedShapeStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Separated estimate, variable `γ`: `section8_separated_local_regularity_of_nodes`

The variable-`γ` copy of `section2_separated_local_regularity` (`Section2SepRegularity{Core,CoreK,CoreK2}`), built from the
separated Hölder estimate at `r/2` (`C₀`), the variable inclusion Hölder estimate (`C_T`), the `L∞` bound, the local conormal
estimate at the chart radius `rc` and bound `M` (`C_V`), the interior estimate at `ρ/8` (`C₂`), and gluing of local
representatives (with the homogeneous smooth representative). Here
`h = max Λ 0 · γ₀⁻² (2 rc)^{1-β}` (product rule for `γ⁻¹` on a patch) and
`C = (3 + 2/(ρ/8)^β) max(C_V (1 + γ₀⁻¹(2C₀ + 1 + C_T) + h (C₀ + 1)), C₂)`, chosen before the placement, the domain,
`γ` and the solution. The local conormal estimate, the local trace identification and the translation invariance of the frozen
character are proved theorems (as in `Section2SepRegularity`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open PaperFormalization.Internal.A52

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Variable separated local `C¹,β` regularity of the plus phase near one inclusion, from the separated Hölder estimate,
the variable inclusion Hölder estimate and the `L∞` bound. -/
theorem section8_separated_local_regularity_of_nodes :
    s8_separated_local_holder_statement → s8_inclusion_holder_c1beta_statement → s8_linf_statement →
    s8_separated_local_regularity_statement := by
  intro hS0 hTin hLINF hGT hE1 hE2 n hn β hβ0 hβ1 γ₀ Λ hγ₀ B hBb hBc hBβ r hr
  have hch := fun i => section2_fixed_shape_character n β (B i) (hBb i) (hBβ i)
  choose rB MB hchB using hch
  have hrc : 0 < min (min (rB 0) (rB 1)) (r / 4) :=
    lt_min (lt_min (hchB 0).1 (hchB 1).1) (by linarith)
  have hM : 0 < max (MB 0) (MB 1) := lt_max_of_lt_left (hchB 0).2.1
  have hrB : ∀ j : Fin 2, min (rB 0) (rB 1) ≤ rB j :=
    Fin.forall_fin_two.2 ⟨min_le_left _ _, min_le_right _ _⟩
  have hMB : ∀ j : Fin 2, MB j ≤ max (MB 0) (MB 1) :=
    Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩
  have hchar : ∀ j, section2_c1beta_boundary_character β (min (min (rB 0) (rB 1)) (r / 4))
      (max (MB 0) (MB 1)) (B j) := fun j =>
    section2_sep_reg_character_mono (hchB j) hrc ((min_le_left _ _).trans (hrB j)) (hMB j)
  obtain ⟨rc, hrcdef⟩ : ∃ rc : ℝ, rc = min (min (rB 0) (rB 1)) (r / 4) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max (MB 0) (MB 1) := ⟨_, rfl⟩
  rw [← hrcdef] at hrc hchar
  rw [← hMdef] at hM hchar
  have hrcr : rc ≤ r / 4 := hrcdef ▸ min_le_right _ _
  obtain ⟨C₀, hC₀, hS0'⟩ := hS0 hGT hE1 hE2 n hn β hβ0 hβ1 γ₀ Λ hγ₀ B hBb hBc hBβ (r / 2)
    (by linarith)
  obtain ⟨CT, hCT, hTin'⟩ := hTin hE1 hE2 n hn β hβ0 hβ1 γ₀ Λ hγ₀ B hBβ
  obtain ⟨CV, hCV, hV⟩ := section2_sep_reg_v10 gt836_local_conormal hGT n hn β hβ0 hβ1 rc M hrc hM
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = rc / (8 * (M + 1)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρrc : ρ ≤ rc := by rw [hρdef]; exact div_le_self hrc.le (by linarith)
  have hρr : ρ ≤ r / 4 := hρrc.trans hrcr
  obtain ⟨C₂, hC₂, hI⟩ := section2_sep_holder_v12 hGT n hn β hβ0 hβ1 (ρ / 8) (by linarith)
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = max Λ 0 * γ₀⁻¹ ^ 2 * (2 * rc) ^ (1 - (β : ℝ)) := ⟨_, rfl⟩
  have hh : max Λ 0 * γ₀⁻¹ ^ 2 * (2 * rc) ^ (1 - (β : ℝ)) ≤ h := hhdef ▸ le_rfl
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ,
      K = max (CV * (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT) + h * (C₀ + 1))) C₂ := ⟨_, rfl⟩
  have hK1 : CV * (1 + γ₀⁻¹ * (2 * C₀ + 1 + CT) + h * (C₀ + 1)) ≤ K := hKdef ▸ le_max_left _ _
  have hK2 : C₂ ≤ K := hKdef ▸ le_max_right _ _
  have hK0 : 0 < K := hC₂.trans_le hK2
  have hc3 : 0 < 3 + 2 / (ρ / 8) ^ (β : ℝ) := by positivity
  refine ⟨(3 + 2 / (ρ / 8) ^ (β : ℝ)) * K, mul_pos hc3 hK0, ?_⟩
  intro c D hpl Ω hΩb hΩL hDL hDin hclear hΩc hDc hgap hΩβ γ hγ hγbd hγlip k hk φ f hf hfβ u hsol
    U i x₀ hx₀ hball hdisj
  have hchD : section2_c1beta_boundary_character β rc M (D i) :=
    section2_inclusion_neumann_character_translate β rc M (hpl i) (hchar i)
  exact section8_sepv_core_sol hGT hsol hΩc hDc section5_local_trace_continuous hLINF β hβ0 hβ1 γ₀ Λ
    hγ₀ (fun j x hx => (hγbd j x hx).1) hγlip r rc M ρ hr hrc hrcr hρ hρdef hρr C₀ CT CV C₂ K
    hC₀.le hCT.le hCV.le hC₂.le h hh hK1 hK2 hK0 hV hI i x₀ hball hdisj hchD
    (hS0' c D hpl Ω hΩb hΩL hDL hDin hclear hΩc hDc hgap γ hγ hγbd hγlip k hk φ u hsol i)
    (hTin' (fun _ => LinearIsometryEquiv.refl ℝ (𝔼 n)) c D
      (fun j => section8_sepv_placement_refl (hpl j)) Ω hΩb hΩL hDL hDin hclear hΩc hDc hgap hΩβ
      γ hγ hγbd hγlip k hk φ f hf hfβ u hsol)

end PaperFormalization.Internal

end
