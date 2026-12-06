module

public import PaperFormalization.Internal.Section2InclusionBlueprintDefs
public import PaperFormalization.Internal.Section2InclusionSolE1
public import PaperFormalization.Internal.Section2RegMorrey

import PaperFormalization.Internal.Section2InclusionNodesMeanRestoration
import Mathlib.Tactic.Positivity

/-! Fixed-shape Neumann Hölder regularity, conditional on the exact Dong–Li Theorem 2.6 and Evans inputs. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => section2_a32_space n
local notation "𝒪" n:arg => section2_a32_opens n

/-- The centered Dong–Li estimate, Evans Morrey estimate, and mean restoration give the
fixed-shape Neumann Hölder estimate. -/
theorem section2_fixed_shape_neumann_holder :
  ∀ (_hE1 : dongli_thm26_identity_statement)
    (_hE2 : section2_evans_morrey_statement)
    (n : ℕ), 2 ≤ n → ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (B : 𝒪 n),
    Bornology.IsBounded (B : Set (𝔼 n)) → IsConnected (B : Set (𝔼 n)) →
    Section2.section2_has_c1beta_boundary β B →
    ∃ A : ℝ, 0 < A ∧ ∀ (u : ↥(Sobolev.h1_subspace B)) (q : 𝔼 n → ℝ),
      MemLp q ∞ (section2_a32_surface B) →
      (∫ x, q x ∂section2_a32_surface B) = 0 →
      (∀ ψ : dongli_smooth_tests n,
        (∫ x in (B : Set (𝔼 n)),
          fderiv ℝ (ψ : 𝔼 n → ℝ) x (u.val.snd x)) =
          ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂section2_a32_surface B) →
      ∃ v : 𝔼 n → ℝ,
        ContinuousOn v (closure (B : Set (𝔼 n))) ∧
        v =ᵐ[volume.restrict (B : Set (𝔼 n))] (u.val.fst : 𝔼 n → ℝ) ∧
        Section3.section3HolderSeminorm β (closure (B : Set (𝔼 n))) v ≤
          ENNReal.ofReal A * eLpNorm q ∞ (section2_a32_surface B) := by
  intro hE1 hE2 n hn β hβ hβ1 B hBbounded hBconnected hBregular
  obtain ⟨L, hL, hLbound⟩ :=
    section2_morrey_from_evans hE2 n hn β hβ hβ1 B hBbounded hBregular
  -- The fixed-shape Dong–Li constant already absorbs its flux and surface factors.
  obtain ⟨N, hN, hNbound⟩ :=
    section2_fixed_shape_e1_estimate hE1 n hn β hβ hβ1 B
      hBbounded hBconnected hBregular
  refine ⟨L * N, mul_pos hL hN, ?_⟩
  intro u q hq hqmean hweak
  let c : ℝ := (volume (B : Set (𝔼 n))).toReal⁻¹ *
    (∫ x in (B : Set (𝔼 n)), u.val.fst x)
  let centered : 𝔼 n → ℝ := fun x => u.val.fst x - c
  have hCenteredE1 := hNbound u q hq hqmean hweak
  rcases hCenteredE1 with ⟨hW1p, hW1pNorm⟩
  rcases hW1p with ⟨hCenteredMem, hGradientMem, hCenteredWeak⟩
  have hNormBound :
      eLpNorm centered (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ))))
          (volume.restrict (B : Set (𝔼 n))) +
        eLpNorm u.val.snd (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ))))
          (volume.restrict (B : Set (𝔼 n))) ≤
        ENNReal.ofReal N * eLpNorm q ∞ (section2_a32_surface B) := by
    simpa only [dongli_w1p_norm, centered, c, dongli_surface,
      section2_a32_surface] using hW1pNorm
  have hMorrey := hLbound centered u.val.snd hCenteredWeak hCenteredMem hGradientMem
  obtain ⟨v, hvContinuous, hvCentered, hvMorreyBound⟩ := hMorrey
  have hvSeminormBound :
      Section3.section3HolderSeminorm β (closure (B : Set (𝔼 n))) v ≤
        ENNReal.ofReal L *
          (eLpNorm centered (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ))))
              (volume.restrict (B : Set (𝔼 n))) +
            eLpNorm u.val.snd (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ))))
              (volume.restrict (B : Set (𝔼 n)))) := by
    calc
      _ ≤ Section3.section3SupNorm (closure (B : Set (𝔼 n))) v +
          Section3.section3HolderSeminorm β (closure (B : Set (𝔼 n))) v :=
        le_add_of_nonneg_left (by positivity)
      _ ≤ _ := hvMorreyBound
  have hvBound :
      Section3.section3HolderSeminorm β (closure (B : Set (𝔼 n))) v ≤
        ENNReal.ofReal (L * N) * eLpNorm q ∞ (section2_a32_surface B) := by
    calc
      _ ≤ ENNReal.ofReal L *
          (eLpNorm centered (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ))))
              (volume.restrict (B : Set (𝔼 n))) +
            eLpNorm u.val.snd (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ))))
              (volume.restrict (B : Set (𝔼 n)))) := hvSeminormBound
      _ ≤ ENNReal.ofReal L *
          (ENNReal.ofReal N * eLpNorm q ∞ (section2_a32_surface B)) :=
        mul_le_mul_of_nonneg_left hNormBound (by positivity)
      _ = (ENNReal.ofReal L * ENNReal.ofReal N) *
          eLpNorm q ∞ (section2_a32_surface B) := by
        rw [← mul_assoc]
      _ = ENNReal.ofReal (L * N) * eLpNorm q ∞ (section2_a32_surface B) := by
        rw [ENNReal.ofReal_mul hL.le]
  have hRestore :=
    section2_mean_restoration n β B (u.val.fst : 𝔼 n → ℝ) v c
      hvContinuous hvCentered
  refine ⟨fun x => v x + c, hRestore.1, hRestore.2.1, ?_⟩
  rw [hRestore.2.2]
  exact hvBound

end PaperFormalization.Internal

end
