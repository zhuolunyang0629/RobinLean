module

public import PaperFormalization.Frozen.Section2BoundaryC1BetaNorm
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Internal.Section2InclusionBlueprintDefs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PaperFormalization.Internal.DongLiAdaptation
import PaperFormalization.Internal.LipschitzBoundaryMeasure
import PaperFormalization.Internal.Section2NormExtension
import PaperFormalization.Internal.Section2RegSupNorms

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Section2
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => section2_a32_space n
local notation "𝒪" n:arg => section2_a32_opens n

theorem section2_unrealizable_shapes : ∀ (n : ℕ) (B : Fin 2 → 𝒪 n),
  (¬ ∀ i, Bornology.IsBounded (B i : Set (𝔼 n)) ∧ IsConnected (B i : Set (𝔼 n))) →
  ∀ (R : Fin 2 → 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : Fin 2 → 𝔼 n) (D : Fin 2 → 𝒪 n) (Ω : 𝒪 n),
  (∀ i, (D i : Set (𝔼 n)) = (fun x => R i x + a i) '' (B i : Set (𝔼 n))) →
  Bornology.IsBounded (Ω : Set (𝔼 n)) →
  (∀ i, (D i : Set (𝔼 n)) ⊆ Ω) →
  (∀ i, IsConnected (D i : Set (𝔼 n))) → False := by
  intro n B hbad R a D Ω hshape hΩ hsub hconn
  exact hbad (dongli_realized_shapes n B D Ω R a hΩ hconn hsub hshape)

theorem section2_boundary_data_finite : ∀
    (n : ℕ), 2 ≤ n →
    ∀ (β : ℝ≥0) (Ω : 𝒪 n), PaperFormalization.Geometry.has_lipschitz_boundary Ω →
    ∀ (φ : Lp ℝ 2 (section2_a32_surface Ω)) (f : 𝔼 n → ℝ),
    f =ᵐ[section2_a32_surface Ω] (φ : 𝔼 n → ℝ) →
    PaperFormalization.Section2.section2BoundaryC1BetaNorm β
      (frontier (Ω : Set (𝔼 n))) f < ⊤ →
    eLpNorm φ ∞ (section2_a32_surface Ω) < ⊤ := by
  intro n hn β Ω hΩ φ f hEq hfinite
  have hExt := section2_extension_continuity_sup n β
    (frontier (Ω : Set (𝔼 n))) f hfinite
  have hsup := section2_boundary_sup_esssup n hn Ω hΩ f φ hExt.1 hEq
  calc
    eLpNorm φ ∞ (section2_a32_surface Ω) =
        Section3.section3SupNorm (frontier (Ω : Set (𝔼 n))) f := hsup.symm
    _ ≤ PaperFormalization.Section2.section2BoundaryC1BetaNorm β
        (frontier (Ω : Set (𝔼 n))) f := hExt.2
    _ < ⊤ := hfinite

theorem section2_flux_memLp_top : ∀
    (n : ℕ) (W : 𝒪 n) (q : 𝔼 n → ℝ) (F : ℝ≥0∞) (b : ℝ),
    MemLp q 2 (section2_a32_surface W) → F < ⊤ →
    eLpNorm q ∞ (section2_a32_surface W) ≤ ENNReal.ofReal b * F →
    MemLp q ∞ (section2_a32_surface W) := by
  intro n W q F b hq hF hbound
  have hfinite : ENNReal.ofReal b * F < ⊤ := by
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF
  have hqtop : eLpNorm q ∞ (section2_a32_surface W) < ⊤ := hbound.trans_lt hfinite
  exact hqtop

end PaperFormalization.Internal

end
