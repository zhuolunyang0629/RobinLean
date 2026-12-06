module

public import PaperFormalization.Frozen.Section2C1BetaBoundary
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Frozen.LipschitzBoundary
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Euclidean.Volume.Measure

set_option autoImplicit false

public section

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Geometry
open scoped NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

theorem section2_collar_clearance : ∀
    (n : ℕ) (Ω : 𝒪 n) (D : Fin 2 → 𝒪 n) (ρ₀ δ : ℝ),
  0 < δ → δ < ρ₀ →
  (∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
    ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ₀ ≤ dist x y) →
  ((D 0 : Set (𝔼 n)) ∪ D 1).Nonempty →
  ∀ x : 𝔼 n, Metric.infDist x ((D 0 : Set (𝔼 n)) ∪ D 1) < δ →
    ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ₀ - δ < dist x y := by
  intro n Ω D ρ₀ δ hδ hδρ hsep hne x hx y hy
  obtain ⟨z, hz, hxz⟩ := (Metric.infDist_lt_iff hne).mp hx
  have hzy : ρ₀ ≤ dist z y := hsep z hz y hy
  have hxz' : dist z x < δ := by simpa [dist_comm] using hxz
  have htri : dist z y ≤ dist z x + dist x y := dist_triangle z x y
  linarith [htri, hzy, hxz']



end PaperFormalization.Internal

end
