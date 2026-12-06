module

public import PaperFormalization.Internal.Section5SphereMass
public import PaperFormalization.Internal.Section5SphereIsometry
public import PaperFormalization.Internal.Section5SphereVariance

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped NNReal ENNReal Pointwise

namespace PaperFormalization.Internal

/-- S06: an integrable function odd under a sphere isometry has zero mean. -/
theorem section5_sphere_odd_mean (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    let ν := PaperFormalization.Section5.section5SphereProbability d hd R hR
    Integrable v ν → (∀ᵐ t ∂ν, v (Q t) = -v t) → average ν v = 0 := by
  dsimp only
  intro hv hodd
  let ν := PaperFormalization.Section5.section5SphereProbability d hd R hR
  let : IsProbabilityMeasure ν := ⟨(section5_sphere_mass d hd R hR).2.2⟩
  exact section5_odd_mean_of_map_eq ν Q Q.continuous.measurable v hv
    (section5_sphere_isometry d hd R hR Q) hodd


end PaperFormalization.Internal

end
