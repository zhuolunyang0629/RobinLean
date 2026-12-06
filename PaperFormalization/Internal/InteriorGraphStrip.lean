module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Order.Compact

/-!
# Interior graph strips in orthonormal coordinates

A continuous graph over a compact parameter set has a uniform positive margin
below the top of a local chart. The local strict epigraph characterization
then places a positive vertical strip inside the domain.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- A compact graph patch strictly inside the chart cylinder admits a uniformly
positive vertical strip contained in the local strict epigraph. -/
theorem exists_pos_orthonormal_graph_strip_subset
    {d n : ℕ}
    (x : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {r : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsCompact s) (hφ : ContinuousOn φ s)
    (hy : ∀ y ∈ s, ‖y‖ < r) (hh : ∀ y ∈ s, |φ y| < r)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hchart : ∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      ‖y‖ < r → |t| < r →
        (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ Ω ↔ φ y < t)) :
    ∃ a : ℝ, 0 < a ∧
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))) ''
          (s ×ˢ Set.Ioc (0 : ℝ) a) ⊆ Ω := by
  rcases s.eq_empty_or_nonempty with (rfl | hsne)
  · refine ⟨1, zero_lt_one, ?_⟩
    rintro z ⟨p, hp, rfl⟩
    exact False.elim hp.1
  · obtain ⟨y₀, hy₀, hmax⟩ := hs.exists_isMaxOn hsne hφ.abs
    obtain ⟨a, ha, hmargin⟩ := exists_between (sub_pos.mpr (hh y₀ hy₀))
    refine ⟨a, ha, ?_⟩
    rintro z ⟨⟨y, t⟩, ⟨hys, ht⟩, rfl⟩
    have hheight : |φ y + t| < r := by
      calc
        |φ y + t| ≤ |φ y| + |t| := abs_add_le _ _
        _ = |φ y| + t := by rw [abs_of_pos ht.1]
        _ ≤ |φ y₀| + a := add_le_add (hmax hys) ht.2
        _ < r := lt_sub_iff_add_lt'.mp hmargin
    exact (hchart y (φ y + t) (hy y hys) hheight).mpr
      (lt_add_of_pos_right _ ht.1)

end PaperFormalization.Internal

end
