module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth cutoffs near a compact set -/

set_option autoImplicit false

open scoped ContDiff Topology
open Metric Filter

public section

namespace PaperFormalization.Internal

theorem section5UH_exists_cutoff_near_compact {n : ℕ} {Γ O : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsCompact Γ) (hO : IsOpen O) (hΓO : Γ ⊆ O) :
    ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ O ∧ ∀ x ∈ Γ, χ x = 1 := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := hΓ.exists_cthickening_subset_open hO hΓO
  have hδ : 0 < δ₀ / 2 := by positivity
  obtain ⟨χ, hχ, -, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_thickening (δ := δ₀ / 2) (E := Γ)) hΓ.isClosed (self_subset_thickening hδ Γ)
  have hts : tsupport χ ⊆ cthickening (δ₀ / 2) Γ := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening _ _
  have hCδ : cthickening (δ₀ / 2) Γ ⊆ cthickening δ₀ Γ := cthickening_mono (by linarith) Γ
  exact ⟨χ, hχ, hΓ.cthickening.of_isClosed_subset (isClosed_tsupport χ) (hts.trans hCδ),
    hts.trans (hCδ.trans hsub), fun x hx => (h1 x).1 hx⟩

theorem section5UH_continuousOn_cutoff_mul {n : ℕ} {S O : Set (EuclideanSpace ℝ (Fin n))}
    {χ v : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : Continuous χ) (hO : IsOpen O)
    (hts : tsupport χ ⊆ O) (hv : ContinuousOn v (S ∩ O)) :
    ContinuousOn (fun x => χ x * v x) S := by
  intro x hx
  by_cases hxO : x ∈ O
  · have h1 : ContinuousWithinAt v S x :=
      (hv x ⟨hx, hxO⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)))
    exact hχ.continuousAt.continuousWithinAt.mul h1
  · have h0 : χ =ᶠ[nhds x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hxO (hts h))
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · exact (h0.filter_mono nhdsWithin_le_nhds).mono fun y hy => by simp [hy]
    · simp [h0.self_of_nhds]

end PaperFormalization.Internal
