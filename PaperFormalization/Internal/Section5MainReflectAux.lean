module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Theorems 1.1 / 1.5: reflection and connectedness lemmas

The clearance hypothesis keeps the closed inclusion set inside `Ω`; a preconnected set inside the union of two
disjoint closed sets that meets the second lies in it; the tangential reflection `refl` of the `(a, Q)` frame
fixes the normal line through `a` and is an involution. -/

set_option autoImplicit false

public section

open scoped Topology

namespace PaperFormalization.Internal

/-- Clearance keeps the closure of the inclusion set inside the open set `Ω`. -/
theorem section5_reflect_closure_subset {n : ℕ} {V Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hV : V ⊆ Ω)
    (hcl : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ V, ∀ y ∈ frontier Ω, ρ ≤ dist x y) :
    closure V ⊆ Ω := by
  obtain ⟨ρ, hρ, hρV⟩ := hcl
  intro x hx
  by_contra hxΩ
  have hxfr : x ∈ frontier Ω := by
    rw [frontier, hΩ.interior_eq]
    exact ⟨closure_mono hV hx, hxΩ⟩
  obtain ⟨y, hyV, hyx⟩ := Metric.mem_closure_iff.1 hx ρ hρ
  have h1 := hρV y hyV x hxfr
  rw [dist_comm] at hyx
  linarith

/-- A preconnected set inside the union of two disjoint closed sets, meeting the second, lies in it. -/
theorem section5_reflect_preconnected_subset {X : Type*} [TopologicalSpace X] {S K C : Set X}
    (hS : IsPreconnected S) (hK : IsClosed K) (hC : IsClosed C) (hKC : Disjoint K C)
    (hsub : S ⊆ K ∪ C) (hmeet : (S ∩ C).Nonempty) : S ⊆ C := by
  have hempty : S ∩ (K ∩ C) = ∅ := by rw [hKC.inter_eq, Set.inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS K C hK hC hsub hempty with h | h
  · obtain ⟨p, hpS, hpC⟩ := hmeet
    exact absurd hpC (Set.disjoint_left.1 hKC (h hpS))
  · exact h

/-- The reflection fixes points on the normal line through `a`. -/
theorem section5_reflect_fix {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (j : Fin (n - 1)) (c : ℝ) :
    let y := a + (0 : EuclideanSpace ℝ (Fin n)) + c • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))
    a + Q.symm (WithLp.toLp 2
      ((Q (y - a)).fst - (2 * (Q (y - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (y - a)).snd)) = y := by
  intro y
  have hy : y - a = c • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := by
    simp only [y, add_zero, add_sub_cancel_left]
  have hQ : Q (y - a) = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), c) := by
    rw [hy, map_smul, LinearIsometryEquiv.apply_symm_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero,
      smul_eq_mul, mul_one]
  rw [hQ]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.zero_apply, mul_zero, zero_smul, sub_zero]
  have : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), c) =
      c • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)) := by
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  rw [this, map_smul]
  simp only [y, add_zero]

/-- The reflection is an involution. -/
theorem section5_reflect_invol {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (j : Fin (n - 1)) (x : EuclideanSpace ℝ (Fin n)) :
    let r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
      a + Q.symm (WithLp.toLp 2
        ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
          (Q (x - a)).snd))
    r (r x) = x := by
  intro r
  have hE : ∀ y : EuclideanSpace ℝ (Fin (n - 1)),
      (y - (2 * y j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) -
        (2 * (y - (2 * y j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) j) •
          (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))) = y := by
    intro y; ext k; by_cases hk : k = j <;> simp [hk] <;> ring
  simp only [r, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, hE]
  have h2 : WithLp.toLp 2 ((Q (x - a)).fst, (Q (x - a)).snd) = Q (x - a) := by
    rw [← WithLp.ofLp_fst, ← WithLp.ofLp_snd, Prod.mk.eta, WithLp.toLp_ofLp]
  rw [h2, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]

end PaperFormalization.Internal

end
