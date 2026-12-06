module

public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GapSet
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Fixed-family separation helpers: contact compactness and frame-coordinate bookkeeping

Input-free helpers for `section2_fixed_family_separation` (module
`Section2FixedFamilySeparation`): two compact/closed sets meeting only at `0` are uniformly separated away
from `0`; vertical shifts in a product frame `Q`; graph points lie on the face `section3Graph`; and the core
step (a point outside `closure (D 0 ∪ D 1)` in the sidedness box lies in the gap set). -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- A compact set and a closed set meeting at most at `0`: points of the first that are `η`-close to the
second lie in `B(0, δ)`. -/
theorem section2_fixed_family_contact_near {n : ℕ} {K₀ K₁ : Set (EuclideanSpace ℝ (Fin n))}
    (h₀ : IsCompact K₀) (h₁ : IsClosed K₁) (hcap : K₀ ∩ K₁ ⊆ {0}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ K₀, ∀ q ∈ K₁, dist p q < η → ‖p‖ < δ := by
  have hc : IsCompact (K₀ ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ) :=
    h₀.inter_right Metric.isOpen_ball.isClosed_compl
  have hd : Disjoint (K₀ ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ) K₁ := by
    rw [Set.disjoint_left]
    rintro p ⟨hp0, hpb⟩ hp1
    have hp : p = 0 := hcap ⟨hp0, hp1⟩
    exact hpb (by rw [hp]; exact Metric.mem_ball_self hδ)
  obtain ⟨η, hη, hsep⟩ := Metric.exists_pos_forall_lt_edist hc h₁ hd
  refine ⟨η, by exact_mod_cast hη, ?_⟩
  intro p hp q hq hpq
  by_contra hp'
  have hpb : p ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)ᶜ := by
    simpa [Metric.mem_ball, dist_zero_right] using hp'
  have h := hsep p ⟨hp, hpb⟩ q hq
  rw [edist_nndist, ENNReal.coe_lt_coe] at h
  have h' : (η : ℝ) < dist p q := by rw [← coe_nndist]; exact_mod_cast h
  linarith

/-- Vertical shift in the frame `Q`. -/
theorem section2_fixed_family_shift {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin (n - 1))) (t c : ℝ) :
    Q.symm (WithLp.toLp 2 (y, t)) +
        c • Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) =
      Q.symm (WithLp.toLp 2 (y, t + c)) := by
  apply Q.injective
  rw [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, ← WithLp.toLp_smul, ← WithLp.toLp_add]
  simp

/-- The frame coordinates recover the point. -/
theorem section2_fixed_family_recover {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (w : EuclideanSpace ℝ (Fin n)) :
    Q.symm (WithLp.toLp 2 ((Q w).fst, (Q w).snd)) = w :=
  Q.symm_apply_apply w

/-- The vertical unit vector of the frame has norm one. -/
theorem section2_fixed_family_e_norm {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    ‖Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, WithLp.norm_toLp_snd, norm_one]

/-- Points of the graph of `h i` over `B(0, R₀)` lie on the face `section3Graph 0 Q 0 R₀ h i`. -/
theorem section2_fixed_family_graph_mem {n : ℕ} {R₀ : ℝ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (i : Fin 2)
    (y : EuclideanSpace ℝ (Fin (n - 1))) (hy : ‖y‖ < R₀) :
    Q.symm (WithLp.toLp 2 (y, h i y)) ∈ Section3.section3Graph 0 Q 0 R₀ h i := by
  have hQ : Q (Q.symm (WithLp.toLp 2 (y, h i y)) - 0) = WithLp.toLp 2 (y, h i y) := by
    rw [sub_zero, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · rw [hQ]; exact hy
  · rw [hQ]
    show h i y = (if i = 0 then (0 : ℝ) / 2 else -0 / 2) + h i y
    split_ifs <;> simp

/-- Core step: a point outside `closure (D 0 ∪ D 1)` whose frame coordinates `(y, t)` (relative to `a`)
satisfy `‖y‖ < s`, `‖y‖ < ρ` and `|t ∓ ε/2| < ρ`, with `ρ` a sidedness radius, lies in the gap set. -/
theorem section2_fixed_family_core {n : ℕ} {R₀ s ρ : ℝ} (hsR : s < R₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ h i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hside : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < ρ → |t| < ρ →
      (Q.symm (WithLp.toLp 2 (y, t)) ∈ (B 0 : Set (EuclideanSpace ℝ (Fin n))) ↔ h 0 y < t) ∧
      (Q.symm (WithLp.toLp 2 (y, t)) ∈ (B 1 : Set (EuclideanSpace ℝ (Fin n))) ↔ t < h 1 y))
    (ε : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hD : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ''
          (B i : Set (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n))
    (hxU : x ∉ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))
    (hys : ‖(Q (x - a)).fst‖ < s) (hyρ : ‖(Q (x - a)).fst‖ < ρ)
    (ht₀ : |(Q (x - a)).snd - ε / 2| < ρ) (ht₁ : |(Q (x - a)).snd + ε / 2| < ρ) :
    x ∈ Section3.section3GapSet (closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))ᶜ
      a Q ε R₀ h 0 s := by
  set y := (Q (x - a)).fst with hy
  set t := (Q (x - a)).snd with ht
  set e := Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) with he
  have hw : Q.symm (WithLp.toLp 2 (y, t)) = x - a := section2_fixed_family_recover Q (x - a)
  have hxs : ∀ c : ℝ, a + Q.symm (WithLp.toLp 2 (y, t - c)) + c • e = x := by
    intro c
    rw [he, add_assoc, section2_fixed_family_shift, sub_add_cancel, hw]
    abel
  have hyR : ‖y‖ < R₀ := hys.trans hsR
  have hcont : ∀ c : ℝ, Continuous (fun z : EuclideanSpace ℝ (Fin n) => a + z + c • e) := by
    intro c; fun_prop
  have hcl₀ : ∀ z ∈ closure (B 0 : Set (EuclideanSpace ℝ (Fin n))),
      a + z + (ε / 2) • e ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    intro z hz
    have h1 := image_closure_subset_closure_image (hcont (ε / 2)) ⟨z, hz, rfl⟩
    have h2 : (fun z : EuclideanSpace ℝ (Fin n) => a + z + (ε / 2) • e) ''
        (B 0 : Set (EuclideanSpace ℝ (Fin n))) = (D 0 : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [hD 0, ite_eq_left (rfl : (0 : Fin 2) = 0)]
    rw [h2] at h1
    exact closure_mono Set.subset_union_left h1
  have hcl₁ : ∀ z ∈ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))),
      a + z + (-ε / 2) • e ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    intro z hz
    have h1 := image_closure_subset_closure_image (hcont (-ε / 2)) ⟨z, hz, rfl⟩
    have h2 : (fun z : EuclideanSpace ℝ (Fin n) => a + z + (-ε / 2) • e) ''
        (B 1 : Set (EuclideanSpace ℝ (Fin n))) = (D 1 : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [hD 1, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    rw [h2] at h1
    exact closure_mono Set.subset_union_right h1
  have hA : t < ε / 2 + h 0 y := by
    by_contra hcon
    replace hcon := not_lt.mp hcon
    apply hxU
    rw [← hxs (ε / 2)]
    apply hcl₀
    rcases hcon.lt_or_eq with hlt | heq
    · exact subset_closure (((hside y (t - ε / 2) hyρ ht₀).1).2 (by linarith))
    · have h3 : t - ε / 2 = h 0 y := by linarith
      rw [h3]
      exact frontier_subset_closure (hfaces 0 (section2_fixed_family_graph_mem Q h 0 y hyR))
  have hB : -ε / 2 + h 1 y < t := by
    by_contra hcon
    replace hcon := not_lt.mp hcon
    apply hxU
    rw [← hxs (-ε / 2)]
    apply hcl₁
    have ht₁' : |t - -ε / 2| < ρ := by rwa [neg_div, sub_neg_eq_add]
    rcases hcon.lt_or_eq with hlt | heq
    · exact subset_closure (((hside y (t - -ε / 2) hyρ ht₁').2).2 (by linarith))
    · have h3 : t - -ε / 2 = h 1 y := by linarith
      rw [h3]
      exact frontier_subset_closure (hfaces 1 (section2_fixed_family_graph_mem Q h 1 y hyR))
  refine ⟨hxU, hyR, hB, hA, ?_⟩
  rw [sub_zero]
  exact hys

end PaperFormalization.Internal

end
