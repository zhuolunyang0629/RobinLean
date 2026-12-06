module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section5AffineBridgeRobinBase
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Section 8: the local variable-Robin relation after subtracting an affine function

Variable-bonding analogue of `section5AffineBridge_robin`: the Robin shift on face `i` is
`Γᵢ(t) ∂_νℓ` (the constant formula with `γ ↦ Γᵢ(t)`).
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval
open PaperFormalization
open PaperFormalization.Section3 PaperFormalization.Section4
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

section AffRobin

/-- The variable local Robin predicate, unfolded, for an abstract name `T` of the chosen trace. -/
theorem section8AffRobin_unfold {n : ℕ} (hn : 2 ≤ n) {ε R : ℝ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (T : ↥(Sobolev.h1_subspace W) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))))
    (hT : T = Section2.boundary_trace n hn W hb hl)
    (Γ h g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W)) :
    s8LocalSol n hn W hb hl a Q ε R Γ h g u ↔
      ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ →
        (∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0) →
        Integrable (fun x => (fderiv ℝ ψ x) (u.val.snd x))
          (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) ∧
        (∀ i : Fin 2, Integrable
          (fun x => (Γ i (Q (x - a)).fst)⁻¹ * ((T u x - g i (Q (x - a)).fst) * ψ x))
          ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))))) ∧
        (∫ x, (fderiv ℝ ψ x) (u.val.snd x)
          ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
        ∑ i : Fin 2, ∫ x, (Γ i (Q (x - a)).fst)⁻¹ * ((T u x - g i (Q (x - a)).fst) *
          ψ x) ∂((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) = 0 := by
  subst hT
  exact Iff.rfl

theorem section8AffRobin_combine {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (F Y Fw : α → ℝ) (hF : Integrable F μ) (hY : Integrable Y μ)
    (hae : ∀ᵐ x ∂μ, Fw x = F x + Y x) :
    Integrable Fw μ ∧ ∫ x, Fw x ∂μ = (∫ x, F x ∂μ) + ∫ x, Y x ∂μ := by
  have hae' : Fw =ᵐ[μ] fun x => F x + Y x := hae
  exact ⟨(hF.add hY).congr hae'.symm, by rw [integral_congr_ae hae', integral_add hF hY]⟩

theorem section8AffRobin_final (Iw Fw0 Fw1 Iu c Fu0 Fu1 Y0 Y1 : ℝ)
    (h1 : Iw = Iu - c) (h2 : Fw0 = Fu0 + Y0) (h3 : Fw1 = Fu1 + Y1)
    (hE : Iu + (Fu0 + Fu1) = 0) (hc : c = Y0 + Y1) :
    Iw + (Fw0 + Fw1) = 0 := by
  rw [h1, h2, h3, hc]; linarith

/-- Pointwise face identity with the variable coefficient. -/
theorem section8AffRobin_face_ae {n : ℕ} {ε γ₀ Λ R c₁ c₂ : ℝ}
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (g Γ gN : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (A bn : ℝ)
    (b : EuclideanSpace ℝ (Fin (n - 1))) (i : Fin 2) (ψ tw tu : EuclideanSpace ℝ (Fin n) → ℝ)
    (hγ₀ : 0 < γ₀) (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (hgN : ∀ i : Fin 2, ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      gN i t = g i t - A - inner ℝ b t -
        bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
        Γ i t * section5AffineBridgeNormal b bn (fun i => (h i).val) i t)
    (htr : tw =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier W)] fun x => tu x - (A + inner ℝ (Q.symm (WithLp.toLp 2 (b, bn))) (x - a))) :
    ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R (fun i => (h i).val) i ∩ frontier W),
      (Γ i (Q (x - a)).fst)⁻¹ * ((tw x - gN i (Q (x - a)).fst) * ψ x) =
      (Γ i (Q (x - a)).fst)⁻¹ * ((tu x - g i (Q (x - a)).fst) * ψ x) +
        section5AffineBridgeNormal b bn (fun i => (h i).val) i (Q (x - a)).fst * ψ x := by
  have h1 := ae_restrict_of_ae_restrict_of_subset
    (Set.inter_subset_right : section3Graph a Q ε R (fun i => (h i).val) i ∩ frontier W ⊆
      frontier W) htr
  have h2 := ae_restrict_mem
    (μ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))))
    ((section5AffineBridge_graph_measurable (ε := ε) h hgeom a Q i).inter
      (isClosed_frontier (s := W)).measurableSet)
  filter_upwards [h1, h2] with x hx1 hx2
  have hsnd : (Q (x - a)).snd =
      (if i = 0 then ε / 2 else -ε / 2) + (h i).val (Q (x - a)).fst := hx2.1.2
  have hball : (Q (x - a)).fst ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
    simpa using hx2.1.1
  have hpos : 0 < Γ i (Q (x - a)).fst := lt_of_lt_of_le hγ₀ ((hΓ i).1 _ hball).1
  rw [hgN i _ hball, hx1, section5AffineBridge_inner_chart Q b bn (x - a), hsnd]
  field_simp
  ring

/-- The variable local Robin relation for `w = u - ℓ` with the corrected face data. -/
theorem section8AffRobin_main {n : ℕ} (hn : 2 ≤ n) {ε γ₀ Λ R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hγ₀ : 0 < γ₀) (hR : 0 < R) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (Γ g gN : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (hΓ : s8FaceBonding R γ₀ Λ Γ) (A bn : ℝ) (b : EuclideanSpace ℝ (Fin (n - 1)))
    (hu : s8LocalSol n hn W hb hl a Q ε R Γ (fun i => (h i).val) g u)
    (T : ↥(Sobolev.h1_subspace W) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))))
    (hT : T = Section2.boundary_trace n hn W hb hl)
    (hgN : ∀ i : Fin 2, ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      gN i t = g i t - A - inner ℝ b t -
        bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
        Γ i t * section5AffineBridgeNormal b bn (fun i => (h i).val) i t)
    (w : ↥(Sobolev.h1_subspace W))
    (hw_snd : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
        fun x => u.val.snd x - Q.symm (WithLp.toLp 2 (b, bn)))
    (hw_trace : (T w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))]
        fun x => T u x - (A + inner ℝ (Q.symm (WithLp.toLp 2 (b, bn))) (x - a))) :
    s8LocalSol n hn W hb hl a Q ε R Γ (fun i => (h i).val) gN w := by
  refine (section8AffRobin_unfold hn a Q W hb hl T hT _ _ _ w).mpr fun ψ hψ hψw => ?_
  obtain ⟨hI, hF, hE⟩ := (section8AffRobin_unfold hn a Q W hb hl T hT _ _ g u).mp hu ψ hψ hψw
  have hcint := section5AffineBridge_dpsi_integrable W hb hψ (Q.symm (WithLp.toLp 2 (b, bn)))
  have hY := fun i => section5AffineBridge_normal_integrable (ε := ε) h hgeom a Q W hb hl
    hψ.continuous b bn i
  have hae := fun i => section8AffRobin_face_ae (ε := ε) (γ₀ := γ₀) (Λ := Λ) h hgeom a Q
    (W : Set (EuclideanSpace ℝ (Fin n))) g Γ gN A bn b i ψ _ _ hγ₀ hΓ hgN hw_trace
  have hsnd := section5AffineBridge_snd_integrable (W : Set (EuclideanSpace ℝ (Fin n))) ψ _ _ _
    hI hcint hw_snd
  have hgf := section5AffineBridge_green_faces hε hR hc₁ h hgeom a Q (W : Set (EuclideanSpace ℝ (Fin n)))
    hW (hψ.of_le (by simp)) hψw b bn
  have hfc := fun i : Fin 2 => section8AffRobin_combine _ _ _ (hF i) (hY i) (hae i)
  refine ⟨hsnd.1, fun i => (hfc i).1, ?_⟩
  rw [Fin.sum_univ_two] at hE ⊢
  exact section8AffRobin_final _ _ _ _ _ _ _ _ _ hsnd.2 (hfc 0).2 (hfc 1).2 hE hgf

end AffRobin

end PaperFormalization.Internal

end
