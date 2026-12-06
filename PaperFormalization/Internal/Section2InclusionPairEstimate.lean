module

public import PaperFormalization.Internal.DongLiSuppliedH1
public import PaperFormalization.Internal.Section2InclusionPullback
public import PaperFormalization.Internal.Section2InclusionNodesTransportBack
public import PaperFormalization.Internal.Section2InclusionExponent
public import PaperFormalization.Frozen.EvansC1Boundary

/-! Conditional pair estimate from the fixed-shape Neumann Hölder estimate. -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization PaperFormalization.Section2 PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)
local notation "a32Surface" => RigidSigma

theorem section2_fixed_shape_pair_estimate_of_neumann_holder :
  (∀
    (_hE1 : dongli_thm26_identity_statement)
    (_hE2 :
      let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
      let wpNorm := fun {n : ℕ} (W : TopologicalSpace.Opens (E n))
          (p : ENNReal) (u : E n → ℝ) (g : E n → E n) =>
        let μ := MeasureTheory.volume.restrict (W : Set (E n))
        if p = (⊤ : ENNReal) then MeasureTheory.eLpNorm u ⊤ μ +
          (Finset.univ.sum (fun i : Fin n => MeasureTheory.eLpNorm (fun x => g x i) ⊤ μ))
        else (MeasureTheory.eLpNorm u p μ ^ p.toReal +
          (Finset.univ.sum (fun i : Fin n => MeasureTheory.eLpNorm (fun x => g x i) p μ ^ p.toReal))) ^
            (1 / p.toReal)
      ∀ (n : ℕ), 0 < n → ∀ (p : ENNReal), (n : ENNReal) < p →
      ∀ (W : TopologicalSpace.Opens (E n)),
        Bornology.IsBounded (W : Set (E n)) → PaperFormalization.Geometry.evans_c1_boundary W →
        ∃ C : ℝ, 0 < C ∧
        ∀ (u : E n → ℝ) (g : E n → E n),
          PaperFormalization.Sobolev.has_weak_gradient_on W u g →
          MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (W : Set (E n))) →
          MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (W : Set (E n))) →
          ∃ v : E n → ℝ,
            Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict (W : Set (E n)))) v u ∧
            (⨆ x : W, ENNReal.ofReal |v x|) +
              eHolderNorm (if p = (⊤ : ENNReal) then 1 else Real.toNNReal (1 - (n : ℝ) / p.toReal))
                (fun x : W => v x) ≤ ENNReal.ofReal C * wpNorm W p u g)
    (n : ℕ), 2 ≤ n → ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (B : 𝒪 n),
    Bornology.IsBounded (B : Set (𝔼 n)) → IsConnected (B : Set (𝔼 n)) →
    section2_has_c1beta_boundary β B →
    ∃ A : ℝ, 0 < A ∧ ∀ (u : ↥(Sobolev.h1_subspace B)) (q : 𝔼 n → ℝ),
      MemLp q ∞ (a32Surface B) → (∫ x, q x ∂a32Surface B) = 0 →
      (∀ ψ : dongli_smooth_tests n,
        (∫ x in (B : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (u.val.snd x)) =
          ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂a32Surface B) →
      ∃ v : 𝔼 n → ℝ,
        ContinuousOn v (closure (B : Set (𝔼 n))) ∧
        v =ᵐ[volume.restrict (B : Set (𝔼 n))] (u.val.fst : 𝔼 n → ℝ) ∧
        Section3.section3HolderSeminorm β (closure (B : Set (𝔼 n))) v ≤
          ENNReal.ofReal A * eLpNorm q ∞ (a32Surface B)) →
  ∀
    (_hE1 : dongli_thm26_identity_statement)
    (_hE2 :
      let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
      let wpNorm := fun {n : ℕ} (W : TopologicalSpace.Opens (E n))
          (p : ENNReal) (u : E n → ℝ) (g : E n → E n) =>
        let μ := MeasureTheory.volume.restrict (W : Set (E n))
        if p = (⊤ : ENNReal) then MeasureTheory.eLpNorm u ⊤ μ +
          (Finset.univ.sum (fun i : Fin n => MeasureTheory.eLpNorm (fun x => g x i) ⊤ μ))
        else (MeasureTheory.eLpNorm u p μ ^ p.toReal +
          (Finset.univ.sum (fun i : Fin n => MeasureTheory.eLpNorm (fun x => g x i) p μ ^ p.toReal))) ^
            (1 / p.toReal)
      ∀ (n : ℕ), 0 < n → ∀ (p : ENNReal), (n : ENNReal) < p →
      ∀ (W : TopologicalSpace.Opens (E n)),
        Bornology.IsBounded (W : Set (E n)) → PaperFormalization.Geometry.evans_c1_boundary W →
        ∃ C : ℝ, 0 < C ∧
        ∀ (u : E n → ℝ) (g : E n → E n),
          PaperFormalization.Sobolev.has_weak_gradient_on W u g →
          MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (W : Set (E n))) →
          MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (W : Set (E n))) →
          ∃ v : E n → ℝ,
            Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict (W : Set (E n)))) v u ∧
            (⨆ x : W, ENNReal.ofReal |v x|) +
              eHolderNorm (if p = (⊤ : ENNReal) then 1 else Real.toNNReal (1 - (n : ℝ) / p.toReal))
                (fun x : W => v x) ≤ ENNReal.ofReal C * wpNorm W p u g)
    (n : ℕ), 2 ≤ n → ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (B : Fin 2 → 𝒪 n),
    (∀ i, Bornology.IsBounded (B i : Set (𝔼 n))) →
    (∀ i, IsConnected (B i : Set (𝔼 n))) →
    (∀ i, section2_has_c1beta_boundary β (B i)) →
    ∃ A : Fin 2 → ℝ, (∀ i, 0 < A i) ∧
    ∀ (R : Fin 2 → 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) (a : Fin 2 → 𝔼 n) (D : Fin 2 → 𝒪 n),
      (∀ i, (D i : Set (𝔼 n)) = (fun x => R i x + a i) '' (B i : Set (𝔼 n))) →
      ∀ (i : Fin 2) (u : ↥(Sobolev.h1_subspace (D i))) (q : 𝔼 n → ℝ),
        MemLp q ∞ (a32Surface (D i)) → (∫ x, q x ∂a32Surface (D i)) = 0 →
        (∀ ψ : dongli_smooth_tests n,
          (∫ x in (D i : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (u.val.snd x)) =
            ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂a32Surface (D i)) →
        ∃ v : 𝔼 n → ℝ,
          ContinuousOn v (closure (D i : Set (𝔼 n))) ∧
          v =ᵐ[volume.restrict (D i : Set (𝔼 n))] (u.val.fst : 𝔼 n → ℝ) ∧
          Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) v ≤
            ENNReal.ofReal (A i) * eLpNorm q ∞ (a32Surface (D i)) := by
  intro hH hE1 hE2 n hn β hβ hβ1 B hBbounded hBconnected hBshape
  have hfixed (i : Fin 2) :
      ∃ A : ℝ, 0 < A ∧ ∀ (u : ↥(Sobolev.h1_subspace (B i))) (q : 𝔼 n → ℝ),
        MemLp q ∞ (a32Surface (B i)) → (∫ x, q x ∂a32Surface (B i)) = 0 →
        (∀ ψ : dongli_smooth_tests n,
          (∫ x in (B i : Set (𝔼 n)), fderiv ℝ (ψ : 𝔼 n → ℝ) x (u.val.snd x)) =
            ∫ x, q x * (ψ : 𝔼 n → ℝ) x ∂a32Surface (B i)) →
        ∃ v : 𝔼 n → ℝ,
          ContinuousOn v (closure (B i : Set (𝔼 n))) ∧
          v =ᵐ[volume.restrict (B i : Set (𝔼 n))] (u.val.fst : 𝔼 n → ℝ) ∧
          Section3.section3HolderSeminorm β (closure (B i : Set (𝔼 n))) v ≤
            ENNReal.ofReal A * eLpNorm q ∞ (a32Surface (B i)) :=
    hH hE1 hE2 n hn β hβ hβ1 (B i) (hBbounded i) (hBconnected i) (hBshape i)
  choose A hApos hAwork using hfixed
  refine ⟨A, hApos, ?_⟩
  intro R a D hplacement i u q hq hqmean hweak
  let qB : 𝔼 n → ℝ := fun x => q (R i x + a i)
  have hpull := section2_fixed_shape_pullback n (R i) (a i) (B i) (D i)
    (hplacement i) u q hq hqmean hweak
  rcases hpull with ⟨uB, hf, hg, hqB, hqBnorm, hqBmean, hweakB⟩
  rcases hAwork i uB qB hqB hqBmean hweakB with ⟨vB, hvBcont, hvBae, hvBbound⟩
  have hEqB : vB =ᵐ[volume.restrict (B i : Set (𝔼 n))]
      (fun x => (u.val.fst : 𝔼 n → ℝ) (R i x + a i)) := by
    filter_upwards [hvBae, hf] with x hv heq
    exact hv.trans heq
  let vD : 𝔼 n → ℝ := fun x => vB ((R i).symm (x - a i))
  have hback := section2_representative_transport_back n β (R i) (a i) (B i) (D i)
    (hplacement i) (u.val.fst : 𝔼 n → ℝ) vB hvBcont hEqB
  refine ⟨vD, hback.1, hback.2.1, ?_⟩
  change Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) vD ≤
    ENNReal.ofReal (A i) * eLpNorm q ∞ (a32Surface (D i))
  calc
    Section3.section3HolderSeminorm β (D i : Set (𝔼 n)) vD =
        Section3.section3HolderSeminorm β (B i : Set (𝔼 n)) vB := hback.2.2
    _ ≤ Section3.section3HolderSeminorm β (closure (B i : Set (𝔼 n))) vB :=
      section2_holder_seminorm_mono_set β subset_closure vB
    _ ≤ ENNReal.ofReal (A i) * eLpNorm qB ∞ (a32Surface (B i)) := hvBbound
    _ = ENNReal.ofReal (A i) * eLpNorm q ∞ (a32Surface (D i)) := by
      simpa [qB] using congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (A i) * z) hqBnorm

end PaperFormalization.Internal

end
