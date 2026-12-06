module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Internal.Section2PhaseFacts
public import PaperFormalization.Internal.Section5MainStatements
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators
open PaperFormalization
open PaperFormalization.Section2

namespace PaperFormalization.Internal

theorem section5_scale_integral_ae {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ)
    (f f' : α → ℝ) (h : f =ᵐ[μ] fun x => c * f' x) :
    (∫ x, f x ∂μ) = c * ∫ x, f' x ∂μ :=
  (integral_congr_ae h).trans (integral_const_mul c f')

theorem section5_scale_jump_ae {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ)
    (A A' B B' W : α → ℝ) (hA : A =ᵐ[μ] fun x => c * A' x) (hB : B =ᵐ[μ] fun x => c * B' x) :
    (∫ x, (A x - B x) * W x ∂μ) = c * ∫ x, (A' x - B' x) * W x ∂μ := by
  refine section5_scale_integral_ae μ c _ _ ?_
  filter_upwards [hA, hB] with x h1 h2
  rw [h1, h2]; ring

theorem section5_scale_sum_gamma (γ c : ℝ) (a b : Fin 2 → ℝ) (h : ∀ i, a i = c * b i) :
    (∑ i : Fin 2, γ⁻¹ * a i) = c * ∑ i : Fin 2, γ⁻¹ * b i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]; ring

theorem section5_scale_sum (c : ℝ) (a b : Fin 2 → ℝ) (h : ∀ i, a i = c * b i) :
    (∑ i : Fin 2, a i) = c * ∑ i : Fin 2, b i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem section5_scale_final_add (c a b a' b' : ℝ) (h1 : a = c * a') (h2 : b = c * b')
    (h : a' + b' = 0) : a + b = 0 := by
  rw [h1, h2, ← mul_add, h, mul_zero]

theorem section5_scale_final_sub (c a b a' b' : ℝ) (h1 : a = c * a') (h2 : b = c * b')
    (h : a' - b' = 0) : a - b = 0 := by
  rw [h1, h2, ← mul_sub, h, mul_zero]

theorem section5_scale_lp_apply {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f g : Lp F 2 μ} (h : f = g) (x : α) : (f : α → F) x = (g : α → F) x := by
  rw [h]

theorem section5_scale_snd_snd {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [Module ℝ A] [Module ℝ B] [Module ℝ C] [Module ℝ D] (c : ℝ)
    (x : WithLp 2 (WithLp 2 (A × B) × WithLp 2 (C × D))) : (c • x).snd.snd = c • x.snd.snd := rfl

theorem section5_scale_fst_snd {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [Module ℝ A] [Module ℝ B] [Module ℝ C] [Module ℝ D] (c : ℝ)
    (x : WithLp 2 (WithLp 2 (A × B) × WithLp 2 (C × D))) : (c • x).fst.snd = c • x.fst.snd := rfl

theorem section5_robin_solution_smul_aux (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u uc : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))) (c : ℝ)
    (hu_smul : uc.val = c • u.val)
    (hsol : Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hgap γ hγ k hk φ u) :
    Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hgap γ hγ k hk (c • φ) uc := by
  classical
  obtain ⟨htrace, houter, hinterior⟩ := hsol
  unfold Section2.is_robin_solution
  dsimp only
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1), Ω.isOpen.sdiff isClosed_closure⟩
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  let σ := fun W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) =>
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let g := Internal.section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  let Tplus := boundary_trace n hn U g.1.1 g.1.2
  let Tminus := boundary_trace n hn V g.2.1 g.2.2
  let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace V) := ⟨u.val.snd, u.property.2⟩
  let upc : ↥(Sobolev.h1_subspace U) := ⟨uc.val.fst, uc.property.1⟩
  let umc : ↥(Sobolev.h1_subspace V) := ⟨uc.val.snd, uc.property.2⟩
  have hupc : upc = c • up := by
    apply Subtype.ext
    have e : (c • up).val = c • up.val := rfl
    rw [e]
    change (uc.val).fst = (c • u.val).fst
    rw [hu_smul, WithLp.smul_fst]
  have humc : umc = c • um := by
    apply Subtype.ext
    have e : (c • um).val = c • um.val := rfl
    rw [e]
    change (uc.val).snd = (c • u.val).snd
    rw [hu_smul, WithLp.smul_snd]
  have hPlus : (Tplus upc : (EuclideanSpace ℝ (Fin n)) → ℝ) =ᵐ[σ U]
      c • (Tplus up : (EuclideanSpace ℝ (Fin n)) → ℝ) := by
    filter_upwards [Lp.coeFn_smul c (Tplus up)] with x hx
    change Tplus upc x = c • Tplus up x
    simpa only [hupc, map_smul, Pi.smul_apply] using hx
  have hMinus : (Tminus umc : (EuclideanSpace ℝ (Fin n)) → ℝ) =ᵐ[σ V]
      c • (Tminus um : (EuclideanSpace ℝ (Fin n)) → ℝ) := by
    filter_upwards [Lp.coeFn_smul c (Tminus um)] with x hx
    change Tminus umc x = c • Tminus um x
    simpa only [humc, map_smul, Pi.smul_apply] using hx
  have htransfer := section2_trace_ae_transfer n hn Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have htransferPlus := htransfer (Tplus upc : (EuclideanSpace ℝ (Fin n)) → ℝ)
    (fun x => c • Tplus up x)
  have htransferMinus := htransfer (Tminus umc : (EuclideanSpace ℝ (Fin n)) → ℝ)
    (fun x => c • Tminus um x)
  have hPlusOuter := (htransferPlus.1 hPlus).1
  have hPlusDi (i : Fin 2) := (htransferPlus.1 hPlus).2 i
  have hMinusDi (i : Fin 2) := htransferMinus.2 hMinus i
  have hDiV (i : Fin 2) : (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    fin_cases i
    · exact Or.inl hx
    · exact Or.inr hx
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hPlusOuter, htrace, Lp.coeFn_smul c φ] with x hx1 hx2 hx3
    calc
      Tplus upc x = c • Tplus up x := hx1
      _ = c • φ x := by rw [hx2]
      _ = (c • φ : Lp ℝ 2 (σ Ω)) x := hx3.symm
  · intro v hvzero
    have hgradRep : uc.val.fst.snd = c • (u.val.fst.snd) := by
      exact (congrArg (fun z => z.fst.snd) hu_smul).trans (section5_scale_fst_snd c u.val)
    have hgrad : (uc.val.fst.snd : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))) =ᵐ[
        volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))]
        c • (u.val.fst.snd : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))) := by
      filter_upwards [Lp.coeFn_smul c (u.val.fst.snd)] with x hx
      change (uc.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
        c • (u.val.fst.snd x)
      exact (section5_scale_lp_apply hgradRep x).trans hx
    have hbulk :
        (∫ x, inner ℝ (uc.val.fst.snd x) (v.val.snd x)
          ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) =
        c * (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x)
          ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine section5_scale_integral_ae _ c _ _ ?_
      filter_upwards [hgrad] with x hx
      have hx' : (uc.val.fst.snd x) = c • (u.val.fst.snd x) := hx
      show inner ℝ (uc.val.fst.snd x) (v.val.snd x) = c * inner ℝ (u.val.fst.snd x) (v.val.snd x)
      exact (congrArg (fun z => inner ℝ z (v.val.snd x)) hx').trans (real_inner_smul_left _ _ _)
    have hjump (i : Fin 2) :
        (∫ x, (Tplus upc x - Tminus umc x) * Tplus v x ∂σ (D i)) =
        c * (∫ x, (Tplus up x - Tminus um x) * Tplus v x ∂σ (D i)) := by
      exact section5_scale_jump_ae (σ (D i)) c (fun x => Tplus upc x) (fun x => Tplus up x)
        (fun x => Tminus umc x) (fun x => Tminus um x) (fun x => Tplus v x) (hPlusDi i) (hMinusDi i)
    have hsum : (∑ i : Fin 2, γ⁻¹ *
        ∫ x, (Tplus upc x - Tminus umc x) * Tplus v x ∂σ (D i)) =
        c * (∑ i : Fin 2, γ⁻¹ *
        ∫ x, (Tplus up x - Tminus um x) * Tplus v x ∂σ (D i)) := by
      exact section5_scale_sum_gamma γ c _ _ hjump
    have hEq : (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x)
          ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) +
        (∑ i : Fin 2, γ⁻¹ *
        ∫ x, (Tplus up x - Tminus um x) * Tplus v x ∂σ (D i)) = 0 := houter v hvzero
    exact section5_scale_final_add c _ _ _ _ hbulk hsum hEq
  · intro w
    have hgradRep : uc.val.snd.snd = c • (u.val.snd.snd) := by
      exact (congrArg (fun z => z.snd.snd) hu_smul).trans (section5_scale_snd_snd c u.val)
    have hgradV : (uc.val.snd.snd : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)))
        =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
        c • (u.val.snd.snd : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))) := by
      filter_upwards [Lp.coeFn_smul c (u.val.snd.snd)] with x hx
      change (uc.val.snd.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
        c • (u.val.snd.snd x)
      exact (section5_scale_lp_apply hgradRep x).trans hx
    have hbulkInt (i : Fin 2) :
        (∫ x, k i * inner ℝ (uc.val.snd.snd x) (w.val.snd x)
          ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) =
        c * (∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x)
          ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine section5_scale_integral_ae _ c _ _ ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hDiV i) hgradV] with x hx
      have hx' : (uc.val.snd.snd x) = c • (u.val.snd.snd x) := hx
      show k i * inner ℝ (uc.val.snd.snd x) (w.val.snd x) = c * (k i * inner ℝ (u.val.snd.snd x) (w.val.snd x))
      exact (congrArg (fun z => k i * inner ℝ z (w.val.snd x)) hx').trans
        (by rw [real_inner_smul_left]; ring)
    have hjumpInt (i : Fin 2) :
        (∫ x, (Tplus upc x - Tminus umc x) * Tminus w x ∂σ (D i)) =
        c * (∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i)) := by
      exact section5_scale_jump_ae (σ (D i)) c (fun x => Tplus upc x) (fun x => Tplus up x)
        (fun x => Tminus umc x) (fun x => Tminus um x) (fun x => Tminus w x) (hPlusDi i) (hMinusDi i)
    have hbulkSum :
        (∑ i : Fin 2, ∫ x, k i * inner ℝ (uc.val.snd.snd x) (w.val.snd x)
          ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) =
        c * (∑ i : Fin 2, ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x)
          ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) := by
      exact section5_scale_sum c _ _ hbulkInt
    have hjumpSum :
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus upc x - Tminus umc x) * Tminus w x ∂σ (D i)) =
        c * (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i)) := by
      exact section5_scale_sum_gamma γ c _ _ hjumpInt
    have hEq : (∑ i : Fin 2, ∫ x, k i * inner ℝ (u.val.snd.snd x) (w.val.snd x)
          ∂volume.restrict (D i : Set (EuclideanSpace ℝ (Fin n)))) -
        (∑ i : Fin 2, γ⁻¹ *
          ∫ x, (Tplus up x - Tminus um x) * Tminus w x ∂σ (D i)) = 0 := hinterior w
    exact section5_scale_final_sub c _ _ _ _ hbulkSum hjumpSum hEq

/-- SCALE. Scalar multiples of Robin solutions are Robin solutions. -/
theorem section5_robin_solution_smul : robin_solution_smul_statement := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u c
    hsol
  exact section5_robin_solution_smul_aux n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
    hclearance hgap γ hγ k hk φ u _ c (Submodule.coe_smul_of_tower c u) hsol

end PaperFormalization.Internal

end
