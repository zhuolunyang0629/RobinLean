module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Internal.Section2LinfBound
public import PaperFormalization.Internal.Section5UHStatementsA3B
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! # Theorems 1.1 / 1.5, normalization: scaling lemmas

Homogeneity of the pointwise boundary supremum, scaling of the `C¹,¹` datum hypothesis, a.e. transfer of
oddness and of the representative, the transported gradient clauses, and the zero-datum case (`Aφ = 0` ⇒ the
outer phase vanishes a.e., by the L∞ bound and `‖φ‖∞ ≤ Aφ`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

/-- The pointwise boundary supremum is absolutely homogeneous. -/
theorem section5_norm_supNorm_smul {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    Section3.section3SupNorm S (c • f) = ENNReal.ofReal |c| * Section3.section3SupNorm S f := by
  unfold Section3.section3SupNorm
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg c)]

/-- The `C¹,¹`-near-the-boundary datum hypothesis is stable under scalar multiplication. -/
theorem section5_norm_c11_smul {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (hf : ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ S ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O) :
    ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ S ⊆ O ∧
      ContDiffOn ℝ 1 (c • f) O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ (c • f)) O := by
  obtain ⟨O, hO, hSO, hC, K, hK⟩ := hf
  refine ⟨O, hO, hSO, hC.const_smul c, ‖c‖₊ * K, ?_⟩
  rw [fderiv_const_smul_field]
  exact (lipschitzWith_smul c).comp_lipschitzOnWith hK

/-- A.e. oddness transfers from `g` to `g' = c • g` (a.e. on `S`) when the reflection is
quasi-measure-preserving and maps `S` into itself a.e. on `S`. -/
theorem section5_norm_odd_transfer {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : X → X}
    (hr : QuasiMeasurePreserving r μ μ) {S : Set X} (hSm : MeasurableSet S)
    (hS : ∀ᵐ x ∂μ.restrict S, r x ∈ S) {g g' : X → ℝ} (c : ℝ) (hg' : g' =ᵐ[μ.restrict S] c • g)
    (hodd : ∀ᵐ x ∂μ.restrict S, g (r x) = -g x) :
    ∀ᵐ x ∂μ.restrict S, g' (r x) = -g' x := by
  have h1 : ∀ᵐ x ∂μ, x ∈ S → g' x = (c • g) x := (ae_restrict_iff' hSm).1 hg'
  have h2 : ∀ᵐ x ∂μ, r x ∈ S → g' (r x) = (c • g) (r x) := hr.ae h1
  have h3 := ae_restrict_of_ae (s := S) h2
  filter_upwards [h3, hS, hodd, hg'] with x ha hb hc hd
  rw [ha hb, hd, Pi.smul_apply, Pi.smul_apply, hc, smul_eq_mul, smul_eq_mul]
  ring

/-- Undo the normalization on the representative. -/
theorem section5_norm_ae_back {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : ℝ} (hA : A ≠ 0)
    {v' g g' : X → ℝ} (hv' : v' =ᵐ[μ] g') (hg' : g' =ᵐ[μ] A⁻¹ • g) : A • v' =ᵐ[μ] g := by
  filter_upwards [hv', hg'] with x h1 h2
  rw [Pi.smul_apply, h1, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hA, one_mul]

/-- One gradient clause of the conclusion, transported from the normalized datum (`Aφ' = 1`) to
`Aφ = A`. -/
theorem section5_norm_clause {n : ℕ} {P : Prop} {v' : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {X A : ℝ} {S S' : ℝ≥0∞}
    (hb : P → ENNReal.ofReal ‖fderiv ℝ v' x‖ ≤ ENNReal.ofReal X * S') (hS' : S' = 1)
    (hS : S = ENNReal.ofReal A) (hA : 0 < A) :
    P → ENNReal.ofReal ‖fderiv ℝ (A • v') x‖ ≤ ENNReal.ofReal X * S := by
  intro hP
  have h := hb hP
  rw [hS', mul_one] at h
  rw [hS, fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hA.le,
    ENNReal.ofReal_mul hA.le, mul_comm (ENNReal.ofReal X)]
  gcongr

/-- A gradient clause for the zero representative. -/
theorem section5_norm_clause_zero {n : ℕ} {P : Prop} {x : EuclideanSpace ℝ (Fin n)} {R : ℝ≥0∞} :
    P → ENNReal.ofReal ‖fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ R := by
  intro _
  have h : fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by simp
  rw [h, norm_zero, ENNReal.ofReal_zero]
  exact zero_le

/-- The normalized datum has unit boundary supremum. -/
theorem section5_norm_unit {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {A : ℝ} (hA : 0 < A)
    (hS : Section3.section3SupNorm S f = ENNReal.ofReal A) :
    Section3.section3SupNorm S (A⁻¹ • f) = 1 := by
  rw [section5_norm_supNorm_smul, hS, abs_of_pos (inv_pos.2 hA), ← ENNReal.ofReal_mul (inv_pos.2 hA).le,
    inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one]

/-- Zero boundary datum: the outer phase vanishes a.e. (L∞ bound + `‖φ‖∞ ≤ Aφ`). -/
theorem section5_norm_zero_plus (n : ℕ) (hn : 2 ≤ n)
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
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hD_domain : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))))
    (γ : ℝ) (hγ : 0 < γ) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hsol : is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : f =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))]
      (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (h0 : Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = 0) :
    (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))] 0 := by
  have hB4 := section5_ess_sup_le_sup n Ω φ f hf
  have hL := section2_linf_bound_of_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap hΩ_domain hD_domain γ hγ k hk φ u hsol
  obtain ⟨hL1, -⟩ := hL
  have hz : eLpNorm (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∞ (volume.restrict
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))) = 0 :=
    le_antisymm (hL1.trans (hB4.trans h0.le)) zero_le
  exact (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 hz

/-- Components of a scalar multiple of a piecewise `H¹` pair (outer phase). -/
theorem section5_norm_smul_plus {n : ℕ} {Ω D₀ D₁ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (u : ↥(Sobolev.piecewise_h1_subspace Ω D₀ D₁)) (c : ℝ) :
    ((c • u).val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D₀ : Set (EuclideanSpace ℝ (Fin n))) ∪ D₁))]
      c • (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hu : (c • u).val = c • u.val := Submodule.coe_smul_of_tower c u
  have h1 : (c • u).val.fst.fst = c • u.val.fst.fst := by rw [hu, WithLp.smul_fst, WithLp.smul_fst]
  rw [h1]
  exact Lp.coeFn_smul c u.val.fst.fst

/-- Components of a scalar multiple of a piecewise `H¹` pair (inner phase). -/
theorem section5_norm_smul_minus {n : ℕ} {Ω D₀ D₁ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (u : ↥(Sobolev.piecewise_h1_subspace Ω D₀ D₁)) (c : ℝ) :
    ((c • u).val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      ((D₀ : Set (EuclideanSpace ℝ (Fin n))) ∪ D₁)]
      c • (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hu : (c • u).val = c • u.val := Submodule.coe_smul_of_tower c u
  have h1 : (c • u).val.snd.fst = c • u.val.snd.fst := by rw [hu, WithLp.smul_snd, WithLp.smul_fst]
  rw [h1]
  exact Lp.coeFn_smul c u.val.snd.fst

/-- The normalized boundary datum agrees with the normalized trace datum. -/
theorem section5_norm_datum_smul {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (φ : Lp ℝ 2 μ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : f =ᵐ[μ] (φ : EuclideanSpace ℝ (Fin n) → ℝ))
    (c : ℝ) : (c • f) =ᵐ[μ] ((c • φ : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin n) → ℝ) := by
  filter_upwards [hf, Lp.coeFn_smul c φ] with x h1 h2
  rw [Pi.smul_apply, h1, h2, Pi.smul_apply]

end PaperFormalization.Internal

end
