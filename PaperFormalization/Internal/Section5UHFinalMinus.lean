module

public import PaperFormalization.Internal.Section5UHStatementsFinalInside
public import PaperFormalization.Internal.Section5UHStatementsG3
public import PaperFormalization.Internal.Section5UHFinalInclusionRep
public import PaperFormalization.Internal.Section5UHInclusionGradient
public import PaperFormalization.Internal.Section5UHBridgeC11Datum
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-! # Lemma 5.5: the minus phase

`section5_uh_final_minus_phase`: given the inclusion Hölder estimate (`section2_inclusion_holder_statement`) and the
fixed-exponent Neumann estimate, for the configuration of Lemma 5.5 and any representative
`w` of `u₊` that is continuous on `U ∪ ∂Dᵢ` with `‖w‖_{C^β(∂Dᵢ)} ≤ C_F·Aφ`, the inclusion phase has a `C¹`
representative with `‖∇u₋‖_{C^β(Dᵢ)} ≤ C_m (C_F + 1)/kᵢ · Aφ`, with `C_m` chosen before the configuration.
Route: the inclusion representative `section5_uh_final_inclusion_rep` (the inclusion Hölder estimate at exponent `β`) and
`section5_inclusion_gradient_assembly` with amplitude `K = (C_F + C_I + 1)·Aφ`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section5_uh_final_minus_phase
    (hTi : section2_inclusion_holder_statement) (hNeu : inclusion_neumann_c1beta_statement)
    (n : ℕ) (hn : 2 ≤ n) (σ β : ℝ≥0) (hβ : 0 < β) (hβσ : β ≤ σ) (hσ_lt : σ < 1)
    (γ₀ k₀ : ℝ) (hγ₀ : 0 < γ₀) (hk₀ : 0 < k₀)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_bounded : ∀ i, Bornology.IsBounded (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_domain : ∀ i, IsConnected (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_c11 : Geometry.has_c11_boundary Ω)
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω) :
    ∃ Cm : ℝ, 0 < Cm ∧
    ∀ (R₀ : ℝ) (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    (∀ i, Section3.section3Graph 0 Q 0 R₀ h i ⊆ frontier (B i : Set (EuclideanSpace ℝ (Fin n)))) →
    ∀ (ε : ℝ) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
      (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
    (∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) ''
          (B i : Set (EuclideanSpace ℝ (Fin n)))) →
    ∀ (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
      (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
      (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
      (hgap_value : ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
      (γ : ℝ) (hγ : 0 < γ), γ₀ ≤ γ →
    ∀ (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i), (∀ i, k₀ ≤ k i) →
    ∀ (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
      (f : EuclideanSpace ℝ (Fin n) → ℝ),
    f =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] (φ : EuclideanSpace ℝ (Fin n) → ℝ) →
    (∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ O ∧
      ContDiffOn ℝ 1 f O ∧ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) O) →
    ∀ (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))),
    Section2.is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u →
    ∀ (CF : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ), 0 ≤ CF →
    (∀ i, ContinuousOn w (((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)) ∪
        frontier (D i : Set (EuclideanSpace ℝ (Fin n))))) →
    w =ᵐ[volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))] (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) →
    (∀ i, Section3.section3HolderNorm β (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) w ≤
      ENNReal.ofReal CF * Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f) →
    ∃ vMinus : EuclideanSpace ℝ (Fin n) → ℝ,
      vMinus =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
        (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      (∀ i, ContDiffOn ℝ 1 vMinus (D i : Set (EuclideanSpace ℝ (Fin n)))) ∧
      ∀ i, Section3.section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) +
        Section3.section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vMinus) ≤
          ENNReal.ofReal (Cm * (CF + 1) / k i) *
            Section3.section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f := by
  have hβ1 : β < 1 := lt_of_le_of_lt hβσ hσ_lt
  have hinc0 := section5_uh_final_inclusion_rep hTi n hn σ β hβ hβσ hσ_lt γ₀ hγ₀ B hB_domain
    hB_c2σ Ω hΩ_bounded hΩ_domain hΩ_c11 hΩ_lipschitz
  obtain ⟨CI, hCI, hinc⟩ := hinc0
  have hG30 := section5_inclusion_gradient_assembly hNeu n hn σ β hβ hβ1 γ₀ k₀ hγ₀ hk₀ B hB_bounded hB_c2σ
  obtain ⟨CG, hCG, hG3⟩ := hG30
  refine ⟨CG * (CI + 1), mul_pos hCG (by linarith only [hCI]), ?_⟩
  intro R₀ Q h hfaces ε hε a D hplacement hD_lipschitz hD_inside hclearance hgap_value γ hγ hγ_lower
    k hk hk_lower φ f hf hf_c11 u hsol CF w hCF hwc hwae hwH
  have hvM0 := hinc R₀ Q h hfaces ε hε a D hplacement hD_lipschitz
    hD_inside hclearance hgap_value γ hγ hγ_lower k hk φ f hf hf_c11 u hsol
  obtain ⟨vM, hvMae, hvMc, hvM_abs, hvMsemi0⟩ := hvM0
  have hAφ_lt := (section5_c11_datum_boundary_norm n β hβ1.le Ω hΩ_bounded f hf_c11).2
  have hAex : ∃ A : ℝ, A = (section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f).toReal :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ := hAex
  rw [← hA] at hvM_abs hvMsemi0
  have hA0 : 0 ≤ A := hA ▸ ENNReal.toReal_nonneg
  have hAφ_eq : section3SupNorm (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) f = ENNReal.ofReal A := by
    rw [hA, ENNReal.ofReal_toReal hAφ_lt.ne]
  -- amplitude for the gradient assembly
  have hKex : ∃ K : ℝ, K = (CF + CI + 1) * A := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := hKex
  have hKe : K = CF * A + CI * A + A := by rw [hK]; ring
  have hFA := mul_nonneg hCF hA0
  have hIA := mul_nonneg hCI.le hA0
  have hK0 : 0 ≤ K := by linarith only [hKe, hFA, hIA, hA0]
  have hAK : A ≤ K := by linarith only [hKe, hFA, hIA]
  have hwK : ∀ i, section3HolderNorm β (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) w ≤
      ENNReal.ofReal K := by
    intro i
    refine (hwH i).trans ?_
    rw [hAφ_eq, ← ENNReal.ofReal_mul hCF]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hKe, hIA, hA0])
  have hvMsup : ∀ i, section3SupNorm (D i : Set (EuclideanSpace ℝ (Fin n))) vM ≤ ENNReal.ofReal K := by
    intro i
    unfold section3SupNorm
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    exact (hvM_abs i x x.2).trans hAK
  have hvMsemi : ∀ i, section3HolderSeminorm β (D i : Set (EuclideanSpace ℝ (Fin n))) vM ≤
      ENNReal.ofReal (K / k i) := by
    intro i
    refine (hvMsemi0 i).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hKe, hFA, hA0]) (hk i).le
  have hDc : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => x + (a + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))) ''
          (B i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i
    rw [hplacement i]
    congr 1
    funext x
    abel
  have hG3' := hG3 Ω D
    (fun i => a + (if i = 0 then ε / 2 else -ε / 2) •
      Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))
    hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u
    hγ_lower hk_lower hDc hsol K w vM hK0 hwc hwae hwK hvMc hvMae hvMsup hvMsemi
  obtain ⟨vMinus, h1, h2, h3⟩ := hG3'
  refine ⟨vMinus, h1, h2, ?_⟩
  intro i
  refine (h3 i).trans ?_
  have hki := hk i
  rw [hAφ_eq, ← ENNReal.ofReal_mul
    (div_nonneg (mul_nonneg (mul_nonneg hCG.le (by linarith only [hCI])) (by linarith only [hCF])) hki.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show CG * (CI + 1) * (CF + 1) / k i * A = CG * ((CI + 1) * (CF + 1) * A / k i) by ring]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hki.le) hCG.le
  have he : (CI + 1) * (CF + 1) * A = CF * A + CI * A + A + CF * CI * A := by ring
  have hFIA := mul_nonneg (mul_nonneg hCF hCI.le) hA0
  linarith only [hKe, he, hFIA]

end PaperFormalization.Internal

end
