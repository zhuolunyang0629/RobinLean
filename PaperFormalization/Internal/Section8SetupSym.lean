module

public import PaperFormalization.Internal.Section8SetupStatements
public import PaperFormalization.Internal.Section5MainSetupSym

/-! # Section 8 thin-regime setup: the symmetric add-on

`section8_setup_sym : A52.s8_setup_sym_statement`. The proof of `section5_setup_sym` (even graphs,
odd representatives, contact sidedness ⇒ odd face data near `0`), with the coefficient step
`section5_setup_coeff_odd` replaced by `section8_setup_coeff_odd` for the Γ-weighted coefficients: odd data give
`gᵢ(0) = 0`, so `bₙ = 0`, `A = 0`, and `b′ = −(2μ − 2γ̄⁻¹)⁻¹ Σ Γᵢ(0)⁻¹∇gᵢ(0)` (the `bₙ∇Γ` term drops), which is odd
in `t_j`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- Odd face data (vanishing at `0`, odd derivative) give `A = bₙ = 0` and `t ↦ ⟪b′, t⟫` odd in `t_j`. -/
theorem section8_setup_coeff_odd {d : ℕ} (ε μ γbar : ℝ) (Γ g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin d) (h0 : ∀ i, g i 0 = 0)
    (hD : ∀ i t, fderiv ℝ (g i) 0 (section5ReflE j t) = -fderiv ℝ (g i) 0 t) :
    (s8AffineCoeff ε μ γbar Γ g).1 = 0 ∧ (s8AffineCoeff ε μ γbar Γ g).2.2 = 0 ∧
    ∀ t, inner ℝ (s8AffineCoeff ε μ γbar Γ g).2.1 (section5ReflE j t) =
      -inner ℝ (s8AffineCoeff ε μ γbar Γ g).2.1 t := by
  have hgr : ∀ i v, inner ℝ (gradient (g i) 0) v = fderiv ℝ (g i) 0 v := fun i v => by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · simp [s8AffineCoeff, h0]
  · simp [s8AffineCoeff, h0]
  · intro t
    unfold s8AffineCoeff
    split_ifs with hres
    · simp
    · simp only [h0, sub_self, zero_div, zero_smul, sub_zero, inner_smul_left, inner_add_left, hgr, hD]
      simp only [RCLike.conj_to_real]
      ring

/-- The symmetric add-on. -/
theorem section8_setup_sym : s8_setup_sym_statement := by
  intro n hn σ hσ1 B hB_c2σ R₀ c₁ c₂ ε μ γbar hR₀ hc₁ hc₂ hε a Q h hgraphs hcontact hfaces D hplacement hDopen
    U W hUopen hgap_chart hfaceU hWU uP uM vPlus vM hvP hvPae hvM hvMae Γ g hg hgface j refl hUinv huP huM
  have hrefl : ∀ x, refl x = a + section5ReflL Q j (x - a) := fun x => section5Refl_eq a Q j x
  have hinv : ∀ x, refl (refl x) = x := fun x => section5_setup_refl_invol a Q j x
  have hrc : Continuous refl := by
    have hfun : refl = fun x => a + section5ReflL Q j (x - a) := funext hrefl
    rw [hfun]
    fun_prop
  -- even graphs
  have hle : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, (h 1).val t ≤ (h 0).val t := by
    intro t ht
    have h1 := hgraphs.2.1 t ht
    have h2 : 0 ≤ c₁ * ‖t‖ ^ 2 := mul_nonneg hc₁.le (sq_nonneg _)
    simp only at h1
    linarith
  have heven := section5_graph_reflection_symmetry n R₀ ε a Q (fun i => (h i).val) U hR₀ hε
    (fun i => (h i).property.continuousOn) hle hgap_chart hfaceU j hUinv
  simp only at heven
  -- odd representative on `U`: vPlus odd
  have hvPodd := section5_odd_continuous_representative n a Q j U vPlus uP hUopen hUinv hvP hvPae huP
  -- sidedness near the contact
  have hB1 : ∀ i, section2_has_c1beta_boundary σ (B i) := fun i =>
    section5_c2sigma_chart_c1beta_boundary n σ σ hσ1 (B i) (hB_c2σ i)
  have hside0 := section5_contact_sidedness n hn σ R₀ B hR₀ hB1
  obtain ⟨r, hr, hrR, hside⟩ := hside0
  have hside' := hside Q (fun i => (h i).val) c₁ c₂ hc₁ hc₂ hgraphs hcontact hfaces
  have hsgex : ∀ i : Fin 2, ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧ ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ),
      ‖y‖ < r → |z| < r →
      (Q.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ 0 < sg * (z - (h i).val y)) := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine ⟨1, Or.inl rfl, fun y z hy hz => ?_⟩
      rw [(hside' y z hy hz).1, one_mul, sub_pos]
    · refine ⟨-1, Or.inr rfl, fun y z hy hz => ?_⟩
      rw [(hside' y z hy hz).2, neg_one_mul, neg_pos, sub_neg]
  -- face data odd near 0
  have hgodd : ∀ i, ∀ᶠ t in 𝓝 (0 : EuclideanSpace ℝ (Fin (n - 1))), g i (section5ReflE j t) = -g i t := by
    intro i
    have hsg := hsgex i
    obtain ⟨sg, hsg1, hsg2⟩ := hsg
    have hSsub : D i ∩ refl ⁻¹' D i ⊆ D 0 ∪ D 1 := by
      intro x hx
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · exact Or.inl hx.1
      · exact Or.inr hx.1
    have hSopen : IsOpen (D i ∩ refl ⁻¹' D i) := (hDopen i).inter ((hDopen i).preimage hrc)
    have hSinv : ∀ x, x ∈ D i ∩ refl ⁻¹' D i ↔ refl x ∈ D i ∩ refl ⁻¹' D i := by
      intro x
      simp only [Set.mem_inter_iff, Set.mem_preimage, hinv]
      exact and_comm
    have hodd := section5_odd_continuous_representative n a Q j (D i ∩ refl ⁻¹' D i) vM uM hSopen hSinv
      ((hvM i).mono (Set.inter_subset_left.trans subset_closure))
      (ae_restrict_of_ae_restrict_of_subset hSsub hvMae) (ae_restrict_of_ae_restrict_of_subset hSsub huM)
    have hgr := (h i).property.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hR₀)
    exact section5_setup_face_odd a Q j (hplacement i) hr hrR.le hgr (hgraphs.1 i).1
      (fun t ht => heven i t ht) hsg1 hsg2 hrefl (hvM i) hodd (hgface i)
  have hgd := fun i => section5_setup_odd_deriv j (hg i) (hgodd i)
  obtain ⟨hA, hbN, hbT⟩ := section8_setup_coeff_odd ε μ γbar Γ g j (fun i => (hgd i).1) (fun i => (hgd i).2)
  refine ⟨heven, hA, hbN, ?_⟩
  intro x hxW
  have hxU := hWU hxW
  have hP := hvPodd x hxU
  have hQr : Q (refl x - a) = WithLp.toLp 2 (section5ReflE j (Q (x - a)).fst, (Q (x - a)).snd) := by
    simp only [refl, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hQr, WithLp.toLp_fst, WithLp.toLp_snd, hbT, hA, hbN, hP]
  ring

end PaperFormalization.Internal

end
