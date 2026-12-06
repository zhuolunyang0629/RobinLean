module

public import PaperFormalization.Internal.Section5MainSetupAux
public import PaperFormalization.Internal.Section5MainSetupFace
public import PaperFormalization.Internal.Section5UHGraphReflection
public import PaperFormalization.Internal.Section5UHOddRepresentative
public import PaperFormalization.Internal.Section5UHContactSidedness
public import PaperFormalization.Internal.Section5UHBridgeBoundary
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3GraphGeometry
public import Mathlib.Tactic.FinCases

/-! # Symmetric add-on to the thin-regime setup

`section5_setup_sym`: under the reflection premises of Theorem 1.1 (U invariant, `u₊`, `u₋` a.e. odd), the
graphs are even, the gap representative `vPlus` is odd on `U`, the inclusion representative is odd on
`Dᵢ ∩ refl⁻¹ Dᵢ`, hence (by sidedness, `section5_contact_sidedness`, and `section5_setup_face_odd`) the face data are odd near `0`, so the
affine coefficients are `A = bN = 0` with `bT ∥ e_j`, and `V = vPlus − affine` is odd. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
  PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The reflection is an involution. -/
theorem section5_setup_refl_invol {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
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
    intro y; ext k; by_cases hk : k = j <;> simp [hk]; ring
  simp only [r, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, hE]
  have h2 : WithLp.toLp 2 ((Q (x - a)).fst, (Q (x - a)).snd) = Q (x - a) := by
    rw [← WithLp.ofLp_fst, ← WithLp.ofLp_snd, Prod.mk.eta, WithLp.toLp_ofLp]
  rw [h2, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]

theorem section5_setup_sym {n : ℕ} (hn : 2 ≤ n) (σ : ℝ≥0) (hσ1 : σ ≤ 1)
    (B : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hB_c2σ : ∀ i, ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))),
      ∃ r : ℝ, 0 < r ∧ ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ q : Section4.section4C2Graph (n - 1) r,
        q.val 0 = 0 ∧ Section4.section4C2HolderNorm σ q < ⊤ ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set (EuclideanSpace ℝ (Fin n))) ↔ q.val y < z))
    {R₀ c₁ c₂ ε μ γ : ℝ} (hR₀ : 0 < R₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (hgraphs : Section3.section3_graph_geometry R₀ c₁ c₂ (fun i => (h i).val))
    (hcontact : closure (B 0 : Set (EuclideanSpace ℝ (Fin n))) ∩ closure (B 1 : Set (EuclideanSpace ℝ (Fin n))) = {0})
    (hfaces : ∀ i, Section3.section3Graph 0 Q 0 R₀ (fun i => (h i).val) i ⊆
      frontier (B i : Set (EuclideanSpace ℝ (Fin n))))
    (D : Fin 2 → Set (EuclideanSpace ℝ (Fin n)))
    (hplacement : ∀ i, D i =
      (fun x => a + x + (if i = 0 then ε / 2 else -ε / 2) •
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) '' (B i : Set (EuclideanSpace ℝ (Fin n))))
    (hDopen : ∀ i, IsOpen (D i))
    (U W : Set (EuclideanSpace ℝ (Fin n))) (hUopen : IsOpen U)
    (hgap_chart : Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ ⊆ U)
    (hfaceU : ∀ i, Section3.section3Graph a Q ε R₀ (fun i => (h i).val) i ∩ U = ∅) (hWU : W ⊆ U)
    (uP uM vPlus vM : EuclideanSpace ℝ (Fin n) → ℝ) (hvP : ContinuousOn vPlus U)
    (hvPae : vPlus =ᵐ[volume.restrict U] uP)
    (hvM : ∀ i, ContinuousOn vM (closure (D i))) (hvMae : vM =ᵐ[volume.restrict (D 0 ∪ D 1)] uM)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) 0)
    (hgface : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      g i t = vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t))))
    (j : Fin (n - 1)) :
    let refl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x =>
      a + Q.symm (WithLp.toLp 2
        ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
          (Q (x - a)).snd))
    (∀ x, x ∈ U ↔ refl x ∈ U) →
    (∀ᵐ x ∂volume.restrict U, uP (refl x) = -uP x) →
    (∀ᵐ x ∂volume.restrict (D 0 ∪ D 1), uM (refl x) = -uM x) →
    (∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t) ∧
    (∀ x ∈ W,
      vPlus (refl x) - ((section5AffineCoefficients ε μ γ hε hμ hγ g hg).1 +
        inner ℝ (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.1 (Q (refl x - a)).fst +
        (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.2 * (Q (refl x - a)).snd) =
      -(vPlus x - ((section5AffineCoefficients ε μ γ hε hμ hγ g hg).1 +
        inner ℝ (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.1 (Q (x - a)).fst +
        (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.2 * (Q (x - a)).snd))) := by
  intro refl hUinv huP huM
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
  refine ⟨heven, ?_⟩
  -- `vPlus` is odd on `U`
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
  have hco := section5_setup_coeff_odd ε μ γ hε hμ hγ g hg j (fun i => (hgd i).1) (fun i => (hgd i).2)
  obtain ⟨hA, hbN, hbT⟩ := hco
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
