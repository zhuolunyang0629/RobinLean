module

public import PaperFormalization.Internal.Section5MainStatements4
public import PaperFormalization.Internal.Section5UHContactChart
public import PaperFormalization.Internal.Section5MainDatumFace
public import PaperFormalization.Internal.Section5MainDatumLip
public import PaperFormalization.Internal.Section5MainDatumTrace
public import PaperFormalization.Internal.NormCharacterization
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Algebra.Group.Basic

/-! # The Lemma 5.6 face datum is the inclusion representative and is Lipschitz

Theorems 1.1 / 1.5, face datum (`inclusion_face_datum_statement`). The placed face
`face_i(t) = a + Qᵀ(t, ±ε/2 + h_i t)` is the translate of the `hfaces` graph, so it lies on `∂Dᵢ`; points just
across it lie in the gap chart, hence in `U` and outside `closure Dᵢ`. With the `C^{2,σ}` charts of `∂Bᵢ`
(`section5_main_datum_side_face`) the shifted face points `face_i(t) ± s e` lie in `Dᵢ`, so
`vM ∘ face_i` is `(1 + Mᵢ) L`-Lipschitz (`section5_main_datum_lip`). The local trace continuity lemma (`section5_local_trace_continuous`)
identifies the trace of `vM` on compact face pieces with `vM`, and `section5_main_datum_eq_of_ae` upgrades the
a.e. identity with the continuous datum `g` to equality on `ball 0 R₀`. (`hcontact` is not used.) -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- The Lemma 5.6 face datum is the inclusion representative and is Lipschitz. -/
theorem section5_inclusion_face_datum : inclusion_face_datum_statement := by
  intro n hn σ hσ hσ_lt R₀ c₁ hR₀ hc₁ M hM B hB_bounded hB_c2σ Ω hΩ_bounded hΩ_lipschitz Q h c₂ hc₂
    hgraphs hnorms hfaces ε hε a D hplacement hD_lipschitz hD_inside hclearance hgap_value U hgap_chart
    u vM L hL hvM_ae hvM_cont hvM_C1 hvM_grad Vminus phase um Tminus g hg_cont hg_ae
  have hfin : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hfin3 : ∀ i j m : Fin 2, i ≠ j → m = i ∨ m = j := by decide
  have hex : ∃ e : EuclideanSpace ℝ (Fin n),
      e = Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := hex
  rw [← he] at hplacement
  have hsplit : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
      Q.symm (WithLp.toLp 2 (y, t)) = Q.symm (WithLp.toLp 2 (y, 0)) + t • e := fun y t => by
    rw [he]; exact section5F_split Q y t
  -- the two inclusions have disjoint closures
  have hsep : ∀ x ∈ closure (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ closure (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y := by
    intro x hx y hy
    have h1 : ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))),
        closure (D 0 : Set (EuclideanSpace ℝ (Fin n))) ⊆ {x | ε ≤ dist x y} := fun y hy =>
      closure_minimal (fun x hx => hgap_value x hx y hy)
        (isClosed_le continuous_const (continuous_id.dist continuous_const))
    have h2 : closure (D 1 : Set (EuclideanSpace ℝ (Fin n))) ⊆ {y | ε ≤ dist x y} :=
      closure_minimal (fun y hy => h1 y hy hx) (isClosed_le continuous_const (continuous_const.dist continuous_id))
    exact h2 hy
  have hdisj : ∀ i j : Fin 2, i ≠ j → ∀ x ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))),
      x ∉ closure (D j : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i j hij x hx hxj
    rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
    · exact hij rfl
    · have := hsep x hx x hxj; rw [dist_self] at this; linarith
    · have := hsep x hxj x hx; rw [dist_self] at this; linarith
    · exact hij rfl
  have hsubU : ∀ i : Fin 2, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ (D 0 : Set _) ∪ D 1 := by
    intro i; rcases hfin i with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  -- translation between `Bᵢ` and `Dᵢ`
  have hDimg : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin n)), x ∈ (B i : Set _) →
      x + (a + (if i = 0 then ε / 2 else -ε / 2) • e) ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i x hx; rw [hplacement i]; exact ⟨x, hx, by beta_reduce; abel⟩
  have hDcl : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin n)), x ∈ closure (B i : Set _) →
      x + (a + (if i = 0 then ε / 2 else -ε / 2) • e) ∈ closure (D i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i x hx; rw [hplacement i]
    exact image_closure_subset_closure_image (by fun_prop) ⟨x, hx, by beta_reduce; abel⟩
  have hDpre : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin n)),
      x + (a + (if i = 0 then ε / 2 else -ε / 2) • e) ∈ (D i : Set (EuclideanSpace ℝ (Fin n))) →
      x ∈ (B i : Set _) := by
    intro i x hx; rw [hplacement i] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hyx' : a + y + (if i = 0 then ε / 2 else -ε / 2) • e =
        x + (a + (if i = 0 then ε / 2 else -ε / 2) • e) := hyx
    have h2 : y + (a + (if i = 0 then ε / 2 else -ε / 2) • e) =
        x + (a + (if i = 0 then ε / 2 else -ε / 2) • e) := by rw [← hyx']; abel
    rwa [← add_right_cancel h2]
  have hfaceq : ∀ (i : Fin 2) (t : EuclideanSpace ℝ (Fin (n - 1))),
      a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)) =
        Q.symm (WithLp.toLp 2 (t, (h i).val t)) + (a + (if i = 0 then ε / 2 else -ε / 2) • e) := by
    intro i t
    rw [hsplit t ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t), hsplit t ((h i).val t), add_smul]
    abel
  have hfrB : ∀ (i : Fin 2), ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      Q.symm (WithLp.toLp 2 (t, (h i).val t)) ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i t ht
    apply hfaces i
    have ht' : ‖t‖ < R₀ := by simpa using ht
    simp [section3Graph, ht']
  -- points just across the face lie in the gap chart, hence outside the inclusion
  have hgapB : ∀ (i : Fin 2), ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀, ∀ s : ℝ,
      0 < s → s < ε → Q.symm (WithLp.toLp 2 (t, (h i).val t)) -
        (s * (if i = 0 then (1 : ℝ) else -1)) • e ∉ (B i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i t ht s hs hsε hB
    have h1 := hDimg i _ hB
    have h2 : Q.symm (WithLp.toLp 2 (t, (h i).val t)) - (s * (if i = 0 then (1 : ℝ) else -1)) • e +
        (a + (if i = 0 then ε / 2 else -ε / 2) • e) = a + Q.symm (WithLp.toLp 2
          (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t - s * (if i = 0 then (1 : ℝ) else -1))) := by
      rw [hsplit t (_ - _), hsplit t ((h i).val t), sub_smul, add_smul]; abel
    rw [h2] at h1
    have hgap0 : 0 ≤ (h 0).val t - (h 1).val t :=
      le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hgraphs.2.1 t ht)
    have ht' : ‖t‖ < R₀ := by simpa using ht
    have hQ1 : ∀ Z : ℝ, (Q (a + Q.symm (WithLp.toLp 2 (t, Z)) - a)).fst = t := fun Z => by simp
    have hQ2 : ∀ Z : ℝ, (Q (a + Q.symm (WithLp.toLp 2 (t, Z)) - a)).snd = Z := fun Z => by simp
    have hmem : a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t -
        s * (if i = 0 then (1 : ℝ) else -1))) ∈
        section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀ := by
      simp only [section3GapSet, Set.mem_ofPred_eq, hQ1, hQ2, sub_zero]
      rcases hfin i with rfl | rfl
      · rw [ite_eq_left rfl, ite_eq_left rfl]
        exact ⟨Set.mem_univ _, ht', by linarith, by linarith, ht'⟩
      · rw [ite_eq_right (show ¬((1 : Fin 2) = 0) by decide), ite_eq_right (show ¬((1 : Fin 2) = 0) by decide)]
        exact ⟨Set.mem_univ _, ht', by linarith, by linarith, ht'⟩
    have h3 : _ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set _) ∪ D 1) := hgap_chart hmem
    exact h3.2 (subset_closure (hsubU i h1))
  have hchartB : ∀ (i : Fin 2), ∀ x ∈ frontier (B i : Set (EuclideanSpace ℝ (Fin n))), ∃ r : ℝ, 0 < r ∧
      ∃ Qx : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContDiffOn ℝ 1 f (Metric.ball 0 r) ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ), ‖y‖ < r → |z| < r →
          (x + Qx.symm (WithLp.toLp 2 (y, z)) ∈ (B i : Set _) ↔ f y < z) := by
    intro i x hx
    have hc := hB_c2σ i x hx
    obtain ⟨r, hr, Qx, q, -, -, hiff⟩ := hc
    exact ⟨r, hr, Qx, q.val, q.2.of_le (by norm_num), hiff⟩
  have hhd : ∀ (i : Fin 2), ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      DifferentiableAt ℝ (h i).val t := fun i t ht =>
    ((h i).2.differentiableOn two_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds ht)
  have hσi : ∀ i : Fin 2, (if i = 0 then (1 : ℝ) else -1) = 1 ∨ (if i = 0 then (1 : ℝ) else -1) = -1 :=
    fun i => by split_ifs <;> simp
  have hsideB : ∀ (i : Fin 2), ∀ τ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin (n - 1)) in 𝓝 (0, τ), 0 < z.1 →
        Q.symm (WithLp.toLp 2 (z.2, (h i).val z.2)) + (z.1 * (if i = 0 then (1 : ℝ) else -1)) • e ∈
          (B i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i τ hτ
    have hs := section5_main_datum_side_face (B i).isOpen (hchartB i) Q (hhd i) (hfrB i) (hσi i) hε
      (by rw [← he]; exact hgapB i) τ hτ
    rw [← he] at hs
    exact hs
  -- the analytic data
  have hhM : ∀ (i : Fin 2), ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ‖fderiv ℝ (h i).val t‖ ≤ M i := fun i =>
    section5_main_datum_norm_le_of_supNorm (hM i)
      ((section4C2HolderNorm_second_le σ (h i)).trans (hnorms i).le)
  have hvd : ∀ (i : Fin 2), ∀ x ∈ (D i : Set (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ vM x :=
    fun i x hx => ((hvM_C1 i).differentiableOn one_ne_zero x hx).differentiableAt ((D i).isOpen.mem_nhds hx)
  have hcl : ∀ (i : Fin 2), ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)) ∈
        closure (D i : Set (EuclideanSpace ℝ (Fin n))) := fun i t ht => by
    rw [hfaceq i t]; exact hDcl i _ (frontier_subset_closure (hfrB i t ht))
  have hLip : ∀ (i : Fin 2), ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      |vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t))) -
        vM (a + Q.symm (WithLp.toLp 2 (t', (if i = 0 then ε / 2 else -ε / 2) + (h i).val t')))| ≤
        (1 + M i) * L * ‖t - t'‖ := by
    intro i t ht t' ht'
    refine section5_main_datum_lip hL (hvM_cont i) (hvd i)
      (section5_main_datum_norm_le_of_supNorm hL (hvM_grad i)) Q a
      (k := fun t => (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)
      (fun t ht => (hhd i t ht).const_add _) (fun t ht => by rw [fderiv_const_add]; exact hhM i t ht)
      (hcl i) ((if i = 0 then (1 : ℝ) else -1) • e) (fun τ hτ => ?_) ht ht'
    filter_upwards [hsideB i τ hτ] with z hz hz0
    have h1 := hDimg i _ (hz hz0)
    convert h1 using 1
    rw [hfaceq i z.2, smul_smul]
    abel
  -- identification on the face
  have hnotin : ∀ (i : Fin 2), ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)) ∉
        (D i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i t ht hX
    rw [hfaceq i t] at hX
    have hB := hDpre i _ hX
    have hfr := hfrB i t ht
    rw [frontier, (B i).isOpen.interior_eq] at hfr
    exact hfr.2 hB
  have hident := section5_main_datum_ident_of_trace n hn Q h ε a D Vminus rfl phase.2.1 phase.2.2 um vM
    hcl hnotin hdisj hvM_cont hvM_ae g hg_cont hg_ae
  refine ⟨hident, fun i t ht t' ht' => ?_⟩
  rw [hident i t ht, hident i t' ht']
  have hMi : 1 + M i ≤ 1 + M 0 + M 1 := by
    rcases hfin i with rfl | rfl <;> linarith [hM 0, hM 1]
  calc _ ≤ (1 + M i) * L * ‖t - t'‖ := hLip i t ht t' ht'
    _ ≤ (1 + M 0 + M 1) * L * ‖t - t'‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMi hL) (norm_nonneg _)

end PaperFormalization.Internal

end
