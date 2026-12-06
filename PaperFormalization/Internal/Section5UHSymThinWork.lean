module

public import PaperFormalization.Internal.Section5UHSymThinDefs
public import PaperFormalization.Internal.Section5UHSymThinAux
public import PaperFormalization.Internal.Section5UHInclusionNorms
public import PaperFormalization.Internal.Section5UHGapPaths
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Lemma 5.5, symmetric thin step: the estimate for a fixed configuration

* `section5_uh_symthin_datum`: the face datum `gᵢ = vM ∘ faceᵢ` has `‖gᵢ‖_{C^σ(B_{R₀})} ≤ cg · K₀`,
  `cg = 1 + CI/k₀ · (2 + M₀ + M₁)`.
* `section5_uh_symthin_graph_disjoint`: the face graphs miss `U = Ω \ closure (D₀ ∪ D₁)`.
* `section5_uh_symthin_vbound`: the symmetric thin plus-phase estimate (exponent `βγ`, constant `CA` before `γ`) on the gap chart `W` with
  `V = v` (no affine subtraction: `gᵢ(0) = 0`, `v` odd), then the weighted-gradient Hölder bound at `βγ` with `c = 0`, then the lowering
  `β ≤ βγ` (factor `Dm`) and the sup bound: `‖v‖_{C^β(Ω_{R₀/4})} ≤ (1 + Dm · C10 · CA · cg) · K₀`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_uh_symthin_datum {n : ℕ} (σ : ℝ≥0) (hσ1 : σ ≤ 1) {R₀ c₁ ε K₀ CI k₀ : ℝ}
    {M : Fin 2 → ℝ} (hM : ∀ i, 0 ≤ M i) (hK₀ : 0 ≤ K₀) (hCI : 0 < CI) (hk₀ : 0 < k₀)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeo : section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) h)
    (D : Fin 2 → Set (EuclideanSpace ℝ (Fin n)))
    (hfacesD : ∀ i, section3Graph a Q ε R₀ h i ⊆ frontier (D i))
    (k : Fin 2 → ℝ) (hk_lower : ∀ i, k₀ ≤ k i)
    (vM : EuclideanSpace ℝ (Fin n) → ℝ) (hvMc : ∀ i, ContinuousOn vM (closure (D i)))
    (hvM_abs0 : ∀ i, ∀ x ∈ D i, |vM x| ≤ K₀)
    (hvMsemi0 : ∀ i, section3HolderSeminorm σ (D i) vM ≤ ENNReal.ofReal (CI / k i * K₀)) :
    ∀ i, section3HolderNorm σ (Metric.ball 0 R₀)
      (fun t => vM (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))) ≤
        ENNReal.ofReal ((1 + CI / k₀ * (2 + M 0 + M 1)) * K₀) := by
  have hc₂s : 0 < 1 + M 0 + M 1 := by linarith [hM 0, hM 1]
  intro i
  have hvM_abs : ∀ x ∈ closure (D i), |vM x| ≤ K₀ := section5_incl_abs_closure (hvMc i) (hvM_abs0 i)
  have hvM_pairs : ∀ x ∈ closure (D i), ∀ y ∈ closure (D i),
      |vM x - vM y| ≤ CI / k₀ * K₀ * ‖x - y‖ ^ (σ : ℝ) := by
    refine section5_incl_pairs_closure σ (hvMc i) ?_
    refine section5_incl_pairs_of_holderSeminorm_le σ _ vM _ (by positivity) ?_
    refine (hvMsemi0 i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hK₀))
    exact div_le_div_of_nonneg_left hCI.le hk₀ (hk_lower i)
  have hX : ∀ (t : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      Q (a + Q.symm (WithLp.toLp 2 (t, s)) - a) = WithLp.toLp 2 (t, s) := fun t s => by
    rw [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
  refine (section5_uh_symthin_face_datum σ hσ1 hc₂s.le hK₀ (by positivity) a Q (h i)
    (fun t ht t' ht' => section5_uh_graph_lipschitz hgeo hc₂s i ht ht') _ vM ?_ hvM_abs
    hvM_pairs).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  intro t ht
  refine frontier_subset_closure (hfacesD i ?_)
  show ‖(Q (_ - a)).fst‖ < R₀ ∧ (Q (_ - a)).snd = _
  rw [hX]
  exact ⟨by simpa using ht, rfl⟩

theorem section5_uh_symthin_graph_disjoint {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R₀ : ℝ} {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (Ωs : Set (EuclideanSpace ℝ (Fin n))) (D : Fin 2 → Set (EuclideanSpace ℝ (Fin n)))
    (hfacesD : ∀ i, section3Graph a Q ε R₀ h i ⊆ frontier (D i)) :
    ∀ i, section3Graph a Q ε R₀ h i ∩ (Ωs \ closure (D 0 ∪ D 1)) = ∅ := by
  intro i
  refine Set.eq_empty_of_forall_notMem fun x hx => hx.2.2 ?_
  refine closure_mono ?_ (frontier_subset_closure (hfacesD i hx.1))
  fin_cases i
  · exact Set.subset_union_left
  · exact Set.subset_union_right

theorem section5_uh_symthin_vbound {n : ℕ} (hn : 2 ≤ n) {σ : ℝ≥0} (hσ : 0 < σ) (hσ_lt : σ < 1)
    {μ R₀ c₁ : ℝ} (hμ : 0 < μ) (hR₀ : 0 < R₀) {M : Fin 2 → ℝ}
    {CA C10 Dm γ : ℝ} {βγ β : ℝ≥0} (hβγ : 0 < βγ) (hβγσ : βγ ≤ σ) (hββγ : β ≤ βγ)
    (hA : section5_uh_symthin_a4s_body n hn R₀ c₁ σ σ M μ hμ hR₀ hσ hσ_lt CA γ βγ)
    (hB10 : section5_uh_symthin_b10_prop n R₀ c₁ (1 + M 0 + M 1) C10)
    (hCA : 0 < CA) (hC10 : 0 < C10) (hDm1 : 1 ≤ Dm)
    {ε : ℝ} (hε : 0 < ε) (hεR4 : ε < R₀ / 4) (hεR2 : ε ≤ R₀ ^ 2 / 16)
    (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (hgeo : section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) (fun i => (h i).val))
    (hnorms : ∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hquadratic : section5_quadratic_gap hR₀ μ hμ σ hσ hσ_lt h)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W))
    (hwsol : section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ (fun i => (h i).val) g w)
    (U Ωs : Set (EuclideanSpace ℝ (Fin n))) (hWU : (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ U)
    (hUΩ : U ⊆ Ωs) (hDm : ∀ x ∈ Ωs, ∀ y ∈ Ωs, ‖x - y‖ ≤ Dm)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv1 : ContDiffOn ℝ 1 v U)
    (hvw : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    {K₀ cg : ℝ} (hK₀ : 0 ≤ K₀) (hcg : 1 ≤ cg) (hv_abs : ∀ x ∈ U, |v x| ≤ K₀)
    (hg0 : ∀ i, g i 0 = 0)
    (hg : ∀ i, section3HolderNorm σ (Metric.ball 0 R₀) (g i) ≤ ENNReal.ofReal (cg * K₀))
    (j : Fin (n - 1))
    (heven : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      (h i).val (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = (h i).val t)
    (hv_odd : ∀ x ∈ U, v (a + Q.symm (WithLp.toLp 2
      ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))),
        (Q (x - a)).snd))) = -v x) :
    section3HolderNorm β (section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4)) v ≤
      ENNReal.ofReal (1 + Dm * (C10 * (CA * cg))) * ENNReal.ofReal K₀ := by
  have hβγ1 : βγ < 1 := lt_of_le_of_lt hβγσ hσ_lt
  have hK : 0 ≤ cg * K₀ := mul_nonneg (zero_le_one.trans hcg) hK₀
  have hbounds := hA ε hε hεR4 hεR2 h hgeo hnorms hquadratic a Q W hb hl hW g w v (cg * K₀) hK hwsol
    (hv1.mono hWU) hvw (fun x hx => (hv_abs x (hWU hx)).trans (le_mul_of_one_le_left hK₀ hcg)) hg0 hg j
    heven (fun x hx => hv_odd x (hWU hx))
  have hGsub : section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2) ⊆
      (W : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hW]
    rintro x ⟨hx0, hx1, hx2, hx3, hx4⟩
    exact ⟨hx0, hx1, hx2, hx3, by linarith⟩
  have hsemi := hB10 βγ hβγ hβγ1 ε (CA * (cg * K₀)) 0 a Q (fun i => (h i).val) v hε
    (mul_nonneg hCA.le hK) hgeo (((hv1.mono hWU).differentiableOn one_ne_zero).mono hGsub)
    (fun x hx => (hbounds x hx).2) (fun x hx => by rw [sub_zero]; exact (hbounds x hx).1)
  have hsemi' : section3HolderSeminorm βγ
      (section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4)) v ≤
        ENNReal.ofReal (C10 * (CA * cg) * K₀) := by
    rw [show C10 * (CA * cg) * K₀ = C10 * (CA * (cg * K₀)) by ring]
    exact hsemi
  have hSS' : section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4) ⊆
      section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4) := fun x hx => ⟨Set.mem_univ _, hx.2⟩
  have hSΩ : section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4) ⊆ Ωs := fun x hx => hUΩ hx.1
  have habs : ∀ x ∈ section3GapSet U a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 4), |v x| ≤ K₀ :=
    fun x hx => hv_abs x hx.1
  exact section5_uh_symthin_final_bound v hββγ hβγ1.le
    (mul_nonneg hC10.le (mul_nonneg hCA.le (zero_le_one.trans hcg))) hK₀ hDm1 hSS' hSΩ hDm habs hsemi'

end PaperFormalization.Internal

end
