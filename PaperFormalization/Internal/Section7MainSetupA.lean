module

public import PaperFormalization.Internal.Section7MainSetupAStatements
public import PaperFormalization.Internal.Section7MainSetupAAux
public import PaperFormalization.Internal.Section5MainSetupAux
public import PaperFormalization.Internal.Section7MainSetupAAff
public import PaperFormalization.Internal.Section7MainSetupAGeo
public import PaperFormalization.Internal.Section7MainSetupALinf

/-! # Theorem 1.2, setup core: composition of the parts

`section7_t7_setup_core_of_parts`: uniform geometry, affine coefficients, Lemma 5.6 part, Lemma 5.5 part, the `L^∞` bound, the normalized-datum Hölder bound ⇒ `t7_setup_core_of_nodes_statement`.
Constants: `β = min β₅.₆ β₅.₅`, `ε₁ = 1/64` (the face estimate), `K = 5 + K_F/(γ − 1) + 2K_F + C₅.₆ + C_G (C₅.₆ L + 1)`
(`K_F/(γ − 1) = 0` at `γ = 1`). Linear part `s = ∇g₀(0) + ∇g₁(0)` at `γ = 1`, `s = 0` otherwise; `V = v − ⟨bT, ·⟩`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_t7_setup_core_of_parts (hGEOU : t7_setupA_geo_of_geometry_statement)
    (hAFFC : t7_setupA_aff_statement) (hL56U : t7_setupA_l56_statement) (hL55U : t7_setupA_l55_statement)
    (hLINF : t7_setupA_linf_statement) (hGNB : t7_setupA_gnew_statement) :
    t7_setup_core_of_nodes_statement := by
  intro hGEO hFACE hL56 hL55 hTI hL7 n hn γ hγ hγ1 k hk
  have hGU := hGEOU hGEO
  have hσ0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hσ1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  -- constants (chosen before the frame, the graphs and ε)
  have h6 := hL56U hL56 hGEO hGU n hn γ hγ hγ1 k hk
  refine h6.elim fun β₆ h6 => ?_
  refine h6.elim fun C₆ h6 => ?_
  have h5 := hL55U hL55 hTI hGEO n hn γ hγ hγ1 k hk
  refine h5.elim fun β₅ h5 => ?_
  refine h5.elim fun L h5 => ?_
  have hF := hFACE hL7 n hn γ hγ1 k β₅ L h5.1 h5.2.1 h5.2.2.1
  refine hF.elim fun KF hF => ?_
  have hgu := hGU n hn (1 / 2) hσ0 hσ1
  refine hgu.elim fun M hgu => ?_
  refine hgu.elim fun c₁ hgu => ?_
  have hG := hGNB (n - 1) γ hγ (1 / 2) M hgu.2.1
  refine hG.elim fun CG hG => ?_
  have hKF := hF.1
  have hKb : 0 ≤ KF / (γ - 1) := div_nonneg hKF (sub_nonneg.2 hγ1)
  have hC₆L : 0 ≤ C₆ * L := mul_nonneg h6.2.2.1.le h5.2.2.1
  have hCG : 0 ≤ CG * (C₆ * L + 1) := mul_nonneg hG.1.le (by linarith)
  refine ⟨min β₆ β₅, 5 + KF / (γ - 1) + 2 * KF + C₆ + CG * (C₆ * L + 1), 1 / 64, lt_min h6.1 h5.1,
    (NNReal.coe_min β₆ β₅).symm ▸ (min_le_left _ _).trans h6.2.1, by linarith [h6.2.2.1], by norm_num, ?_⟩
  intro Q h hQ hh ε hε u hεε₁ hsol v hv hvae
  have hε4 : ε < 1 / 4 := by linarith
  -- inclusion representative and Lemma 5.6
  have hvM := h5.2.2.2 ε u hε4 hsol
  refine hvM.elim fun vM hvM => ?_
  have hvMsup : ∀ i, Section3.section3SupNorm (t7D n hn ε i : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ vM) ≤
      ENNReal.ofReal L := fun i => le_self_add.trans (hvM.2.2.2 i)
  have hP := h6.2.2.2 Q h hQ hh ε hε u hε4 hsol vM L h5.2.2.1 hvM.1 hvM.2.1 hvM.2.2.1 hvMsup
  refine hP.elim fun g hP => ?_
  refine hP.elim fun hg hP => ?_
  have hdat := hP.1
  have hlip := hP.2.1
  refine hP.2.2.elim fun W hW => ?_
  refine hW.elim fun hb hW => ?_
  refine hW.elim fun hl hW => ?_
  refine hW.elim fun w hW => ?_
  -- the face estimate and affine coefficients
  have hfc := hF.2 ε u hεε₁ hsol vM hvM.1 hvM.2.1 hvM.2.2.1 hvM.2.2.2 g hdat
  have haff := hAFFC (n - 1) ε γ hε hγ g hg hfc.1
  -- geometry of `(Q, h)`
  have hgq := hgu.2.2 Q h hQ hh
  refine hgq.elim fun c₂ hgq => ?_
  have hgraph0 : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) 0 :=
    fun i => ⟨(hgq.2.1.1 i).1, (hgq.2.1.1 i).2.1⟩
  have hGq := ((hGEO n hn).2.2.2.2.2.2.2.2.2 (1 / 2) hσ0 hσ1 (1 / 2) (by norm_num) (by norm_num)).2.2 Q h hQ hh
  refine hGq.elim fun M' hGq => ?_
  refine hGq.elim fun c₁' hGq => ?_
  refine hGq.elim fun c₂' hGq => ?_
  have hWU : (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ t7U n hn ε := by
    rw [hW.1]; exact (hGq.2.2.2.2.2.2.2.2 ε hε hε4).2
  -- the coefficient `bT` and the linear part `s`
  have hbT : ‖(section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.1‖ ≤ KF / (γ - 1) := by
    by_cases h1 : γ = 1
    · rw [haff.2.2.1 h1, norm_zero]; exact hKb
    · rw [haff.2.2.2.1 h1]
      exact section7_setupA_bT_norm hγ1 _ _ ((section7_setupA_norm_gradient _ _).trans_le (hfc.2.2.1 0 (hg 0)))
        ((section7_setupA_norm_gradient _ _).trans_le (hfc.2.2.1 1 (hg 1)))
  have hsex : ∃ s : EuclideanSpace ℝ (Fin (n - 1)),
      (γ = 1 → s = gradient (g 0) 0 + gradient (g 1) 0) ∧ (γ ≠ 1 → s = 0) := by
    by_cases h1 : γ = 1
    · exact ⟨_, fun _ => rfl, fun h' => absurd h1 h'⟩
    · exact ⟨0, fun h' => absurd h' h1, fun _ => rfl⟩
  refine hsex.elim fun s hs => ?_
  have hsK : ‖s‖ ≤ 2 * KF := by
    by_cases h1 : γ = 1
    · rw [hs.1 h1]
      refine (norm_add_le _ _).trans ?_
      rw [section7_setupA_norm_gradient, section7_setupA_norm_gradient]
      linarith [hfc.2.2.1 0 (hg 0), hfc.2.2.1 1 (hg 1)]
    · rw [hs.2 h1, norm_zero]; linarith
  have hcd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) =>
      inner ℝ (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.1 (Q x).fst) := by
    have := section5_setup_affine_contDiff 0 Q 0 (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.1 0
    simpa using this
  refine ⟨W, hb, hl, w, t7aGNew ε 1 γ hε one_pos hγ g hg (fun i => (h i).val),
    fun x => v x - inner ℝ (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.1 (Q x).fst,
    (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.1, s, hW.1, hW.2.1,
    (hv.mono hWU).sub hcd.contDiffOn, ?_, ?_, fun x _ => (sub_add_cancel _ _).symm, ?_, ?_,
    haff.2.2.2.2 (fun i => (h i).val) hgraph0, ?_, ?_, ?_, ?_⟩
  · -- `V = w` a.e. on `W`
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWU hvae, hW.2.2.1] with x h1 h2
    rw [h2, ← h1, haff.1, haff.2.1]
    ring
  · -- `|V| ≤ K` on `W`
    intro x hx
    have hxU := hWU hx
    rw [hW.1] at hx
    have ht : ‖(Q x).fst‖ ≤ 1 := by
      have := hx.2.1
      rw [sub_zero] at this
      linarith
    have := section7_setupA_V_bound _ _ (hLINF n hn γ k ε u hsol v hv.continuousOn hvae x hxU) hbT ht
    linarith [hG.1, hCG]
  · linarith [hbT, h6.2.2.1]
  · linarith [hsK, hKb, h6.2.2.1]
  · -- `gNew` Hölder bound 
    intro i
    refine (hG.2 ε (C₆ * L) hε hC₆L h g hg hgraph0 hgq.2.2 hfc.1 hlip i).trans
      (ENNReal.ofReal_le_ofReal ?_)
    linarith [hKb, hKF, h6.2.2.1]
  · -- the package
    refine hW.2.2.2 s (min β₆ β₅) _ (min_le_left _ _) (by linarith [hKb, hKF, hCG]) hs.2 ?_
    intro h1 t ht
    rw [hs.1 h1]
    have htn : ‖t‖ ≤ 1 := by rw [mem_ball_zero_iff] at ht; linarith
    refine (section7_setupA_resonance_bound g h1 hKF (min_le_right β₆ β₅) t htn
      (fun i => hfc.2.2.2 i (hg i) t ht)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hKb, h6.2.2.1, hCG]) (by positivity)
  · -- `γ = 1`
    intro h1
    refine ⟨haff.2.2.1 h1, ?_⟩
    rw [hs.1 h1, section7_setupA_s_coord, Fin.sum_univ_two]
    have e0 := hfc.2.1 0 (hg 0)
    have e1 := hfc.2.1 1 (hg 1)
    rw [h1, mul_one] at e0 e1
    linarith
  · -- `γ > 1`
    intro h1
    refine ⟨hs.2 h1.ne', ?_⟩
    rw [haff.2.2.2.1 h1.ne']
    have p0 : 0 < 1 / (1 + k 0 * γ) := by have := hk 0; positivity
    have p1 : 0 < 1 / (1 + k 1 * γ) := by have := hk 1; positivity
    refine section7_setupA_bT_coord_nonpos h1 _ _ _ ?_ ?_
    · rw [section7_setupA_gradient_apply]; linarith [hfc.2.1 0 (hg 0)]
    · rw [section7_setupA_gradient_apply]; linarith [hfc.2.1 1 (hg 1)]

/-- The setup core with the uniform geometry, the affine coefficients and the `L^∞` bound already proved: the remaining inputs are the Lemma 5.6 part, the Lemma 5.5 part and the Hölder bound of the normalized datum. -/
theorem section7_t7_setup_core_of_remaining_parts (hL56U : t7_setupA_l56_statement)
    (hL55U : t7_setupA_l55_statement) (hGNB : t7_setupA_gnew_statement) :
    t7_setup_core_of_nodes_statement :=
  section7_t7_setup_core_of_parts section7_t7_setupA_geo section7_t7_setupA_aff hL56U hL55U
    section7_t7_setupA_linf hGNB

end PaperFormalization.Internal

end
