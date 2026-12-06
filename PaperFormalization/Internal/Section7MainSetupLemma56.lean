module

public import PaperFormalization.Internal.Section7MainSetupAStatements
public import PaperFormalization.Internal.Section7MainSetupLemma56Aux
public import PaperFormalization.Internal.Section7MainSetupALinf
public import PaperFormalization.Internal.Section5MainDatum

/-! # Theorem 1.2, setup core: the Lemma 5.6 part

`section7_t7_setupA_l56 : t7_setupA_l56_statement`. Lemma 5.6 at `σ = 1/2`, `μ = 1`, `R₀ = 1/2`, `a = 0`,
`B = t7B`, `Ω = t7Ω`, `k₀ = min kᵢ`, `M, c₁` from uniform geometry, `Aφ = (sup_{∂B₅} |x₁|).toReal` (finite, `≤ 5`), datum
`f = x₁` (`C^{1,1}` on `O = univ`); all geometry from the unit-configuration geometry; `t7Sol` unpacked. the face-datum identification
(`section5_inclusion_face_datum`) and the frame link turn the trace identity into `gᵢ = vM ∘ faceᵢ` with Lipschitz
constant `(1 + M₀ + M₁) L ≤ C L`, `C := max C₅.₆ (1 + M₀ + M₁)`. Package: the Lemma 5.6 tail at `μ = 1`; the
`G̃₂` clause off resonance from `|G̃₂| ≤ C₅.₆ ‖t‖^{1+β}` (`‖t‖ < 1/2`, `β' ≤ β`, `C₅.₆ ≤ C'`), at resonance from
the identity `G̃₂ = −γ⁻¹ Σ (gᵢ(t) − gᵢ(0))` and the hypothesis on `s`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_t7_setupA_l56 : t7_setupA_l56_statement := by
  intro hL56 hGEO hGU n hn γ hγ hγ1 k hk
  have hσ0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hσ1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hR1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hG := hGEO n hn
  have hΩb := hG.2.1
  have hΩc := hG.2.2.1
  have hΩc11 := hG.2.2.2.1
  have hΩl := hG.2.2.2.2.1
  have hBb := hG.2.2.2.2.2.1
  have hBc := hG.2.2.2.2.2.2.1
  have hcontact := hG.2.2.2.2.2.2.2.1
  have hεgeo := hG.2.2.2.2.2.2.2.2.1
  have hσg := hG.2.2.2.2.2.2.2.2.2 (1 / 2) hσ0 hσ1 (1 / 2) hR hR1
  have hgu := hGU n hn (1 / 2) hσ0 hσ1
  refine hgu.elim fun M hgu => ?_
  refine hgu.elim fun c₁ hgu => ?_
  have hk₀ : 0 < min (k 0) (k 1) := lt_min (hk 0) (hk 1)
  have hL := hL56 n hn (1 / 2) hσ0 hσ1 1 (1 / 2) (min (k 0) (k 1)) c₁ one_pos hR hk₀ hgu.1 M hgu.2.1
    (t7B n hn) hBb hBc hσg.1 (t7Ω n) hΩb hΩc hΩc11 hΩl γ hγ
  refine hL.elim fun β hL => ?_
  have hL2 := hL.2.2 (Section3.section3SupNorm (frontier (t7Ω n : Set (EuclideanSpace ℝ (Fin n))))
    (fun x => x (t7i1 n hn))).toReal ENNReal.toReal_nonneg
  refine hL2.elim fun C₆ hL2 => ?_
  have hM0 : 0 ≤ 1 + M 0 + M 1 := add_nonneg (add_nonneg zero_le_one (hgu.2.1 0)) (hgu.2.1 1)
  have hC₆C : C₆ ≤ max C₆ (1 + M 0 + M 1) := le_max_left _ _
  have hMC : 1 + M 0 + M 1 ≤ max C₆ (1 + M 0 + M 1) := le_max_right _ _
  have hβ1 : (β : ℝ) ≤ 1 := by
    have h1 : β ≤ 1 := hL.2.1.trans hσ1.le
    exact_mod_cast h1
  refine ⟨β, max C₆ (1 + M 0 + M 1), hL.1, hβ1, lt_max_of_lt_left hL2.1, ?_⟩
  intro Q h hQ hh ε hε u hε4 hsol vM L hL0 hvMc hvMae hvMC1 hvMsup
  -- unpack `t7Sol`
  refine hsol.elim fun hγ' hsol => ?_
  refine hsol.elim fun hk' hsol => ?_
  refine hsol.elim fun hε' hsol => ?_
  refine hsol.elim fun hΩb' hsol => ?_
  refine hsol.elim fun hΩl' hsol => ?_
  refine hsol.elim fun hDl hsol => ?_
  refine hsol.elim fun hDi hsol => ?_
  refine hsol.elim fun hcl hsol => ?_
  refine hsol.elim fun hgv hsol => ?_
  refine hsol.elim fun φ hsol => ?_
  -- geometry for `(Q, h)` and `ε`
  have hgc := hgu.2.2 Q h hQ hh
  refine hgc.elim fun c₂ hgc => ?_
  have hgq := hσg.2.2 Q h hQ hh
  refine hgq.elim fun M' hgq => ?_
  refine hgq.elim fun c₁' hgq => ?_
  refine hgq.elim fun c₂' hgq => ?_
  have hquad := hgq.2.2.2.2.2.1
  have hfaces := hgq.2.2.2.2.2.2.1
  have hlink := hgq.2.2.2.2.2.2.2.1
  have hεQ := hgq.2.2.2.2.2.2.2.2 ε hε hε4
  have hεg := hεgeo ε hε hε4
  have hAφ : Section3.section3SupNorm (frontier (t7Ω n : Set (EuclideanSpace ℝ (Fin n))))
      (fun x => x (t7i1 n hn)) = ENNReal.ofReal (Section3.section3SupNorm
        (frontier (t7Ω n : Set (EuclideanSpace ℝ (Fin n)))) (fun x => x (t7i1 n hn))).toReal :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (section7_setupA_supNorm_x1_le n hn))).symm
  -- Lemma 5.6
  have hP := hL2.2 Q h c₂ hgc.1 hgc.2.1 hgc.2.2 hquad hcontact hfaces ε hε 0 (t7D n hn ε) hεQ.1 hDl hDi hcl
    hεg.2.2.2.1 hgv hεQ.2 k hk (section7_setupL56_min_le k) φ (fun x => x (t7i1 n hn)) hsol.1.symm
    (section7_setupL56_coord_c11 n (t7i1 n hn) _) u hsol.2 hAφ
  refine hP.elim fun g hP => ?_
  refine hP.elim fun hg hP => ?_
  have hgC := hP.1
  have hgtr := hP.2.1
  have hrest := hP.2.2
  refine hrest.elim fun W hW => ?_
  refine hW.elim fun hb hW => ?_
  refine hW.elim fun hl hW => ?_
  have hWeq := hW.1
  refine hW.2.elim fun w hw => ?_
  -- the face-datum identification
  have hdat := section5_inclusion_face_datum n hn (1 / 2) hσ0 hσ1 (1 / 2) c₁ hR hgu.1 M hgu.2.1 (t7B n hn) hBb
    hσg.1 (t7Ω n) hΩb hΩl Q h c₂ hgc.1 hgc.2.1 hgc.2.2 hfaces ε hε 0 (t7D n hn ε) hεQ.1 hDl hDi hcl hgv
    hεQ.2 u vM L hL0 hvMae hvMc hvMC1 hvMsup g (fun i => (hgC i).1.continuousOn) hgtr
  refine ⟨g, hg, section7_setupL56_face Q h ε vM g hlink hh hdat.1, fun i t ht t' ht' => (hdat.2 i t ht t' ht').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hL0) (norm_nonneg _)),
    W, hb, hl, w, hWeq, hw.2.1, ?_, ?_⟩
  · filter_upwards [hw.1] with x hx
    rw [sub_zero] at hx
    exact hx
  intro s β' C' hβ' hC' hs hres
  have hpk := hw.2.2
  refine hpk.elim fun Y hpk => ?_
  refine hpk.2.elim fun DV hpk' => ?_
  refine hpk'.2.2.2.elim fun vbar hpk'' => ?_
  refine hpk''.elim fun F hpk'' => ?_
  refine hpk''.elim fun G₁ hpk'' => ?_
  refine hpk''.elim fun G₂ hpk'' => ?_
  refine hpk''.elim fun Gt₁ hpk'' => ?_
  refine hpk''.elim fun Gt₂ hpk'' => ?_
  refine ⟨Y, hpk.1, DV, hpk'.1, hpk'.2.1, hpk'.2.2.1, vbar, F, Gt₁, Gt₂, hpk''.1, hpk''.2.2.2.1,
    hpk''.2.2.2.2.1, hpk''.2.2.2.2.2.1, ?_⟩
  have hCC' : C₆ ≤ C' := hC₆C.trans hC'
  filter_upwards [hpk''.2.2.2.2.2.2, ae_restrict_mem (measurableSet_ball :
    MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2)))] with t ht htb
  refine ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCC') _),
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCC') _), ?_⟩
  by_cases hγ1' : γ = 1
  · rw [ht.2.2.2.2.2.2.2.2.2.2.1 (by rw [one_mul]; exact hγ1')]
    exact hres hγ1' t htb
  · rw [hs hγ1', inner_zero_left, mul_zero, add_zero]
    have htn : ‖t‖ ≤ 1 := by
      have h1 := mem_ball_zero_iff.1 htb
      linarith
    exact section7_setupL56_pow_mono (norm_nonneg t) htn hβ' hL2.1.le hCC'
      (ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [one_mul]; exact hγ1'))

end PaperFormalization.Internal

end
