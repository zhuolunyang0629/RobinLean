module

public import PaperFormalization.Internal.Section7MainSetup7Eps
public import PaperFormalization.Internal.Section5UHThinGeneralStart
public import PaperFormalization.Internal.Section5UHVertical

/-! # Theorem 1.2, setup step

`section7_t7_setup_of_core: t7_setup_of_core_statement`. Constants (all before `ε`): `β, K, ε₁` from the setup core;
the frame `Q` and the graphs `h = ±h(|t|)` on `ball 0 (1/2)` (the unit-configuration geometry, `σ = 1/2`) with `M, c₁, c₂`; `K_g` from
Theorem 3.1 (`section5_tg_grad_start`, `θ = 1/2`, `R = 1/2`), `C_v` from GT 8.11 (`section5_vertical_derivative_bound`);
`R = 3/16 = 3R₀/8`, `ε₁' = min ε₁ (1/64)`, `C = 1 + K + K (C_v K + (1 + M₀ + 2M₁) K_g K + K_g K + 1)`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff BigOperators
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The setup step: the unit-configuration geometry, the setup core and the pointwise sign bound ⇒ the Step-1 output on `ball 0 (3/16)`. -/
theorem section7_t7_setup_of_core : t7_setup_of_core_statement := by
  intro hGEO hCORE hSIGN hL56 hL55 hTI hS3 hGT811 hL7 n hn γ hγ hγ1 k hk
  have hcore := hCORE hL56 hL55 hTI hL7 n hn γ hγ hγ1 k hk
  refine hcore.elim fun β hcore => ?_
  refine hcore.elim fun K hcore => ?_
  refine hcore.elim fun ε₁ hcore => ?_
  have hσ0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hσ1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hG := hGEO n hn
  have hGG := hG.2.2.2.2.2.2.2.2.2 (1 / 2) hσ0 hσ1 (1 / 2) (by norm_num) (by norm_num)
  refine hG.1.elim fun Q hQ => ?_
  refine hGG.2.1.elim fun h hh => ?_
  have hgq := hGG.2.2 Q h hQ hh
  refine hgq.elim fun M hgq => ?_
  refine hgq.elim fun c₁ hgq => ?_
  refine hgq.elim fun c₂ hgq => ?_
  have hc₁ := hgq.1
  have hc₂ := hgq.2.1
  have hM := hgq.2.2.1
  have hgeom := hgq.2.2.2.1
  have hnorm := hgq.2.2.2.2.1
  have hlift := hgq.2.2.2.2.2.2.2.1
  have hεgeo := hgq.2.2.2.2.2.2.2.2
  have hTG := section5_tg_grad_start hS3 n hn γ (1 / 2) c₁ c₂ (1 / 2) (by norm_num) hγ hc₁ hc₂
    hσ0 hσ1
  refine hTG.elim fun Kg hTG => ?_
  refine (hTG.2 γ le_rfl).elim fun C₂ hTG2 => ?_
  have hVD := section5_vertical_derivative_bound hS3 hGT811 n hn (1 / 2) hσ0 hσ1 γ (1 / 2) c₁ c₂ hγ
    (by norm_num) hc₁ hc₂
  refine hVD.elim fun Cv hVD => ?_
  have hCp := section7_setup7_C_pos hcore.2.2.1 hTG.1 hVD.1
    (by linarith [hM 0, hM 1] : (0 : ℝ) ≤ 1 + M 0 + 2 * M 1)
  refine ⟨3 / 16, 1 + K + K * (Cv * K + (1 + M 0 + 2 * M 1) * Kg * K + Kg * K + 1), (β : ℝ),
    min ε₁ (1 / 64), by norm_num, by norm_num, hCp.1, NNReal.coe_pos.2 hcore.1, hcore.2.1,
    lt_min hcore.2.2.2.1 (by norm_num), ?_⟩
  intro ε hε u hεε₁ hsol v hv hvae
  have hε64 : ε < 1 / 64 := lt_of_lt_of_le hεε₁ (min_le_right _ _)
  have hcε := hcore.2.2.2.2 Q h hQ hh ε hε u (lt_of_lt_of_le hεε₁ (min_le_left _ _)) hsol v hv hvae
  obtain ⟨W, hb, hl, w, gN, Vc, bT, s, hW, hrob, hVc, hVcw, hVcK, hvV, hbT, hs, hg0, hgN, hpkg,
    hc1, hc2⟩ := hcε
  have hgr := (hTG2.2 ε hε (by linarith) (by linarith) 0 Q _ hgeom W hb hl hW gN w Vc K
    hcore.2.2.1 hrob hVc hVcw hVcK hg0 hgN).1
  have hvd := hVD.2 γ le_rfl ε hε (by linarith) (by linarith) 0 Q _ hgeom W hb hl hW gN w Vc K
    hcore.2.2.1 hrob hVc hVcw hVcK hg0 hgN
  exact section7_setup7_eps hn hγ hγ1 k hL7 hSIGN Q h hQ hh M hM c₁ c₂ hc₁ hc₂ hgeom hnorm hlift
    β hcore.1 hcore.2.1 K Kg Cv _ hcore.2.2.1 hTG.1 hVD.1 rfl ε hε hε64
    (hεgeo ε hε (by linarith)).2 u hsol v hv hvae W w Vc bT s hW hVc hVcw hVcK hvV hbT hs hpkg
    hc1 hc2 hgr hvd

end PaperFormalization.Internal

end
