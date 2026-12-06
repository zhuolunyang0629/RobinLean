module

public import PaperFormalization.Internal.Section8SetupForcingAux

/-! # Section 8 thin-regime setup: scalar estimates for the datum forcing

The two pointwise bounds of the datum forcing after the algebraic reduction, with every factor abstracted to a
real number: `section8_af_noncrit_bound` (off resonance, after the cancellation of the linear part) and
`section8_af_crit_bound` (at resonance, `b′ = 0`). -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

theorem section8_af_noncrit_bound {nt R β σ g1 Λa Kd Bn Bb Aq M0 M1 BX bn
    iP0 iP1 iQ0 iQ1 a0 a1 T0 T1 bt δ0 δ1 E0 E1 h0v h1v r s0 s1 X0 X1 : ℝ}
    (hnt : 0 ≤ nt) (hntR : nt ≤ R) (hβ : 0 ≤ β) (hβσ : β ≤ σ) (hσ1 : σ ≤ 1)
    (hg1 : 0 ≤ g1) (hΛa : 0 ≤ Λa) (hKd : 0 ≤ Kd) (hBn : 0 ≤ Bn) (hBb : 0 ≤ Bb) (hAq : 0 ≤ Aq)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hBX : 0 ≤ BX)
    (hbn : |bn| ≤ Bn)
    (hiP0 : |iP0| ≤ g1) (hiP1 : |iP1| ≤ g1) (hiQ0 : |iQ0| ≤ g1) (hiQ1 : |iQ1| ≤ g1)
    (hd0 : |iQ0 - iP0| ≤ g1 * g1 * (Λa * nt)) (hd1 : |iQ1 - iP1| ≤ g1 * g1 * (Λa * nt))
    (ha0 : |a0| ≤ Kd * (1 + R ^ β) * nt) (ha1 : |a1| ≤ Kd * (1 + R ^ β) * nt)
    (hT0 : |T0| ≤ Kd * nt ^ (1 + β)) (hT1 : |T1| ≤ Kd * nt ^ (1 + β))
    (hbt : |bt| ≤ Bb * nt)
    (hδ0 : |δ0| ≤ Λa * nt) (hδ1 : |δ1| ≤ Λa * nt) (hE0 : |E0| ≤ Λa * nt ^ 2) (hE1 : |E1| ≤ Λa * nt ^ 2)
    (hh0 : |h0v| ≤ M0 * nt ^ 2) (hh1 : |h1v| ≤ M1 * nt ^ 2)
    (hr : |r| ≤ Bb * (Aq * nt ^ (1 + σ)))
    (hs0 : |s0 - 1| ≤ M0 ^ 2 / 2 * nt ^ 2) (hs1 : |s1 - 1| ≤ M1 ^ 2 / 2 * nt ^ 2)
    (hX0 : |X0| ≤ BX) (hX1 : |X1| ≤ BX) :
    |iP0 * T0 + iP1 * T1 + (iQ0 - iP0) * (a0 - bt) + (iQ1 - iP1) * (a1 - bt) -
        bn * ((iQ0 * δ0 - iP0 * (δ0 - E0)) - (iQ1 * δ1 - iP1 * (δ1 - E1))) -
        bn * (iQ0 * h0v + iQ1 * h1v) + r + (iQ0 * (s0 - 1) * X0 + iQ1 * (s1 - 1) * X1)| ≤
      (2 * g1 * Kd + (2 * (g1 * g1 * Λa * (Kd * (1 + R ^ β) + Bb)) +
        2 * (Bn * (g1 * g1 * Λa * Λa + g1 * Λa)) + Bn * g1 * (M0 + M1) +
        g1 * (M0 ^ 2 + M1 ^ 2) / 2 * BX) * R ^ (1 - β) + Bb * Aq * R ^ (σ - β)) * nt ^ (1 + β) := by
  have hq : 0 ≤ nt ^ (1 + β) := Real.rpow_nonneg hnt _
  have hR : 0 ≤ R := hnt.trans hntR
  have hP2 : nt ^ 2 ≤ R ^ (1 - β) * nt ^ (1 + β) := by
    have := section5_af_pow_le (P := nt) (R := R) (a := 1 + β) (b := 2) hnt hntR (by linarith)
      (by linarith)
    rw [Real.rpow_two, show (2 : ℝ) - (1 + β) = 1 - β by ring] at this
    exact this
  have hP3 : nt ^ (1 + σ) ≤ R ^ (σ - β) * nt ^ (1 + β) := by
    have := section5_af_pow_le (P := nt) (R := R) (a := 1 + β) (b := 1 + σ) hnt hntR
      (by linarith) (by linarith)
    rwa [show (1 + σ) - (1 + β) = σ - β by ring] at this
  have hr1 : 0 ≤ R ^ (1 - β) := Real.rpow_nonneg hR _
  have hr2 : 0 ≤ R ^ (σ - β) := Real.rpow_nonneg hR _
  have hRb : 0 ≤ R ^ β := Real.rpow_nonneg hR _
  -- the nine terms
  have t1 := section8_abs_mul_le hiP0 hT0
  have t2 := section8_abs_mul_le hiP1 hT1
  have hab0 : |a0 - bt| ≤ (Kd * (1 + R ^ β) + Bb) * nt :=
    (abs_sub _ _).trans (by linarith only [ha0, hbt])
  have hab1 : |a1 - bt| ≤ (Kd * (1 + R ^ β) + Bb) * nt :=
    (abs_sub _ _).trans (by linarith only [ha1, hbt])
  have t3 := section8_abs_mul_le hd0 hab0
  have t4 := section8_abs_mul_le hd1 hab1
  have hρ : ∀ {iQ iP δ E : ℝ}, |iQ - iP| ≤ g1 * g1 * (Λa * nt) → |iP| ≤ g1 → |δ| ≤ Λa * nt →
      |E| ≤ Λa * nt ^ 2 → |iQ * δ - iP * (δ - E)| ≤ (g1 * g1 * Λa * Λa + g1 * Λa) * nt ^ 2 := by
    intro iQ iP δ E h1 h2 h3 h4
    have e : iQ * δ - iP * (δ - E) = (iQ - iP) * δ + iP * E := by ring
    rw [e]
    have h5 := (abs_add_le _ _).trans (add_le_add (section8_abs_mul_le h1 h3) (section8_abs_mul_le h2 h4))
    have e2 : g1 * g1 * (Λa * nt) * (Λa * nt) + g1 * (Λa * nt ^ 2) =
        (g1 * g1 * Λa * Λa + g1 * Λa) * nt ^ 2 := by ring
    linarith only [h5, e2]
  have hρ01 : |(iQ0 * δ0 - iP0 * (δ0 - E0)) - (iQ1 * δ1 - iP1 * (δ1 - E1))| ≤
      2 * ((g1 * g1 * Λa * Λa + g1 * Λa) * nt ^ 2) :=
    (abs_sub _ _).trans (by linarith only [hρ hd0 hiP0 hδ0 hE0, hρ hd1 hiP1 hδ1 hE1])
  have t5 := section8_abs_mul_le hbn hρ01
  have hhh : |iQ0 * h0v + iQ1 * h1v| ≤ g1 * (M0 + M1) * nt ^ 2 :=
    (abs_add_le _ _).trans (by
      have k0 := section8_abs_mul_le hiQ0 hh0
      have k1 := section8_abs_mul_le hiQ1 hh1
      have e : g1 * (M0 * nt ^ 2) + g1 * (M1 * nt ^ 2) = g1 * (M0 + M1) * nt ^ 2 := by ring
      linarith only [k0, k1, e])
  have t6 := section8_abs_mul_le hbn hhh
  have t8 := section8_abs_mul_le (section8_abs_mul_le hiQ0 hs0) hX0
  have t9 := section8_abs_mul_le (section8_abs_mul_le hiQ1 hs1) hX1
  -- powers of `nt`
  have c1 : (g1 * g1 * (Λa * nt)) * ((Kd * (1 + R ^ β) + Bb) * nt) ≤
      g1 * g1 * Λa * (Kd * (1 + R ^ β) + Bb) * (R ^ (1 - β) * nt ^ (1 + β)) := by
    have e : (g1 * g1 * (Λa * nt)) * ((Kd * (1 + R ^ β) + Bb) * nt) =
        g1 * g1 * Λa * (Kd * (1 + R ^ β) + Bb) * nt ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hP2 (by positivity)
  have c5 : Bn * (2 * ((g1 * g1 * Λa * Λa + g1 * Λa) * nt ^ 2)) ≤
      2 * (Bn * (g1 * g1 * Λa * Λa + g1 * Λa)) * (R ^ (1 - β) * nt ^ (1 + β)) := by
    have e : Bn * (2 * ((g1 * g1 * Λa * Λa + g1 * Λa) * nt ^ 2)) =
        2 * (Bn * (g1 * g1 * Λa * Λa + g1 * Λa)) * nt ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hP2 (by positivity)
  have c6 : Bn * (g1 * (M0 + M1) * nt ^ 2) ≤ Bn * g1 * (M0 + M1) * (R ^ (1 - β) * nt ^ (1 + β)) := by
    have e : Bn * (g1 * (M0 + M1) * nt ^ 2) = Bn * g1 * (M0 + M1) * nt ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hP2 (by positivity)
  have c7 : Bb * (Aq * nt ^ (1 + σ)) ≤ Bb * Aq * (R ^ (σ - β) * nt ^ (1 + β)) := by
    have e : Bb * (Aq * nt ^ (1 + σ)) = Bb * Aq * nt ^ (1 + σ) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hP3 (by positivity)
  have c89 : g1 * (M0 ^ 2 / 2 * nt ^ 2) * BX + g1 * (M1 ^ 2 / 2 * nt ^ 2) * BX ≤
      g1 * (M0 ^ 2 + M1 ^ 2) / 2 * BX * (R ^ (1 - β) * nt ^ (1 + β)) := by
    have e : g1 * (M0 ^ 2 / 2 * nt ^ 2) * BX + g1 * (M1 ^ 2 / 2 * nt ^ 2) * BX =
        g1 * (M0 ^ 2 + M1 ^ 2) / 2 * BX * nt ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hP2 (by positivity)
  have hRHS : (2 * g1 * Kd + (2 * (g1 * g1 * Λa * (Kd * (1 + R ^ β) + Bb)) +
        2 * (Bn * (g1 * g1 * Λa * Λa + g1 * Λa)) + Bn * g1 * (M0 + M1) +
        g1 * (M0 ^ 2 + M1 ^ 2) / 2 * BX) * R ^ (1 - β) + Bb * Aq * R ^ (σ - β)) * nt ^ (1 + β) =
      g1 * (Kd * nt ^ (1 + β)) + g1 * (Kd * nt ^ (1 + β)) +
      2 * (g1 * g1 * Λa * (Kd * (1 + R ^ β) + Bb) * (R ^ (1 - β) * nt ^ (1 + β))) +
      2 * (Bn * (g1 * g1 * Λa * Λa + g1 * Λa)) * (R ^ (1 - β) * nt ^ (1 + β)) +
      Bn * g1 * (M0 + M1) * (R ^ (1 - β) * nt ^ (1 + β)) +
      Bb * Aq * (R ^ (σ - β) * nt ^ (1 + β)) +
      g1 * (M0 ^ 2 + M1 ^ 2) / 2 * BX * (R ^ (1 - β) * nt ^ (1 + β)) := by ring
  rw [hRHS]
  have a1 := abs_le.1 t1
  have a2 := abs_le.1 t2
  have a3 := abs_le.1 t3
  have a4 := abs_le.1 t4
  have a5 := abs_le.1 t5
  have a6 := abs_le.1 t6
  have a7 := abs_le.1 hr
  have a8 := abs_le.1 t8
  have a9 := abs_le.1 t9
  rw [abs_le]
  constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2,
    a7.1, a7.2, a8.1, a8.2, a9.1, a9.2, c1, c5, c6, c7, c89]

theorem section8_af_crit_bound {nt R β g1 Λa K k0 k1 Mx S bn iQ0 iQ1 s0 s1 a0 a1 P0 P1 δ0 δ1 h0v h1v : ℝ}
    (hnt : 0 ≤ nt) (hg1 : 0 ≤ g1) (hΛa : 0 ≤ Λa) (hK : 0 ≤ K) (hk0 : 0 < k0) (hk1 : 0 < k1)
    (hMx : 0 ≤ Mx) (hS : 0 ≤ S) (hRb : 0 ≤ R ^ β) (hR : 0 ≤ R)
    (hiQ0 : |iQ0| ≤ g1) (hiQ1 : |iQ1| ≤ g1) (hs0 : |s0| ≤ S) (hs1 : |s1| ≤ S)
    (hs0' : |s0 - 1| ≤ Mx ^ 2 / 2 * R * nt) (hs1' : |s1 - 1| ≤ Mx ^ 2 / 2 * R * nt)
    (ha0 : |a0| ≤ K / k0 * (1 + R ^ β) * nt) (ha1 : |a1| ≤ K / k1 * (1 + R ^ β) * nt)
    (hP0 : |P0| ≤ Λa) (hP1 : |P1| ≤ Λa) (hδ0 : |δ0| ≤ Λa * nt) (hδ1 : |δ1| ≤ Λa * nt)
    (hh0 : |h0v| ≤ Mx * R * nt) (hh1 : |h1v| ≤ Mx * R * nt) :
    |iQ0 * s0 * a0 + iQ1 * s1 * a1 + bn * (iQ0 * ((s0 - 1) * P0 - δ0)) -
        bn * (iQ1 * ((s1 - 1) * P1 - δ1)) - bn * (iQ0 * s0 * h0v + iQ1 * s1 * h1v)| ≤
      (g1 * S * K * (1 + R ^ β) + 2 * (g1 * (Mx ^ 2 / 2 * R * Λa + Λa)) + 2 * (g1 * S * (Mx * R))) *
        (1 / k0 + 1 / k1 + |bn|) * nt := by
  have u1 := section8_abs_mul_le (section8_abs_mul_le hiQ0 hs0) ha0
  have u2 := section8_abs_mul_le (section8_abs_mul_le hiQ1 hs1) ha1
  have hw : ∀ {iQ s P δ : ℝ}, |iQ| ≤ g1 → |s - 1| ≤ Mx ^ 2 / 2 * R * nt → |P| ≤ Λa → |δ| ≤ Λa * nt →
      |iQ * ((s - 1) * P - δ)| ≤ g1 * (Mx ^ 2 / 2 * R * Λa + Λa) * nt := by
    intro iQ s P δ h1 h2 h3 h4
    have h5 : |(s - 1) * P - δ| ≤ (Mx ^ 2 / 2 * R * Λa + Λa) * nt := by
      have := section8_abs_mul_le h2 h3
      have e : Mx ^ 2 / 2 * R * nt * Λa + Λa * nt = (Mx ^ 2 / 2 * R * Λa + Λa) * nt := by ring
      exact (abs_sub _ _).trans (by linarith)
    have := section8_abs_mul_le h1 h5
    linarith
  have u3 := section8_abs_mul_le (le_refl |bn|) (hw hiQ0 hs0' hP0 hδ0)
  have u4 := section8_abs_mul_le (le_refl |bn|) (hw hiQ1 hs1' hP1 hδ1)
  have hv : |iQ0 * s0 * h0v + iQ1 * s1 * h1v| ≤ 2 * (g1 * S * (Mx * R)) * nt := by
    have v0 := section8_abs_mul_le (section8_abs_mul_le hiQ0 hs0) hh0
    have v1 := section8_abs_mul_le (section8_abs_mul_le hiQ1 hs1) hh1
    have e : g1 * S * (Mx * R * nt) + g1 * S * (Mx * R * nt) = 2 * (g1 * S * (Mx * R)) * nt := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have u5 := section8_abs_mul_le (le_refl |bn|) hv
  have hb0 : 0 ≤ |bn| := abs_nonneg _
  have hkk : 0 ≤ 1 / k0 + 1 / k1 := by positivity
  have p1 : 0 ≤ (2 * (g1 * (Mx ^ 2 / 2 * R * Λa + Λa)) + 2 * (g1 * S * (Mx * R))) * (1 / k0 + 1 / k1) * nt := by
    positivity
  have p2 : 0 ≤ g1 * S * K * (1 + R ^ β) * |bn| * nt := by positivity
  have e1 : g1 * S * (K / k0 * (1 + R ^ β) * nt) + g1 * S * (K / k1 * (1 + R ^ β) * nt) =
      g1 * S * K * (1 + R ^ β) * (1 / k0 + 1 / k1) * nt := by ring
  have hRHS : (g1 * S * K * (1 + R ^ β) + 2 * (g1 * (Mx ^ 2 / 2 * R * Λa + Λa)) + 2 * (g1 * S * (Mx * R))) *
        (1 / k0 + 1 / k1 + |bn|) * nt =
      g1 * S * K * (1 + R ^ β) * (1 / k0 + 1 / k1) * nt +
      |bn| * (g1 * (Mx ^ 2 / 2 * R * Λa + Λa) * nt) + |bn| * (g1 * (Mx ^ 2 / 2 * R * Λa + Λa) * nt) +
      |bn| * (2 * (g1 * S * (Mx * R)) * nt) +
      (2 * (g1 * (Mx ^ 2 / 2 * R * Λa + Λa)) + 2 * (g1 * S * (Mx * R))) * (1 / k0 + 1 / k1) * nt +
      g1 * S * K * (1 + R ^ β) * |bn| * nt := by ring
  rw [hRHS]
  have a1 := abs_le.1 u1
  have a2 := abs_le.1 u2
  have a3 := abs_le.1 u3
  have a4 := abs_le.1 u4
  have a5 := abs_le.1 u5
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

end PaperFormalization.Internal

end
