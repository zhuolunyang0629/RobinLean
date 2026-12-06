module

public import PaperFormalization.Internal.GT836BundleStatements
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # The `C¹,β` quantity of a composition -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal
open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal.GT836Bundle

theorem holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C β : ℝ≥0} {f : X → Y} (h : ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ (β : ℝ)) :
    HolderWith C β f := by
  intro x y
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (f x) (f y)) ≤ ENNReal.ofReal (C * dist x y ^ (β : ℝ)) :=
        ENNReal.ofReal_le_ofReal (h x y)
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (β : ℝ) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        exact congrArg _ (ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.2).symm

theorem gt836_c1beta_comp : gt836_c1beta_comp_statement := by
  intro n β hβ S T v χ L Nχ hL hN hmaps hdχ hlip hbound hhold hvT hv
  have hrp0 : 0 ≤ L ^ (1 + (β : ℝ)) := Real.rpow_nonneg hL _
  have hpos : (0 : ℝ) < 1 + L + L ^ (1 + (β : ℝ)) + Nχ := by linarith
  by_cases htop : Section2.section2C1BetaNorm β T ⟨v, hvT⟩ = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    exact le_top
  have hN' : Section2.section2C1BetaNorm β T ⟨v, hvT⟩ =
      Section3.section3SupNorm T v + Section3.section3SupNorm T (fderiv ℝ v) +
        Section3.section3HolderSeminorm β T (fderiv ℝ v) := rfl
  rw [hN'] at htop ⊢
  have hab := (ENNReal.add_ne_top.1 htop).1
  have hc_ne := (ENNReal.add_ne_top.1 htop).2
  have ha_ne := (ENNReal.add_ne_top.1 hab).1
  have hb_ne := (ENNReal.add_ne_top.1 hab).2
  have hbd : ∀ y ∈ T, ‖fderiv ℝ v y‖ ≤ (Section3.section3SupNorm T (fderiv ℝ v)).toReal := by
    intro y hy
    have : ENNReal.ofReal ‖fderiv ℝ v y‖ ≤ Section3.section3SupNorm T (fderiv ℝ v) :=
      le_iSup (fun x : T => ENNReal.ofReal ‖fderiv ℝ v x‖) ⟨y, hy⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hb_ne).1 this
  have h1 : Section3.section3SupNorm S (v ∘ χ) ≤ Section3.section3SupNorm T v := by
    refine iSup_le fun x => ?_
    exact le_iSup (fun y : T => ENNReal.ofReal ‖v y‖) ⟨χ x, hmaps x.2⟩
  have hD : ∀ x ∈ S, fderiv ℝ (v ∘ χ) x = (fderiv ℝ v (χ x)).comp (fderiv ℝ χ x) :=
    fun x hx => fderiv_comp x (hvT _ (hmaps hx)) (hdχ x hx)
  have h2 : Section3.section3SupNorm S (fderiv ℝ (v ∘ χ)) ≤
      ENNReal.ofReal L * Section3.section3SupNorm T (fderiv ℝ v) := by
    refine iSup_le fun x => ?_
    rw [hD x x.2]
    have hx' := hmaps x.2
    have hn : ‖(fderiv ℝ v (χ x)).comp (fderiv ℝ χ x)‖ ≤
        (Section3.section3SupNorm T (fderiv ℝ v)).toReal * L :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hbd _ hx') (hbound x x.2) (norm_nonneg _)
          ((norm_nonneg _).trans (hbd _ hx')))
    calc ENNReal.ofReal ‖(fderiv ℝ v (χ x)).comp (fderiv ℝ χ x)‖
        ≤ ENNReal.ofReal ((Section3.section3SupNorm T (fderiv ℝ v)).toReal * L) :=
          ENNReal.ofReal_le_ofReal hn
      _ = ENNReal.ofReal L * Section3.section3SupNorm T (fderiv ℝ v) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb_ne, mul_comm]
  have hcm : MemHolder β (fun x : T => fderiv ℝ v x) :=
    eHolderNorm_lt_top.1 (lt_top_iff_ne_top.2 hc_ne)
  have hcH : HolderWith (nnHolderNorm β (fun x : T => fderiv ℝ v x)) β
      (fun x : T => fderiv ℝ v x) := hcm.holderWith
  have hcN : ((nnHolderNorm β (fun x : T => fderiv ℝ v x) : ℝ≥0) : ℝ≥0∞) =
      Section3.section3HolderSeminorm β T (fderiv ℝ v) := hcm.coe_nnHolderNorm_eq_eHolderNorm
  have hχne : Section3.section3HolderSeminorm β S (fderiv ℝ χ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhold
  have hχm : MemHolder β (fun x : S => fderiv ℝ χ x) :=
    eHolderNorm_lt_top.1 (lt_top_iff_ne_top.2 hχne)
  have hχH : HolderWith (Real.toNNReal Nχ) β (fun x : S => fderiv ℝ χ x) := by
    refine hχm.holderWith.mono ?_
    have h := hχm.coe_nnHolderNorm_eq_eHolderNorm
    have h3 : ((nnHolderNorm β (fun x : S => fderiv ℝ χ x) : ℝ≥0) : ℝ≥0∞) ≤
        ENNReal.ofReal Nχ := by
      rw [h]; exact hhold
    exact ENNReal.coe_le_coe.1 h3
  have hLcoe : ((Real.toNNReal L : ℝ≥0) : ℝ) = L := Real.coe_toNNReal L hL
  have hb0 : 0 ≤ (Section3.section3SupNorm T (fderiv ℝ v)).toReal := ENNReal.toReal_nonneg
  let cN : ℝ≥0 := nnHolderNorm β (fun x : T => fderiv ℝ v x)
  let Creal : ℝ := (cN : ℝ) * (L ^ (β : ℝ) * L) +
    (Section3.section3SupNorm T (fderiv ℝ v)).toReal * Nχ
  have hCnn : 0 ≤ Creal := by
    have := Real.rpow_nonneg hL (β : ℝ)
    have := NNReal.coe_nonneg cN
    positivity
  have hHold : HolderWith (Real.toNNReal Creal) β (fun x : S => fderiv ℝ (v ∘ χ) x) := by
    apply holderWith_of_dist_le
    intro x y
    rw [Real.coe_toNNReal _ hCnn]
    have hx := x.2
    have hy := y.2
    have hxT := hmaps hx
    have hyT := hmaps hy
    have hdec : fderiv ℝ (v ∘ χ) x - fderiv ℝ (v ∘ χ) y =
        (fderiv ℝ v (χ x) - fderiv ℝ v (χ y)).comp (fderiv ℝ χ x) +
          (fderiv ℝ v (χ y)).comp (fderiv ℝ χ x - fderiv ℝ χ y) := by
      rw [hD x hx, hD y hy]; ext z; simp
    have hA : dist (fderiv ℝ v (χ x)) (fderiv ℝ v (χ y)) ≤
        cN * dist (χ x) (χ y) ^ (β : ℝ) := hcH.dist_le ⟨χ x, hxT⟩ ⟨χ y, hyT⟩
    have hχd : dist (χ x) (χ y) ≤ L * dist (x : E n) y := by
      have := hlip.dist_le_mul x hx y hy
      rwa [hLcoe] at this
    have hrp : dist (χ x) (χ y) ^ (β : ℝ) ≤ L ^ (β : ℝ) * dist (x : E n) y ^ (β : ℝ) :=
      (Real.rpow_le_rpow dist_nonneg hχd β.2).trans_eq (Real.mul_rpow hL dist_nonneg)
    have hB : dist (fderiv ℝ χ x) (fderiv ℝ χ y) ≤ Nχ * dist (x : E n) y ^ (β : ℝ) := by
      have := hχH.dist_le x y
      rwa [Real.coe_toNNReal _ hN] at this
    rw [dist_eq_norm] at hB
    show dist (fderiv ℝ (v ∘ χ) x) (fderiv ℝ (v ∘ χ) y) ≤ _
    rw [dist_eq_norm, hdec]
    rw [dist_eq_norm] at hA
    have t1 : ‖(fderiv ℝ v (χ x) - fderiv ℝ v (χ y)).comp (fderiv ℝ χ x)‖ ≤
        (cN * (L ^ (β : ℝ) * dist (x : E n) y ^ (β : ℝ))) * L :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hA.trans (mul_le_mul_of_nonneg_left hrp cN.2)) (hbound x hx)
          (norm_nonneg _) (by have := Real.rpow_nonneg hL (β : ℝ)
                              have := Real.rpow_nonneg (dist_nonneg (x := (x : E n)) (y := y)) (β : ℝ)
                              positivity))
    have t2 : ‖(fderiv ℝ v (χ y)).comp (fderiv ℝ χ x - fderiv ℝ χ y)‖ ≤
        (Section3.section3SupNorm T (fderiv ℝ v)).toReal * (Nχ * dist (x : E n) y ^ (β : ℝ)) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hbd _ hyT) hB (norm_nonneg _) hb0)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add t1 t2
      _ = Creal * dist (x : E n) y ^ (β : ℝ) := by simp only [Creal]; ring
  have h3 : Section3.section3HolderSeminorm β S (fderiv ℝ (v ∘ χ)) ≤ ENNReal.ofReal Creal :=
    hHold.eHolderNorm_le
  have hl : ENNReal.ofReal (1 + L + L ^ (1 + (β : ℝ)) + Nχ) =
      1 + ENNReal.ofReal L + ENNReal.ofReal (L ^ (1 + (β : ℝ))) + ENNReal.ofReal Nχ := by
    rw [ENNReal.ofReal_add (by linarith) hN, ENNReal.ofReal_add (by linarith) hrp0,
      ENNReal.ofReal_add (by linarith) hL, ENNReal.ofReal_one]
  have hmul : L ^ (β : ℝ) * L = L ^ (1 + (β : ℝ)) := by
    rcases hL.eq_or_lt with h0 | h0
    · subst h0
      have : (1 + (β : ℝ)) ≠ 0 := by positivity
      simp [Real.zero_rpow this]
    · rw [Real.rpow_add h0, Real.rpow_one, mul_comm]
  have hCe : ENNReal.ofReal Creal =
      Section3.section3HolderSeminorm β T (fderiv ℝ v) * ENNReal.ofReal (L ^ (1 + (β : ℝ))) +
      Section3.section3SupNorm T (fderiv ℝ v) * ENNReal.ofReal Nχ := by
    simp only [Creal]
    rw [ENNReal.ofReal_add (by have := Real.rpow_nonneg hL (β : ℝ)
                               have := NNReal.coe_nonneg cN
                               positivity) (by positivity),
      ENNReal.ofReal_mul (NNReal.coe_nonneg cN), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hb_ne, hmul]
    rw [hcN]
  rw [hl]
  generalize Section3.section3SupNorm T v = a at *
  generalize Section3.section3SupNorm T (fderiv ℝ v) = b at *
  generalize Section3.section3HolderSeminorm β T (fderiv ℝ v) = c at *
  generalize ENNReal.ofReal L = l at *
  generalize ENNReal.ofReal (L ^ (1 + (β : ℝ))) = m at *
  generalize ENNReal.ofReal Nχ = k at *
  rw [hCe] at h3
  calc _ ≤ a + l * b + (c * m + b * k) :=
        add_le_add (add_le_add h1 h2) h3
    _ = (a + l * b + m * c + k * b) := by ring
    _ ≤ (a + l * b + m * c + k * b) +
        (b + c + l * a + l * c + m * a + m * b + k * a + k * c) := le_self_add
    _ = (1 + l + m + k) * (a + b + c) := by ring

end PaperFormalization.Internal.GT836Bundle
