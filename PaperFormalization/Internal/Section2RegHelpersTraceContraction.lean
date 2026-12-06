module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Measure.Real
import PaperFormalization.Internal.ShiftedPositivePart
import PaperFormalization.Internal.WeakGradientBasic
import PaperFormalization.Internal.WeakGradientLinear
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Section 2 trace contraction helper -/

set_option autoImplicit false

public section

open MeasureTheory
open PaperFormalization.Sobolev
open scoped ENNReal

namespace PaperFormalization.Internal

private theorem section2_lp_eq_neg_to_ae
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : Lp ℝ 2 μ) (hfg : f = -g) :
    (f : α → ℝ) =ᵐ[μ] (fun x => -(g : α → ℝ) x) := by
  rw [hfg]
  exact Lp.coeFn_neg g

private theorem section2_h1_eq_zero_of_scalar_ae_zero
    {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {w : ↥(h1_subspace W)}
    (hw : (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (fun _ => 0)) :
    w = 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))
  have hweak : has_weak_gradient_on W (fun _ => (0 : ℝ)) w.val.snd :=
    (has_weak_gradient_on_congr_ae (by simpa [μ] using hw) Filter.EventuallyEq.rfl).mp w.property
  have hgrad : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[μ]
      (fun _ => 0) :=
    ae_eq_of_has_weak_gradient_on hweak has_weak_gradient_on_zero
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply Lp.ext
    exact hw.trans (Lp.coeFn_zero ℝ 2 μ).symm
  · apply Lp.ext
    exact hgrad.trans (Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 μ).symm

theorem section2_trace_linf_contraction : ∀
    (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hL : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (u : ↥(h1_subspace W)),
  eLpNorm (PaperFormalization.Section2.boundary_trace n hn W hb hL u) ∞
      ((Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))) ≤
    eLpNorm u.val.fst ∞ (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro n hn W hW hL u
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))
  let σ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let T := PaperFormalization.Section2.boundary_trace n hn W hW hL
  change eLpNorm (T u) ∞ σ ≤ eLpNorm u.val.fst ∞ μ
  by_cases htop : eLpNorm u.val.fst ∞ μ = ∞
  · simp [htop, μ]
  · let c : ℝ := (eLpNorm u.val.fst ∞ μ).toReal
    have hnormeq : eLpNorm u.val.fst ∞ μ =
        eLpNormEssSup (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) μ :=
      eLpNorm_exponent_top (Lp.aestronglyMeasurable u.val.fst)
    have hc_norm : ENNReal.ofReal c = eLpNorm u.val.fst ∞ μ := by
      dsimp [c]
      exact ENNReal.ofReal_toReal htop
    have hess : eLpNormEssSup (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) μ ≠ ∞ := by
      rw [← hnormeq]
      exact htop
    have hbound : ∀ᵐ x ∂μ, |u.val.fst x| ≤ c := by
      filter_upwards [enorm_ae_le_eLpNormEssSup (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) μ] with x hx
      have hx' := (ENNReal.toReal_le_toReal enorm_ne_top hess).2 hx
      simpa [c, hnormeq] using hx'
    obtain ⟨wp, hps, _, hpt⟩ := exists_h1_shifted_positive_part hn hW hL u c
    have hps0 : (wp.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hps, hbound] with x hx hb
      have hu : u.val.fst x ≤ c := (abs_le.mp hb).2
      rw [hx]
      exact max_eq_right (sub_nonpos.mpr hu)
    have hwp0 : wp = 0 := section2_h1_eq_zero_of_scalar_ae_zero hps0
    have hwpT : (T wp : Lp ℝ 2 σ) = 0 := by
      have h := congrArg T hwp0
      simpa [T] using h
    have hwpTae : (T wp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ] (fun _ => 0) := by
      rw [hwpT]
      filter_upwards [Lp.coeFn_zero ℝ 2 σ] with x hx
      exact hx
    have hmaxzero : (fun x => max ((T u : EuclideanSpace ℝ (Fin n) → ℝ) x - c) 0) =ᵐ[σ]
        (fun _ => (0 : ℝ)) := hpt.symm.trans hwpTae
    have huT : ∀ᵐ x ∂σ, (T u : EuclideanSpace ℝ (Fin n) → ℝ) x ≤ c := by
      filter_upwards [hmaxzero] with x hx
      by_contra hnot
      have hpos : 0 < (T u : EuclideanSpace ℝ (Fin n) → ℝ) x - c :=
        sub_pos.mpr (lt_of_not_ge hnot)
      rw [max_eq_left hpos.le] at hx
      linarith
    have hnegBound : ∀ᵐ x ∂μ, |(-u.val.fst : Lp ℝ 2 μ) x| ≤ c := by
      filter_upwards [hbound, Lp.coeFn_neg u.val.fst] with x hx hneg
      rw [hneg]
      simpa [abs_neg] using hx
    obtain ⟨wn, hns, _, hnt⟩ := exists_h1_shifted_positive_part hn hW hL (-u) c
    have hns0 : (wn.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hns, hnegBound] with x hx hb
      have hun : (-u.val.fst : Lp ℝ 2 μ) x ≤ c := (abs_le.mp hb).2
      rw [hx]
      exact max_eq_right (sub_nonpos.mpr hun)
    have hwn0 : wn = 0 := section2_h1_eq_zero_of_scalar_ae_zero hns0
    have hwnT : (T wn : Lp ℝ 2 σ) = 0 := by
      have h := congrArg T hwn0
      simpa [T] using h
    have hwnTae : (T wn : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ] (fun _ => 0) := by
      rw [hwnT]
      filter_upwards [Lp.coeFn_zero ℝ 2 σ] with x hx
      exact hx
    have hmaxnegszero : (fun x => max ((T (-u) : EuclideanSpace ℝ (Fin n) → ℝ) x - c) 0) =ᵐ[σ]
        (fun _ => (0 : ℝ)) := hnt.symm.trans hwnTae
    have hupperNeg : ∀ᵐ x ∂σ, (T (-u) : EuclideanSpace ℝ (Fin n) → ℝ) x ≤ c := by
      filter_upwards [hmaxnegszero] with x hx
      by_contra hnot
      have hpos : 0 < (T (-u) : EuclideanSpace ℝ (Fin n) → ℝ) x - c :=
        sub_pos.mpr (lt_of_not_ge hnot)
      rw [max_eq_left hpos.le] at hx
      linarith
    have hTneg : T (-u) = -(T u) := by simp [T]
    have hTneg_ae : (T (-u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[σ]
        (fun x => -(T u : EuclideanSpace ℝ (Fin n) → ℝ) x) := by
      exact section2_lp_eq_neg_to_ae σ (T (-u)) (T u) hTneg
    have hnegT : ∀ᵐ x ∂σ, -(T u : EuclideanSpace ℝ (Fin n) → ℝ) x ≤ c := by
      filter_upwards [hupperNeg, hTneg_ae] with x hx hneg
      rw [← hneg]
      exact hx
    have habs : ∀ᵐ x ∂σ, |(T u : EuclideanSpace ℝ (Fin n) → ℝ) x| ≤ c := by
      filter_upwards [huT, hnegT] with x hx hnx
      exact abs_le.mpr ⟨by linarith only [hnx], hx⟩
    have hessT : eLpNormEssSup (T u : EuclideanSpace ℝ (Fin n) → ℝ) σ ≤ ENNReal.ofReal c := by
      apply eLpNormEssSup_le_of_ae_bound
      simpa only [Real.norm_eq_abs] using habs
    change eLpNorm (T u) ∞ σ ≤ eLpNorm u.val.fst ∞ μ
    calc
      eLpNorm (T u) ∞ σ = eLpNormEssSup (T u : EuclideanSpace ℝ (Fin n) → ℝ) σ :=
        eLpNorm_exponent_top (Lp.aestronglyMeasurable (T u))
      _ ≤ ENNReal.ofReal c := hessT
      _ = eLpNorm u.val.fst ∞ μ := hc_norm

end PaperFormalization.Internal

end
