module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperFormalization.Internal.Section5UHInclusionNorms
import PaperFormalization.Internal.TraceLocalityRestriction
import PaperFormalization.Internal.TraceConstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 5.5, inclusion gradient assembly: the Neumann estimate applied to `u₋ − a` on one inclusion

Given the weak Neumann identity with flux `(kᵢγ)⁻¹(vPlus − vM)` and the fixed-exponent Neumann estimate on `Dᵢ`, the constant
`a = vM(p)` (p ∈ Dᵢ) gives `‖u₋ − a‖∞ ≤ (K/kᵢ) L^β` and `‖flux‖_{C^β(∂Dᵢ)} ≤ (K/kᵢ)(2 + 1/k₀)/γ₀`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators
open PaperFormalization PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section5_inclusion_gradient_step {n : ℕ} (β : ℝ≥0)
    (Di V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (hDV : Di ≤ V)
    (hDib : Bornology.IsBounded (Di : Set (EuclideanSpace ℝ (Fin n))))
    (um : ↥(Sobolev.h1_subspace V)) (vPlus vM : EuclideanSpace ℝ (Fin n) → ℝ)
    (K ki γ γ₀ k₀ L CN : ℝ) (hK : 0 ≤ K) (hki : 0 < ki) (hγ₀ : 0 < γ₀) (hk₀ : 0 < k₀)
    (hγ : γ₀ ≤ γ) (hk : k₀ ≤ ki) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ (Di : Set (EuclideanSpace ℝ (Fin n))), ∀ y ∈ (Di : Set (EuclideanSpace ℝ (Fin n))),
      dist x y ≤ L)
    (hvPc : ContinuousOn vPlus (frontier (Di : Set (EuclideanSpace ℝ (Fin n)))))
    (hvPH : section3HolderNorm β (frontier (Di : Set (EuclideanSpace ℝ (Fin n)))) vPlus ≤
      ENNReal.ofReal K)
    (hvMc : ContinuousOn vM (closure (Di : Set (EuclideanSpace ℝ (Fin n)))))
    (hvMae : vM =ᵐ[volume.restrict (Di : Set (EuclideanSpace ℝ (Fin n)))]
      (um.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (hvMsup : section3SupNorm (Di : Set (EuclideanSpace ℝ (Fin n))) vM ≤ ENNReal.ofReal K)
    (hvMsemi : section3HolderSeminorm β (Di : Set (EuclideanSpace ℝ (Fin n))) vM ≤
      ENNReal.ofReal (K / ki))
    (hflux : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, inner ℝ (um.val.snd x) (gradient ψ x) ∂volume.restrict
          (Di : Set (EuclideanSpace ℝ (Fin n))) =
        ∫ x, (ki * γ)⁻¹ * (vPlus x - vM x) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (Di : Set (EuclideanSpace ℝ (Fin n)))))
    (hNeu : ∀ (w : ↥(Sobolev.h1_subspace Di)) (q : EuclideanSpace ℝ (Fin n) → ℝ) (Kw Kq : ℝ),
      0 ≤ Kw → 0 ≤ Kq →
      ContinuousOn q (frontier (Di : Set (EuclideanSpace ℝ (Fin n)))) →
      Section3.section3HolderNorm β (frontier (Di : Set (EuclideanSpace ℝ (Fin n)))) q ≤
        ENNReal.ofReal Kq →
      eLpNorm (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∞
          (volume.restrict (Di : Set (EuclideanSpace ℝ (Fin n)))) ≤ ENNReal.ofReal Kw →
      (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ x, inner ℝ (w.val.snd x) (gradient ψ x) ∂volume.restrict
            (Di : Set (EuclideanSpace ℝ (Fin n)))) =
          ∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
            Measure (EuclideanSpace ℝ (Fin n))).restrict
              (frontier (Di : Set (EuclideanSpace ℝ (Fin n))))) →
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 1 v (Di : Set (EuclideanSpace ℝ (Fin n))) ∧
        v =ᵐ[volume.restrict (Di : Set (EuclideanSpace ℝ (Fin n)))]
          (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        Section3.section3SupNorm (Di : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ v) +
          Section3.section3HolderSeminorm β (Di : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ v) ≤
            ENNReal.ofReal (CN * (Kw + Kq))) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ∃ a : ℝ,
      ContDiffOn ℝ 1 v (Di : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∀ᵐ x ∂volume.restrict (Di : Set (EuclideanSpace ℝ (Fin n))),
        v x + a = (um.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x) ∧
      section3SupNorm (Di : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ v) +
          section3HolderSeminorm β (Di : Set (EuclideanSpace ℝ (Fin n))) (fderiv ℝ v) ≤
        ENNReal.ofReal (CN * (K / ki * (L ^ (β : ℝ) + (2 + 1 / k₀) / γ₀))) := by
  have hKk : 0 ≤ K / ki := div_nonneg hK hki.le
  have hγpos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
  -- the constant `a` and the oscillation bound
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ x ∈ (Di : Set (EuclideanSpace ℝ (Fin n))),
      |vM x - a| ≤ K / ki * L ^ (β : ℝ) := by
    rcases (Di : Set (EuclideanSpace ℝ (Fin n))).eq_empty_or_nonempty with h | ⟨p, hp⟩
    · exact ⟨0, fun x hx => by rw [h] at hx; exact hx.elim⟩
    · exact ⟨vM p, section5_incl_osc_le β hKk hvMsemi hL hp⟩
  -- `w = u₋ − a` in `H¹(Dᵢ)`
  obtain ⟨R, -, hR⟩ := exists_h1_restriction_clm hDV
  obtain ⟨cst, hc1, hc2⟩ := exists_h1_subspace_const hDib a
  let w : ↥(Sobolev.h1_subspace Di) := R um - cst
  have hw1 : ∀ᵐ x ∂volume.restrict (Di : Set (EuclideanSpace ℝ (Fin n))),
      (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x = um.val.fst x - a := by
    filter_upwards [Lp.coeFn_sub (R um).val.fst cst.val.fst, (hR um).1, hc1] with x h1 h2 h3
    have e : (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (((R um).val.fst - cst.val.fst : Lp ℝ 2 _) : EuclideanSpace ℝ (Fin n) → ℝ) x := rfl
    rw [e, h1, Pi.sub_apply, h2, h3]
  have hw2 : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
      (Di : Set (EuclideanSpace ℝ (Fin n)))] um.val.snd := by
    filter_upwards [Lp.coeFn_sub (R um).val.snd cst.val.snd, (hR um).2, hc2] with x h1 h2 h3
    have e : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
        (((R um).val.snd - cst.val.snd : Lp (EuclideanSpace ℝ (Fin n)) 2 _) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x := rfl
    rw [e, h1, Pi.sub_apply, h2, h3, Pi.zero_apply, sub_zero]
  have hKw : eLpNorm (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∞
      (volume.restrict (Di : Set (EuclideanSpace ℝ (Fin n)))) ≤
        ENNReal.ofReal (K / ki * L ^ (β : ℝ)) := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [hw1, hvMae, ae_restrict_mem Di.isOpen.measurableSet] with x h1 h2 hx
    rw [h1, Real.norm_eq_abs, ← h2]
    exact ha x hx
  -- the flux datum
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (ki * γ)⁻¹ * (vPlus x - vM x)
  have hqc : ContinuousOn q (frontier (Di : Set (EuclideanSpace ℝ (Fin n)))) :=
    continuousOn_const.mul (hvPc.sub (hvMc.mono frontier_subset_closure))
  have hqH : section3HolderNorm β (frontier (Di : Set (EuclideanSpace ℝ (Fin n)))) q ≤
      ENNReal.ofReal (K / ki * ((2 + 1 / k₀) / γ₀)) := by
    refine (section5_incl_flux_holderNorm_le β frontier_subset_closure hK hK hKk
      (by positivity) hvPH hvMc hvMsup hvMsemi).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : (ki * γ)⁻¹ * (K + K + K / ki) = K / ki * ((2 + 1 / ki) / γ) := by
      field_simp
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hKk
    have h1 : 1 / ki ≤ 1 / k₀ := one_div_le_one_div_of_le hk₀ hk
    exact div_le_div₀ (by positivity) (by linarith) hγ₀ hγ
  have hweak : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, inner ℝ (w.val.snd x) (gradient ψ x) ∂volume.restrict
          (Di : Set (EuclideanSpace ℝ (Fin n)))) =
        ∫ x, q x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n))).restrict
            (frontier (Di : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro ψ hψ hψc
    calc (∫ x, inner ℝ (w.val.snd x) (gradient ψ x) ∂volume.restrict
            (Di : Set (EuclideanSpace ℝ (Fin n)))) =
          ∫ x, inner ℝ (um.val.snd x) (gradient ψ x) ∂volume.restrict
            (Di : Set (EuclideanSpace ℝ (Fin n))) :=
          integral_congr_ae (hw2.mono fun x hx => congrArg (fun t => inner ℝ t (gradient ψ x)) hx)
      _ = _ := hflux ψ hψ hψc
  obtain ⟨v, hvC, hvae, hvb⟩ := hNeu w q _ _ (by positivity) (by positivity) hqc hqH hKw hweak
  refine ⟨v, a, hvC, ?_, hvb.trans (le_of_eq (congrArg ENNReal.ofReal (by ring)))⟩
  filter_upwards [hvae, hw1] with x h1 h2
  rw [h1, h2]
  ring

end PaperFormalization.Internal

end
