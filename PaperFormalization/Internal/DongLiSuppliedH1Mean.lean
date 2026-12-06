module

public import PaperFormalization.Internal.DongLiSuppliedH1Energy
import Mathlib.Tactic.NormNum

/-! Identification of the normalization constant and transfer of W¹,p bounds. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators

namespace PaperFormalization.Internal

/-- A zero-mean H¹ solution is the supplied solution minus its precise volume average. -/
theorem dongli_supplied_h1_centered_eq {d : ℕ} {p : ℝ} {Ω : dongli_O d}
    (hb : Bornology.IsBounded (Ω : Set (dongli_E d)))
    (hL : Geometry.has_lipschitz_boundary Ω)
    (hc : IsConnected (Ω : Set (dongli_E d)))
    (u v : ↥(Sobolev.h1_subspace Ω))
    {f : Fin d → dongli_E d → ℝ} {g : dongli_E d → ℝ}
    {ℓ : dongli_boundary_datum d p Ω}
    (hu : dongli_weak_identity d p Ω f g ℓ u.val.snd)
    (hv : dongli_weak_identity d p Ω f g ℓ v.val.snd)
    (hv0 : (∫ x in (Ω : Set (dongli_E d)), v.val.fst x) = 0) :
    let c := (volume (Ω : Set (dongli_E d))).toReal⁻¹ *
      (∫ x in (Ω : Set (dongli_E d)), u.val.fst x)
    (fun x => u.val.fst x - c) =ᵐ[volume.restrict (Ω : Set (dongli_E d))]
      (v.val.fst : dongli_E d → ℝ) := by
  let μ := volume.restrict (Ω : Set (dongli_E d))
  let V := (volume (Ω : Set (dongli_E d))).toReal
  have hV : V ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨(Ω.isOpen.measure_pos volume hc.nonempty).ne', hb.measure_lt_top.ne⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨k, hk⟩ := dongli_supplied_h1_unique_mod_const hb hL hc u v hu hv
  have hint : (∫ x, u.val.fst x ∂μ) = V * k := by
    have heq := integral_congr_ae hk
    rw [integral_sub ((Lp.memLp u.val.fst).integrable (by norm_num))
      ((Lp.memLp v.val.fst).integrable (by norm_num))] at heq
    rw [hv0, sub_zero, integral_const] at heq
    simpa only [μ, V, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] using heq
  have hmean : V⁻¹ * (∫ x, u.val.fst x ∂μ) = k := by
    rw [hint, ← mul_assoc, inv_mul_cancel₀ hV, one_mul]
  dsimp only
  change (fun x => u.val.fst x - V⁻¹ * (∫ x, u.val.fst x ∂μ)) =ᵐ[μ] _
  rw [hmean]
  filter_upwards [hk] with x hx
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hx).trans (add_comm _ _))

/-- Transfer a normalized solution (Theorem 2.6) to the actual supplied H¹ solution. -/
theorem dongli_supplied_h1_transfer {d : ℕ} {p : ℝ} {Ω : dongli_O d}
    (hb : Bornology.IsBounded (Ω : Set (dongli_E d))) (hp : 2 ≤ p)
    (hL : Geometry.has_lipschitz_boundary Ω)
    (hc : IsConnected (Ω : Set (dongli_E d)))
    (u : ↥(Sobolev.h1_subspace Ω))
    {f : Fin d → dongli_E d → ℝ} {g : dongli_E d → ℝ}
    {ℓ : dongli_boundary_datum d p Ω}
    (hu : dongli_weak_identity d p Ω f g ℓ u.val.snd)
    {v : dongli_E d → ℝ} {Dv : dongli_E d → dongli_E d}
    (hv : dongli_w1p d p Ω v Dv)
    (hv0 : (∫ x in (Ω : Set (dongli_E d)), v x) = 0)
    (hvId : dongli_weak_identity d p Ω f g ℓ Dv) :
    let c := (volume (Ω : Set (dongli_E d))).toReal⁻¹ *
      (∫ x in (Ω : Set (dongli_E d)), u.val.fst x)
    dongli_w1p d p Ω (fun x => u.val.fst x - c) u.val.snd ∧
      dongli_w1p_norm d p Ω (fun x => u.val.fst x - c) u.val.snd =
        dongli_w1p_norm d p Ω v Dv := by
  obtain ⟨w, hw, hDw⟩ := dongli_supplied_h1_realization hb hp hv
  have hwId := (dongli_supplied_h1_identity_congr hDw).mpr hvId
  have hw0 : (∫ x in (Ω : Set (dongli_E d)), w.val.fst x) = 0 :=
    (integral_congr_ae hw).trans hv0
  have heq := (dongli_supplied_h1_centered_eq hb hL hc u w hu hwId hw0).trans hw
  have hgrad : (u.val.snd : dongli_E d → dongli_E d) =ᵐ[
      volume.restrict (Ω : Set (dongli_E d))] Dv := by
    rw [dongli_supplied_h1_gradient_unique hb hL u w hu hwId]
    exact hDw
  have hcongr := dongli_supplied_h1_w1p_congr (p := p) heq hgrad
  exact ⟨hcongr.1.mpr hv, hcongr.2⟩

end PaperFormalization.Internal

end
