module

public import PaperFormalization.Internal.Section3FirstEstimateChainBasic
public import PaperFormalization.Internal.Section3NormUtil
public import PaperFormalization.Internal.NormCharacterization
public import PaperFormalization.Internal.Section3SlabRegularity
public import PaperFormalization.Internal.Section3AffineBridgeC1
public import PaperFormalization.Internal.Section3LocalChart
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Set

/-! # Section 3 first estimate: the chain-rule step

The pushed-forward representative `v = wt ∘ Ψi + ℓ` is C¹ on `N₂`; its scaled gradient sup and
β-seminorm on `N` are controlled by those of `wt` on `P₁`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

section Chain

variable {n : ℕ}

/-- First estimate, chain step: the pushed-forward representative `v = wt ∘ Ψi + ℓ` is C¹ on `N₂`, and the
scaled gradient sup and β-seminorm on `N` are controlled by those of `wt` on `P₁`. -/
theorem section3_first_estimate_chain {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {P P₁ N₂ N : Set (EuclideanSpace ℝ (Fin n))} (hP : IsOpen P) (hN₂ : IsOpen N₂)
    (hN : N ⊆ N₂) {Ψ Ψi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨc : ContDiffOn ℝ 1 Ψ P) (hΨic : ContDiffOn ℝ 1 Ψi N₂)
    (hmaps : ∀ x ∈ N₂, Ψi x ∈ P) (hmapsΨ : ∀ z ∈ P, Ψ z ∈ N₂)
    (hmaps₁ : ∀ x ∈ N, Ψi x ∈ P₁)
    (hleft : ∀ z ∈ P, Ψi (Ψ z) = z) (hright : ∀ x ∈ N₂, Ψ (Ψi x) = x)
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hDinv : ∀ x ∈ N₂, ‖fderiv ℝ Ψi x‖ ≤ K / r)
    (hlip : ∀ x ∈ N₂, ∀ y ∈ N₂, ‖Ψi x - Ψi y‖ ≤ K / r * ‖x - y‖)
    (hDlip : ∀ z ∈ P, ∀ w ∈ P, ‖r⁻¹ • fderiv ℝ Ψ z - r⁻¹ • fderiv ℝ Ψ w‖ ≤ K * ‖z - w‖)
    {wt : EuclideanSpace ℝ (Fin n) → ℝ} (hwt : ContDiffOn ℝ 1 wt P) {X : ℝ} (hX : 0 ≤ X)
    (hwsup : ∀ z ∈ P₁, ‖fderiv ℝ wt z‖ ≤ X)
    (hwhol : ∀ z ∈ P₁, ∀ w ∈ P₁,
      ‖fderiv ℝ wt z - fderiv ℝ wt w‖ ≤ X * ‖z - w‖ ^ (β : ℝ))
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓc : ContDiff ℝ 1 ℓ)
    {L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hℓ : ∀ x, HasFDerivAt ℓ L₀ x) {a₀ : ℝ}
    (hL₀ : ‖L₀‖ ≤ a₀) :
    ContDiffOn ℝ 1 (fun x => wt (Ψi x) + ℓ x) N₂ ∧
      section3SupNorm N (fderiv ℝ (fun x => wt (Ψi x) + ℓ x)) ≤
        ENNReal.ofReal (X * K / r + a₀) ∧
      ENNReal.ofReal r * section3SupNorm N (fderiv ℝ (fun x => wt (Ψi x) + ℓ x)) +
        ENNReal.ofReal (r ^ (1 + (β : ℝ))) *
          section3HolderSeminorm β N (fderiv ℝ (fun x => wt (Ψi x) + ℓ x)) ≤
        ENNReal.ofReal (X * (K ^ (β : ℝ) * K + K ^ 4 + 3 * K) + 3 * (r * a₀)) := by
  have ha₀ : 0 ≤ a₀ := (norm_nonneg _).trans hL₀
  have hΨd : DifferentiableOn ℝ Ψ P := hΨc.differentiableOn (by norm_num)
  have hΨid : DifferentiableOn ℝ Ψi N₂ := hΨic.differentiableOn (by norm_num)
  have hwd : DifferentiableOn ℝ wt P := hwt.differentiableOn (by norm_num)
  have hderiv : ∀ x ∈ N₂, fderiv ℝ (fun x => wt (Ψi x) + ℓ x) x =
      (fderiv ℝ wt (Ψi x)).comp (fderiv ℝ Ψi x) + L₀ := by
    intro x hx
    have h1 : HasFDerivAt (fun y => wt (Ψi y)) ((fderiv ℝ wt (Ψi x)).comp (fderiv ℝ Ψi x)) x :=
      ((hwd.differentiableAt (hP.mem_nhds (hmaps x hx))).hasFDerivAt).comp x
        ((hΨid.differentiableAt (hN₂.mem_nhds hx)).hasFDerivAt)
    exact (h1.add (hℓ x)).fderiv
  have hinvlip : ∀ x ∈ N₂, ∀ y ∈ N₂,
      ‖fderiv ℝ Ψi x - fderiv ℝ Ψi y‖ ≤ K ^ 4 / r ^ 2 * ‖x - y‖ := by
    intro x hx y hy
    have hx' := section3_first_estimate_inv_fderiv hP hN₂ hΨd hΨid hmaps hmapsΨ hleft hright hx
    have hy' := section3_first_estimate_inv_fderiv hP hN₂ hΨd hΨid hmaps hmapsΨ hleft hright hy
    have h1 := section3_first_estimate_inv_fderiv_sub (A := fderiv ℝ Ψi x)
      (B := fderiv ℝ Ψi y) (Fx := fderiv ℝ Ψ (Ψi x)) (Fy := fderiv ℝ Ψ (Ψi y)) hx'.2 hy'.1
    have h3 := hDlip (Ψi y) (hmaps y hy) (Ψi x) (hmaps x hx)
    rw [← smul_sub r⁻¹ (fderiv ℝ Ψ (Ψi y)) (fderiv ℝ Ψ (Ψi x)), norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr] at h3
    have h5 := hlip y hy x hx
    rw [norm_sub_rev y x] at h5
    have h2 : ‖fderiv ℝ Ψ (Ψi y) - fderiv ℝ Ψ (Ψi x)‖ ≤ r * K * (K / r * ‖x - y‖) := by
      calc _ ≤ r * (K * ‖Ψi y - Ψi x‖) := h3
        _ ≤ r * (K * (K / r * ‖x - y‖)) := by gcongr
        _ = r * K * (K / r * ‖x - y‖) := by ring
    calc ‖fderiv ℝ Ψi x - fderiv ℝ Ψi y‖ ≤ ‖fderiv ℝ Ψi x‖ *
          (‖fderiv ℝ Ψ (Ψi y) - fderiv ℝ Ψ (Ψi x)‖ * ‖fderiv ℝ Ψi y‖) := h1
      _ ≤ (K / r) * ((r * K * (K / r * ‖x - y‖)) * (K / r)) := by
          gcongr
          · exact hDinv x hx
          · exact hDinv y hy
      _ = K ^ 4 / r ^ 2 * ‖x - y‖ := by first | (field_simp; ring) | field_simp
  have hsup_pt : ∀ x ∈ N, ‖fderiv ℝ (fun x => wt (Ψi x) + ℓ x) x‖ ≤ X * K / r + a₀ := by
    intro x hx
    rw [hderiv x (hN hx)]
    calc _ ≤ ‖(fderiv ℝ wt (Ψi x)).comp (fderiv ℝ Ψi x)‖ + ‖L₀‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ wt (Ψi x)‖ * ‖fderiv ℝ Ψi x‖ + a₀ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) hL₀
      _ ≤ X * (K / r) + a₀ := by
          gcongr
          · exact hwsup _ (hmaps₁ x hx)
          · exact hDinv x (hN hx)
      _ = X * K / r + a₀ := by ring
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r ^ (β : ℝ) := ⟨_, rfl⟩
  have hρpos : 0 < ρ := hρ ▸ Real.rpow_pos_of_pos hr _
  have hloc : ∀ x ∈ N, ∀ y ∈ N, dist x y < r →
      ‖fderiv ℝ (fun x => wt (Ψi x) + ℓ x) x - fderiv ℝ (fun x => wt (Ψi x) + ℓ x) y‖ ≤
        X * (K ^ (β : ℝ) * K + K ^ 4) / (r * ρ) * dist x y ^ (β : ℝ) := by
    intro x hx y hy hxy
    rw [dist_eq_norm] at hxy ⊢
    have hd0 : 0 ≤ ‖x - y‖ := norm_nonneg _
    rw [hderiv x (hN hx), hderiv y (hN hy), add_sub_add_right_eq_sub]
    have hsplit : (fderiv ℝ wt (Ψi x)).comp (fderiv ℝ Ψi x) -
        (fderiv ℝ wt (Ψi y)).comp (fderiv ℝ Ψi y) =
        (fderiv ℝ wt (Ψi x) - fderiv ℝ wt (Ψi y)).comp (fderiv ℝ Ψi x) +
          (fderiv ℝ wt (Ψi y)).comp (fderiv ℝ Ψi x - fderiv ℝ Ψi y) := by
      ext1 v
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.add_apply, map_sub]
      ring
    rw [hsplit]
    have hzz : ‖Ψi x - Ψi y‖ ≤ K / r * ‖x - y‖ := hlip x (hN hx) y (hN hy)
    have t1 : ‖(fderiv ℝ wt (Ψi x) - fderiv ℝ wt (Ψi y)).comp (fderiv ℝ Ψi x)‖ ≤
        X * (K / r * ‖x - y‖) ^ (β : ℝ) * (K / r) := by
      calc _ ≤ ‖fderiv ℝ wt (Ψi x) - fderiv ℝ wt (Ψi y)‖ * ‖fderiv ℝ Ψi x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (X * ‖Ψi x - Ψi y‖ ^ (β : ℝ)) * (K / r) := by
            gcongr
            · exact hwhol _ (hmaps₁ x hx) _ (hmaps₁ y hy)
            · exact hDinv x (hN hx)
        _ ≤ X * (K / r * ‖x - y‖) ^ (β : ℝ) * (K / r) := by gcongr
    have t2 : ‖(fderiv ℝ wt (Ψi y)).comp (fderiv ℝ Ψi x - fderiv ℝ Ψi y)‖ ≤
        X * (K ^ 4 / r ^ 2 * ‖x - y‖) := by
      calc _ ≤ ‖fderiv ℝ wt (Ψi y)‖ * ‖fderiv ℝ Ψi x - fderiv ℝ Ψi y‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ X * (K ^ 4 / r ^ 2 * ‖x - y‖) := by
            gcongr
            · exact hwsup _ (hmaps₁ y hy)
            · exact hinvlip x (hN hx) y (hN hy)
    have hdle := section3_first_estimate_le_rpow (β := (β : ℝ)) (by exact_mod_cast hβ0)
      (by exact_mod_cast hβ1) hd0 hxy.le
    have e1 : (K / r * ‖x - y‖) ^ (β : ℝ) = K ^ (β : ℝ) / ρ * ‖x - y‖ ^ (β : ℝ) := by
      rw [Real.mul_rpow (by positivity) hd0, Real.div_rpow hK.le hr.le, ← hρ]
    have e2 : r ^ (1 - (β : ℝ)) = r / ρ := by rw [Real.rpow_sub hr, Real.rpow_one, ← hρ]
    rw [e2] at hdle
    calc _ ≤ ‖(fderiv ℝ wt (Ψi x) - fderiv ℝ wt (Ψi y)).comp (fderiv ℝ Ψi x)‖ +
          ‖(fderiv ℝ wt (Ψi y)).comp (fderiv ℝ Ψi x - fderiv ℝ Ψi y)‖ := norm_add_le _ _
      _ ≤ X * (K / r * ‖x - y‖) ^ (β : ℝ) * (K / r) + X * (K ^ 4 / r ^ 2 * ‖x - y‖) :=
          add_le_add t1 t2
      _ ≤ X * (K ^ (β : ℝ) / ρ * ‖x - y‖ ^ (β : ℝ)) * (K / r) +
          X * (K ^ 4 / r ^ 2 * (r / ρ * ‖x - y‖ ^ (β : ℝ))) := by
          rw [e1]
          gcongr
      _ = X * (K ^ (β : ℝ) * K + K ^ 4) / (r * ρ) * ‖x - y‖ ^ (β : ℝ) := by
          first | (field_simp; ring) | field_simp
  have hM0 : 0 ≤ X * (K ^ (β : ℝ) * K + K ^ 4) / (r * ρ) := by positivity
  have hKs0 : 0 ≤ X * K / r + a₀ := by positivity
  have hsemi := section3_holder_patch n (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) β hβ0 hβ1.le N
    (fderiv ℝ (fun x => wt (Ψi x) + ℓ x)) r _ _ hr hM0 hKs0 hsup_pt hloc
  have hsupE : section3SupNorm N (fderiv ℝ (fun x => wt (Ψi x) + ℓ x)) ≤
      ENNReal.ofReal (X * K / r + a₀) := (section3SupNorm_le_iff _ _ _ hKs0).2 hsup_pt
  refine ⟨(hwt.comp hΨic fun x hx => hmaps x hx).add hℓc.contDiffOn, hsupE, ?_⟩
  calc _ ≤ ENNReal.ofReal r * ENNReal.ofReal (X * K / r + a₀) +
        ENNReal.ofReal (r ^ (1 + (β : ℝ))) * ENNReal.ofReal
          (X * (K ^ (β : ℝ) * K + K ^ 4) / (r * ρ) + 2 * (X * K / r + a₀) * r ^ (-(β : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal (r * (X * K / r + a₀) + r ^ (1 + (β : ℝ)) *
          (X * (K ^ (β : ℝ) * K + K ^ 4) / (r * ρ) +
            2 * (X * K / r + a₀) * r ^ (-(β : ℝ)))) := by
        rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ENNReal.ofReal (X * (K ^ (β : ℝ) * K + K ^ 4 + 3 * K) + 3 * (r * a₀)) := by
        congr 1
        rw [Real.rpow_add hr, Real.rpow_one, Real.rpow_neg hr.le, ← hρ]
        first | (field_simp; ring) | field_simp

end Chain

end PaperFormalization.Internal

end
