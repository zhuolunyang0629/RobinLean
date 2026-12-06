module

public import PaperFormalization.Internal.Section3FirstEstimateBound
public import PaperFormalization.Internal.Section3FirstEstimateChain
public import PaperFormalization.Frozen.H1Subspace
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

/-! # Section 3 first estimate at one legal centre

Assembly of the first estimate at a fixed centre from the instantiated chart, Neumann form, slab
regularity, affine bridge and normalized data. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- First estimate, chain step at one centre: finiteness of the slab bound `X` and the chain-rule estimate. -/
theorem section3_first_estimate_core_chain {n : ℕ} {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {KL Nx r : ℝ} (hKL : 0 < KL) (hr : 0 < r)
    {P P₁ N₂ N : Set (EuclideanSpace ℝ (Fin n))} (hPo : IsOpen P)
    (hP0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ P) (hP₁P : P₁ ⊆ P) (hN₂o : IsOpen N₂)
    (hNN₂ : N ⊆ N₂) {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbij : Set.BijOn Ψ P N₂) (hbij₁ : Set.BijOn Ψ P₁ N) (hΨc : ContDiffOn ℝ 1 Ψ P)
    (hDlip : ∀ z ∈ P, ∀ w ∈ P,
      ‖r⁻¹ • fderiv ℝ Ψ z - r⁻¹ • fderiv ℝ Ψ w‖ ≤ KL * ‖z - w‖)
    {Ψi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΨic : ContDiffOn ℝ 1 Ψi N₂)
    (hleft : ∀ z ∈ P, Ψi (Ψ z) = z) (hright : ∀ x ∈ N₂, Ψ (Ψi x) = x)
    (hDinv : ∀ x ∈ N₂, ‖fderiv ℝ Ψi x‖ ≤ KL / r)
    (hlip : ∀ x ∈ N₂, ∀ y ∈ N₂, ‖Ψi x - Ψi y‖ ≤ KL / r * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hwL2 : MemLp (fun z => F (Ψ z)) 2 (volume.restrict P))
    {wt : EuclideanSpace ℝ (Fin n) → ℝ} (hwt : ContDiffOn ℝ 1 wt P) {D : ℝ≥0∞} (hDtop : D ≠ ⊤)
    (hwtb : section3SupNorm P₁ (fderiv ℝ wt) + section3HolderSeminorm β P₁ (fderiv ℝ wt) ≤
      ENNReal.ofReal Nx * (D + section3AverageL2 P (fun z => F (Ψ z))))
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓc : ContDiff ℝ 1 ℓ)
    {L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hℓ : ∀ x, HasFDerivAt ℓ L₀ x) {a₀ : ℝ}
    (hL₀ : ‖L₀‖ ≤ a₀) :
    (∀ x ∈ N₂, Ψi x ∈ P) ∧ ∃ X : ℝ≥0∞, X ≠ ⊤ ∧
      X = ENNReal.ofReal Nx * (D + section3AverageL2 P (fun z => F (Ψ z))) ∧
      ContDiffOn ℝ 1 (fun x => wt (Ψi x) + ℓ x) N₂ ∧
      section3SupNorm N (fderiv ℝ (fun x => wt (Ψi x) + ℓ x)) < (⊤ : ℝ≥0∞) ∧
      ENNReal.ofReal r * section3SupNorm N (fderiv ℝ (fun x => wt (Ψi x) + ℓ x)) +
          ENNReal.ofReal (r ^ (1 + (β : ℝ))) *
            section3HolderSeminorm β N (fderiv ℝ (fun x => wt (Ψi x) + ℓ x)) ≤
        ENNReal.ofReal (X.toReal * (KL ^ (β : ℝ) * KL + KL ^ 4 + 3 * KL) + 3 * (r * a₀)) := by
  have hvolP : volume P ≠ 0 := (hPo.measure_pos volume ⟨0, hP0⟩).ne'
  have havgP : section3AverageL2 P (fun z => F (Ψ z)) ≠ ⊤ :=
    (hwL2.smul_measure (ENNReal.inv_ne_top.2 hvolP)).eLpNorm_lt_top.ne
  have hmaps : ∀ x ∈ N₂, Ψi x ∈ P := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hx
    rw [hleft z hz]
    exact hz
  have hmaps₁ : ∀ x ∈ N, Ψi x ∈ P₁ := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hbij₁.surjOn hx
    rw [hleft z (hP₁P hz)]
    exact hz
  refine ⟨hmaps, ENNReal.ofReal Nx * (D + section3AverageL2 P (fun z => F (Ψ z))),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hDtop, havgP⟩), rfl, ?_⟩
  set X := ENNReal.ofReal Nx * (D + section3AverageL2 P (fun z => F (Ψ z))) with hXdef
  have hXtop : X ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hDtop, havgP⟩)
  have hX0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have hXle : X ≤ ENNReal.ofReal X.toReal := (ENNReal.ofReal_toReal hXtop).ge
  have hwsup : ∀ z ∈ P₁, ‖fderiv ℝ wt z‖ ≤ X.toReal :=
    (section3SupNorm_le_iff _ _ _ hX0).1 ((le_self_add.trans hwtb).trans hXle)
  have hwhol := section3_first_estimate_pairs_of_holderSeminorm_le β P₁ (fderiv ℝ wt) _ hX0
    ((le_add_self.trans hwtb).trans hXle)
  obtain ⟨hvc, hvsup, hvL⟩ := section3_first_estimate_chain hβ0 hβ1 hPo hN₂o hNN₂ hΨc hΨic
    hmaps (fun z hz => hbij.mapsTo hz) hmaps₁ hleft hright hKL hr hDinv hlip hDlip hwt hX0
    hwsup hwhol hℓc hℓ hL₀
  exact ⟨hvc, hvsup.trans_lt ENNReal.ofReal_lt_top, hvL⟩

/-- The first estimate at one legal centre, after the chart, the Neumann form, slab regularity,
the affine bridge and the normalized data have been instantiated. -/
theorem section3_first_estimate_core {n : ℕ} {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {γ₀ γ R CA KL κ Nx r : ℝ} (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) (hCA : 0 < CA) (hκ : 0 < κ)
    (hκKL : κ ≤ KL) (hNx : 0 < Nx) (hr : 0 < r) (hrR : r ≤ R / 2)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (u u' : ↥(Sobolev.h1_subspace W)) {Δ m m₀ A₀ B₀ : ℝ} (hΔ : 0 ≤ Δ) {G J D : ℝ≥0∞}
    (hu' : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      u'.val.fst x = u.val.fst x - (B₀ + inner ℝ (0 : EuclideanSpace ℝ (Fin (n - 1)))
        (Q (x - a)).fst + A₀ * (Q (x - a)).snd))
    {P P₁ N₂ N : Set (EuclideanSpace ℝ (Fin n))} (hPo : IsOpen P)
    (hP0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ P)
    (hP₁P : P₁ ⊆ P) (hN₂o : IsOpen N₂) (hNN₂ : N ⊆ N₂)
    (hN₂W : N₂ ⊆ (W : Set (EuclideanSpace ℝ (Fin n))))
    (hvert : ∀ x ∈ N₂, |B₀ - m + A₀ * (Q (x - a)).snd| ≤ CA * r ^ 2 * Δ)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbij : Set.BijOn Ψ P N₂) (hbij₁ : Set.BijOn Ψ P₁ N) (hΨc : ContDiffOn ℝ 1 Ψ P)
    (hdet : ∀ z ∈ P, κ * r ^ n ≤ |LinearMap.det (fderiv ℝ Ψ z).toLinearMap| ∧
      |LinearMap.det (fderiv ℝ Ψ z).toLinearMap| ≤ KL * r ^ n)
    (hDlip : ∀ z ∈ P, ∀ w ∈ P,
      ‖r⁻¹ • fderiv ℝ Ψ z - r⁻¹ • fderiv ℝ Ψ w‖ ≤ KL * ‖z - w‖)
    {Ψi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΨic : ContDiffOn ℝ 1 Ψi N₂)
    (hleft : ∀ z ∈ P, Ψi (Ψ z) = z) (hright : ∀ x ∈ N₂, Ψ (Ψi x) = x)
    (hDinv : ∀ x ∈ N₂, ‖fderiv ℝ Ψi x‖ ≤ KL / r)
    (hlip : ∀ x ∈ N₂, ∀ y ∈ N₂, ‖Ψi x - Ψi y‖ ≤ KL / r * ‖x - y‖)
    (hwL2 : MemLp (fun z => u'.val.fst (Ψ z)) 2 (volume.restrict P))
    {wt : EuclideanSpace ℝ (Fin n) → ℝ} (hwt : ContDiffOn ℝ 1 wt P)
    (hwtae : wt =ᵐ[volume.restrict P] fun z => u'.val.fst (Ψ z))
    (hwtb : section3SupNorm P₁ (fderiv ℝ wt) + section3HolderSeminorm β P₁ (fderiv ℝ wt) ≤
      ENNReal.ofReal Nx * (D + section3AverageL2 P (fun z => u'.val.fst (Ψ z))))
    (hDtop : D ≠ ⊤)
    (hD : D ≤ ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J) +
      ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J))
    (hA : γ * |A₀| ≤ CA * Δ)
    (hc6 : ENNReal.ofReal (r * Δ) ≤ ENNReal.ofReal CA * (J + ENNReal.ofReal (r ^ (β : ℝ)) * G))
    (hc7 : ENNReal.ofReal |m - m₀| ≤ ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 v N₂ ∧
      v =ᵐ[volume.restrict N₂] u.val.fst ∧
      section3SupNorm N (fderiv ℝ v) < (⊤ : ℝ≥0∞) ∧
      ENNReal.ofReal r * section3SupNorm N (fderiv ℝ v) +
          ENNReal.ofReal (r ^ (1 + (β : ℝ))) * section3HolderSeminorm β N (fderiv ℝ v) ≤
        ENNReal.ofReal ((KL ^ (β : ℝ) * KL + KL ^ 4 + 3 * KL) *
            (Nx * (2 * CA + KL / κ * (1 + CA * (R / 2) * CA + CA))) + 3 * (CA / γ₀ * CA)) *
          (section3AverageL2 N₂ (fun x => u.val.fst x - m₀) + J +
            ENNReal.ofReal (r ^ (β : ℝ)) * G) := by
  obtain ⟨ℓ, hℓx⟩ : ∃ ℓ : EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ x, ℓ x = B₀ + A₀ * (Q (x - a)).snd := ⟨_, fun _ => rfl⟩
  obtain ⟨L₀, hL₀, hℓ, hℓc⟩ := section3_first_estimate_vertical_affine Q a B₀ A₀ ℓ hℓx
  obtain ⟨hmaps, X, hXtop, hXdef, hvc, hvsup, hvL⟩ := section3_first_estimate_core_chain hβ0 hβ1
    (hκ.trans_le hκKL) hr hPo hP0 hP₁P hN₂o hNN₂ hbij hbij₁ hΨc hDlip hΨic hleft hright hDinv
    hlip hwL2 hwt hDtop hwtb hℓc hℓ hL₀
  exact ⟨fun x => wt (Ψi x) + ℓ x, hvc,
    section3_first_estimate_core_ae a Q u u' hu' hPo hN₂o hN₂W hΨc hmaps hright hwtae hℓx,
    hvsup,
    section3_first_estimate_core_bound hγ₀ hγ hCA hκ hκKL hNx hr hrR a Q hWb u u' hΔ hu' hPo
      hN₂o ⟨Ψ 0, hbij.mapsTo hP0⟩ hN₂W hvert hbij hΨc hdet hwL2 hℓc.continuous hℓx hXtop hXdef
      hvL hD hA hc6 hc7⟩

end PaperFormalization.Internal

end
