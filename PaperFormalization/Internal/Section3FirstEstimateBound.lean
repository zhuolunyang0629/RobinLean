module

public import PaperFormalization.Internal.Section3FirstEstimateData
public import PaperFormalization.Internal.Section3FirstEstimateAvg
public import PaperFormalization.Internal.Section3FirstEstimateChainBasic
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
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

/-! # Section 3 first estimate at one legal centre: data size, a.e. equality and the final bound

The rescaled data size `D` of the Neumann form, the a.e. agreement of the pushed-forward
representative with `u`, and the constant bookkeeping of the first estimate at a fixed centre. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- The rescaled data size `D` of the new data: bound and finiteness (from clause 5 of the normalized data). -/
theorem section3_first_estimate_D_le {d : ℕ} (β : ℝ≥0) {R r CA : ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {gNew gt : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    {G J : ℝ≥0∞} (hr : 0 < r) (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hagree : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, gNew i t = gt i t)
    (hc5 : ∀ i, section3SupNorm (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) ≤
      ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J))
    (hG : G ≠ ⊤) (hJ : J ≠ ⊤) :
    (∑ i : Fin 2, (section3SupNorm (Metric.ball 0 2) (fun z' => gNew i (ξ + r • z')) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z' => gNew i (ξ + r • z')))) ≤
      ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J) +
        ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J) ∧
    (∑ i : Fin 2, (section3SupNorm (Metric.ball 0 2) (fun z' => gNew i (ξ + r • z')) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z' => gNew i (ξ + r • z')))) ≠ ⊤ := by
  have hmem : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, ξ + r • z ∈ Metric.ball 0 R := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    rw [Metric.mem_ball, dist_zero_right] at hz
    nlinarith
  have hi : ∀ i, section3SupNorm (Metric.ball 0 2) (fun z' => gNew i (ξ + r • z')) +
      section3HolderSeminorm β (Metric.ball 0 2) (fun z' => gNew i (ξ + r • z')) ≤
      ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J) := by
    intro i
    have hag : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
        gNew i (ξ + r • z) = gt i (ξ + r • z) := fun z hz => hagree i _ (hmem z hz)
    rw [section3_first_estimate_supNorm_congr hag, section3_first_estimate_holderSeminorm_congr β hag]
    exact hc5 i
  have hle : (∑ i : Fin 2, (section3SupNorm (Metric.ball 0 2) (fun z' => gNew i (ξ + r • z')) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z' => gNew i (ξ + r • z')))) ≤
      ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J) +
        ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J) := by
    rw [Fin.sum_univ_two]
    exact add_le_add (hi 0) (hi 1)
  refine ⟨hle, ne_top_of_le_ne_top ?_ hle⟩
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG, hJ⟩),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG, hJ⟩)⟩

/-- First estimate, a.e. equality: the pushed-forward representative agrees with `u` a.e. on `N₂`. -/
theorem section3_first_estimate_core_ae {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (u u' : ↥(Sobolev.h1_subspace W)) {A₀ B₀ : ℝ}
    (hu' : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      u'.val.fst x = u.val.fst x - (B₀ + inner ℝ (0 : EuclideanSpace ℝ (Fin (n - 1)))
        (Q (x - a)).fst + A₀ * (Q (x - a)).snd))
    {P N₂ : Set (EuclideanSpace ℝ (Fin n))} (hPo : IsOpen P) (hN₂o : IsOpen N₂)
    (hN₂W : N₂ ⊆ (W : Set (EuclideanSpace ℝ (Fin n))))
    {Ψ Ψi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΨc : ContDiffOn ℝ 1 Ψ P)
    (hmaps : ∀ x ∈ N₂, Ψi x ∈ P) (hright : ∀ x ∈ N₂, Ψ (Ψi x) = x)
    {wt : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwtae : wt =ᵐ[volume.restrict P] fun z => u'.val.fst (Ψ z))
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓx : ∀ x, ℓ x = B₀ + A₀ * (Q (x - a)).snd) :
    (fun x => wt (Ψi x) + ℓ x) =ᵐ[volume.restrict N₂] u.val.fst := by
  have h1 := section3_first_estimate_ae_comp hPo.measurableSet hN₂o.measurableSet
    (hΨc.differentiableOn (by norm_num)) hmaps hright hwtae
  have h2 : ∀ᵐ x ∂volume.restrict N₂, u'.val.fst x = u.val.fst x -
      (B₀ + inner ℝ (0 : EuclideanSpace ℝ (Fin (n - 1))) (Q (x - a)).fst +
        A₀ * (Q (x - a)).snd) :=
    ae_restrict_of_ae_restrict_of_subset hN₂W hu'
  filter_upwards [h1, h2] with x hx1 hx2
  have hx1' : wt (Ψi x) = u'.val.fst x := hx1
  show wt (Ψi x) + ℓ x = u.val.fst x
  rw [hx1', hx2, hℓx]
  simp only [inner_zero_left, add_zero]
  ring

/-- First estimate, the bound: constant bookkeeping from the chain-rule bound, the slab estimate, the chart
comparison of averaged L² norms and the normalized data. -/
theorem section3_first_estimate_core_bound {n : ℕ}
    {γ₀ γ R CA KL κ Nx r : ℝ} (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) (hCA : 0 < CA) (hκ : 0 < κ)
    (hκKL : κ ≤ KL) (hNx : 0 < Nx) (hr : 0 < r) (hrR : r ≤ R / 2) {β : ℝ≥0}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (u u' : ↥(Sobolev.h1_subspace W)) {Δ m m₀ A₀ B₀ : ℝ} (hΔ : 0 ≤ Δ) {G J D X L : ℝ≥0∞}
    (hu' : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      u'.val.fst x = u.val.fst x - (B₀ + inner ℝ (0 : EuclideanSpace ℝ (Fin (n - 1)))
        (Q (x - a)).fst + A₀ * (Q (x - a)).snd))
    {P N₂ : Set (EuclideanSpace ℝ (Fin n))} (hPo : IsOpen P) (hN₂o : IsOpen N₂)
    (hN₂ne : N₂.Nonempty) (hN₂W : N₂ ⊆ (W : Set (EuclideanSpace ℝ (Fin n))))
    (hvert : ∀ x ∈ N₂, |B₀ - m + A₀ * (Q (x - a)).snd| ≤ CA * r ^ 2 * Δ)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbij : Set.BijOn Ψ P N₂) (hΨc : ContDiffOn ℝ 1 Ψ P)
    (hdet : ∀ z ∈ P, κ * r ^ n ≤ |LinearMap.det (fderiv ℝ Ψ z).toLinearMap| ∧
      |LinearMap.det (fderiv ℝ Ψ z).toLinearMap| ≤ KL * r ^ n)
    (hwL2 : MemLp (fun z => u'.val.fst (Ψ z)) 2 (volume.restrict P))
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓc : Continuous ℓ)
    (hℓx : ∀ x, ℓ x = B₀ + A₀ * (Q (x - a)).snd)
    (hXtop : X ≠ ⊤)
    (hXdef : X = ENNReal.ofReal Nx * (D + section3AverageL2 P (fun z => u'.val.fst (Ψ z))))
    (hvL : L ≤ ENNReal.ofReal (X.toReal * (KL ^ (β : ℝ) * KL + KL ^ 4 + 3 * KL) +
      3 * (r * |A₀|)))
    (hD : D ≤ ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J) +
      ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J))
    (hA : γ * |A₀| ≤ CA * Δ)
    (hc6 : ENNReal.ofReal (r * Δ) ≤ ENNReal.ofReal CA * (J + ENNReal.ofReal (r ^ (β : ℝ)) * G))
    (hc7 : ENNReal.ofReal |m - m₀| ≤ ENNReal.ofReal CA * (ENNReal.ofReal (r ^ (β : ℝ)) * G)) :
    L ≤ ENNReal.ofReal ((KL ^ (β : ℝ) * KL + KL ^ 4 + 3 * KL) *
          (Nx * (2 * CA + KL / κ * (1 + CA * (R / 2) * CA + CA))) + 3 * (CA / γ₀ * CA)) *
        (section3AverageL2 N₂ (fun x => u.val.fst x - m₀) + J +
          ENNReal.ofReal (r ^ (β : ℝ)) * G) := by
  have hKL : 0 < KL := hκ.trans_le hκKL
  have hN₂m : MeasurableSet N₂ := hN₂o.measurableSet
  have hvolN₂ : volume N₂ ≠ 0 := (hN₂o.measure_pos volume hN₂ne).ne'
  have hvolN₂T : volume N₂ ≠ ⊤ :=
    ((measure_mono hN₂W).trans_lt hWb.measure_lt_top).ne
  have hu'm : AEStronglyMeasurable (fun x => u'.val.fst x) (volume.restrict N₂) :=
    (Lp.aestronglyMeasurable u'.val.fst).mono_measure (Measure.restrict_mono hN₂W le_rfl)
  have havg2 : section3AverageL2 P (fun z => u'.val.fst (Ψ z)) ≤
      ENNReal.ofReal (KL / κ) * section3AverageL2 N₂ (fun x => u'.val.fst x) :=
    section3_first_estimate_avg_chart hκ hκKL hr hPo hbij hΨc hdet (fun x => u'.val.fst x)
      hwL2.aestronglyMeasurable hu'm
  have hφm : AEStronglyMeasurable (fun x => ℓ x - m₀) (volume.restrict N₂) :=
    (hℓc.sub continuous_const).aestronglyMeasurable
  have hshift := section3_first_estimate_averageL2_sub_le N₂ hvolN₂ hvolN₂T
    (fun x => u'.val.fst x) (fun x => u.val.fst x - m₀) (fun x => ℓ x - m₀)
    (CA * r ^ 2 * Δ + |m - m₀|) hφm
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hN₂W hu'] with x hx
      show u'.val.fst x = (u.val.fst x - m₀) - (ℓ x - m₀)
      rw [hx, hℓx]
      simp only [inner_zero_left, add_zero]
      ring)
    (by
      filter_upwards [ae_restrict_mem hN₂m] with x hx
      show |ℓ x - m₀| ≤ CA * r ^ 2 * Δ + |m - m₀|
      have h1 := hvert x hx
      have h2 : ℓ x - m₀ = (B₀ - m + A₀ * (Q (x - a)).snd) + (m - m₀) := by
        rw [hℓx]; ring
      rw [h2]
      exact (abs_add_le _ _).trans (by linarith))
  have hR2 : 0 ≤ CA * (R / 2) := mul_nonneg hCA.le (by linarith)
  have hb : ENNReal.ofReal (CA * r ^ 2 * Δ + |m - m₀|) ≤
      ENNReal.ofReal (CA * (R / 2)) * ENNReal.ofReal (r * Δ) + ENNReal.ofReal |m - m₀| := by
    rw [← ENNReal.ofReal_mul hR2, ← ENNReal.ofReal_add (mul_nonneg hR2 (by positivity))
      (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have : CA * r ^ 2 * Δ ≤ CA * (R / 2) * (r * Δ) := by
      have h1 : CA * r ^ 2 * Δ = CA * r * (r * Δ) := by ring
      rw [h1]
      gcongr
    linarith
  have hrA : ENNReal.ofReal (r * |A₀|) ≤ ENNReal.ofReal (CA / γ₀) * ENNReal.ofReal (r * Δ) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : γ₀ * |A₀| ≤ CA * Δ :=
      (mul_le_mul_of_nonneg_right hγ (abs_nonneg _)).trans hA
    have h2 : |A₀| ≤ CA / γ₀ * Δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ₀]
      linarith
    calc r * |A₀| ≤ r * (CA / γ₀ * Δ) := by gcongr
      _ = CA / γ₀ * (r * Δ) := by ring
  exact section3_first_estimate_combine (by positivity) hNx.le hCA.le (by positivity) hR2
    (by positivity) (by positivity) hXtop hvL hXdef hD havg2 hshift hb hc6 hc7 hrA

end PaperFormalization.Internal

end
