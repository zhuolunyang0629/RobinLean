module

public import PaperFormalization.Internal.Section4FlatteningRegularity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

set_option autoImplicit false
@[expose] public section

open scoped Topology

namespace PaperFormalization.Internal

noncomputable def section4FlatteningMapDerivative {n : ℕ} (ε : ℝ)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (y : Section4FlatteningE n) :
    Section4FlatteningE n →L[ℝ] Section4FlatteningE n := by
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let t := pL y
  let d := section4FlatteningDelta ε h₀ h₁ t
  let r := (qL y + ε) / (2 * ε)
  let D₀ := fderiv ℝ h₀ t
  let D₁ := fderiv ℝ h₁ t
  let Dδ := D₀.comp pL - D₁.comp pL
  let Dr := (2 * ε)⁻¹ • qL
  let Dv := D₁.comp pL + (d • Dr + r • Dδ)
  exact Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (lp.comp (pL.prod Dv))

theorem section4FlatteningMap_fderiv {n : ℕ} {ε R c₁ c₂ : ℝ}
    (_hε : 0 < ε) (_hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (h₀C2 : ContDiffOn ℝ 2 h₀ (Metric.ball 0 R))
    (h₁C2 : ContDiffOn ℝ 2 h₁ (Metric.ball 0 R))
    (_hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {y : Section4FlatteningE n} (hy : y ∈ section4FlatteningY Q ε R) :
    fderiv ℝ (section4FlatteningMap ε h₀ h₁ a Q) y =
      section4FlatteningMapDerivative ε h₀ h₁ Q y := by
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let t := pL y
  let d := section4FlatteningDelta ε h₀ h₁ t
  let r := (qL y + ε) / (2 * ε)
  let D₀ := fderiv ℝ h₀ t
  let D₁ := fderiv ℝ h₁ t
  let Dδ := D₀.comp pL - D₁.comp pL
  let Dr := (2 * ε)⁻¹ • qL
  let Dv := D₁.comp pL + (d • Dr + r • Dδ)
  have hpcoord (z : Section4FlatteningE n) : pL z = (Q z).fst := by simp [pL]
  have hqcoord (z : Section4FlatteningE n) : qL z = (Q z).snd := by simp [qL]
  have ht : t ∈ Metric.ball 0 R := by
    have hy' := hy
    simp only [section4FlatteningY, Set.mem_ofPred_eq] at hy'
    rw [Metric.mem_ball, dist_zero_right]
    simpa [t, hpcoord] using hy'.1
  have h₀diff : DifferentiableAt ℝ h₀ t :=
    (h₀C2.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by decide)
  have h₁diff : DifferentiableAt ℝ h₁ t :=
    (h₁C2.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by decide)
  have hp : HasFDerivAt (fun z : Section4FlatteningE n => pL z) pL y := pL.hasFDerivAt
  have hq : HasFDerivAt (fun z : Section4FlatteningE n => qL z) qL y := qL.hasFDerivAt
  have h₀at : HasFDerivAt h₀ D₀ t := by simpa [D₀] using h₀diff.hasFDerivAt
  have h₁at : HasFDerivAt h₁ D₁ t := by simpa [D₁] using h₁diff.hasFDerivAt
  have h₀p : HasFDerivAt (fun z => h₀ (pL z)) (D₀.comp pL) y := by
    simpa [D₀, t, Function.comp_def] using h₀at.comp y hp
  have h₁p : HasFDerivAt (fun z => h₁ (pL z)) (D₁.comp pL) y := by
    simpa [D₁, t, Function.comp_def] using h₁at.comp y hp
  have hδ : HasFDerivAt (fun z : Section4FlatteningE n => section4FlatteningDelta ε h₀ h₁ (pL z)) Dδ y := by
    have hsum := (hasFDerivAt_const ε y).add h₀p
    have hsub := hsum.sub h₁p
    change HasFDerivAt
      ((fun _ : Section4FlatteningE n => ε) + (fun z => h₀ (pL z)) - (fun z => h₁ (pL z))) Dδ y
    simpa [Dδ, D₀, D₁, t] using hsub
  have hqplus : HasFDerivAt (fun z => qL z + ε) qL y := hq.add_const ε
  have hr : HasFDerivAt (fun z => (qL z + ε) / (2 * ε)) Dr y := by
    convert hqplus.const_smul ((2 * ε)⁻¹) using 1
    · ext z
      simp only [div_eq_mul_inv, Pi.smul_apply, smul_eq_mul]
      ring
  have hmul := hδ.mul hr
  have hbase := (hasFDerivAt_const (-ε / 2) y).add h₁p
  have hver : HasFDerivAt
      (fun z => -ε / 2 + h₁ (pL z) +
        section4FlatteningDelta ε h₀ h₁ (pL z) * ((qL z + ε) / (2 * ε))) Dv y := by
    convert hbase.add hmul using 1
    all_goals
      ext z
      simp [Dv, Dδ, d, r, Dr, D₀, D₁, t, section4FlatteningDelta]
  have hpair := hp.prodMk hver
  have hlp : HasFDerivAt (fun z => lp (pL z, -ε / 2 + h₁ (pL z) +
        section4FlatteningDelta ε h₀ h₁ (pL z) * ((qL z + ε) / (2 * ε))))
      (lp.comp (pL.prod Dv)) y := by
    have hlin : HasFDerivAt (fun u : Section4FlatteningE (n - 1) × ℝ => lp u) lp
        (pL y, -ε / 2 + h₁ (pL y) +
          section4FlatteningDelta ε h₀ h₁ (pL y) * ((qL y + ε) / (2 * ε))) := lp.hasFDerivAt
    exact hlin.comp y hpair
  have houter : HasFDerivAt (fun u => Q.symm u)
      Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (lp (pL y, -ε / 2 + h₁ (pL y) +
        section4FlatteningDelta ε h₀ h₁ (pL y) * ((qL y + ε) / (2 * ε)))) :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hX := (houter.comp y hlp).const_add a
  change fderiv ℝ (fun u => a + Q.symm (WithLp.toLp 2
      ((Q u).fst, -ε / 2 + h₁ (Q u).fst +
        section4FlatteningDelta ε h₀ h₁ (Q u).fst * (((Q u).snd + ε) / (2 * ε))))) y = _
  rw [fderiv_const_add]
  simpa [section4FlatteningMapDerivative, pL, qL, lp, t, d, r, D₀, D₁, Dδ, Dr, Dv,
    fderiv_const_add] using hX.fderiv



end PaperFormalization.Internal
