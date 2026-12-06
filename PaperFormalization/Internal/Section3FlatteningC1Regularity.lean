module

public import PaperFormalization.Internal.Section4FlatteningTransport
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

set_option autoImplicit false
@[expose] public section

open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section3C1FlatteningMap_contDiffOn {n : ℕ} {ε R : ℝ}
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (h₀C1 : ContDiffOn ℝ 1 h₀ (Metric.ball 0 R))
    (h₁C1 : ContDiffOn ℝ 1 h₁ (Metric.ball 0 R))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    ContDiffOn ℝ 1 (section4FlatteningMap ε h₀ h₁ a Q) (section4FlatteningY Q ε R) := by
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let p : Section4FlatteningE n → Section4FlatteningE (n - 1) := pL
  let q : Section4FlatteningE n → ℝ := qL
  have hp : ContDiff ℝ 1 p := by exact pL.contDiff
  have hq : ContDiff ℝ 1 q := by exact qL.contDiff
  have hpmap : Set.MapsTo p (section4FlatteningY Q ε R) (Metric.ball 0 R) := by
    intro y hy
    simp only [section4FlatteningY, Set.mem_ofPred_eq] at hy
    rw [Metric.mem_ball, dist_zero_right]
    simpa [p, pL] using hy.1
  have h₀p : ContDiffOn ℝ 1 (fun y => h₀ (p y)) (section4FlatteningY Q ε R) := by
    exact ContDiffOn.comp h₀C1 hp.contDiffOn hpmap
  have h₁p : ContDiffOn ℝ 1 (fun y => h₁ (p y)) (section4FlatteningY Q ε R) := by
    exact ContDiffOn.comp h₁C1 hp.contDiffOn hpmap
  have hδp : ContDiffOn ℝ 1
      (fun y => section4FlatteningDelta ε h₀ h₁ (p y)) (section4FlatteningY Q ε R) := by
    change ContDiffOn ℝ 1 (fun y => ε + h₀ (p y) - h₁ (p y)) _
    exact ContDiffOn.sub (ContDiffOn.add contDiffOn_const h₀p) h₁p
  have hratio : ContDiffOn ℝ 1
      (fun y => (q y + ε) / (2 * ε)) (section4FlatteningY Q ε R) := by
    exact ContDiffOn.div_const (ContDiffOn.add hq.contDiffOn contDiffOn_const) _
  have hver : ContDiffOn ℝ 1
      (fun y => -ε / 2 + h₁ (p y) +
        section4FlatteningDelta ε h₀ h₁ (p y) * ((q y + ε) / (2 * ε)))
      (section4FlatteningY Q ε R) := by
    exact ContDiffOn.add (ContDiffOn.add contDiffOn_const h₁p)
      (ContDiffOn.mul hδp hratio)
  let coord : Section4FlatteningE n → Section4FlatteningE (n - 1) × ℝ := fun y =>
    (p y, -ε / 2 + h₁ (p y) + section4FlatteningDelta ε h₀ h₁ (p y) *
      ((q y + ε) / (2 * ε)))
  have hcoord : ContDiffOn ℝ 1 coord (section4FlatteningY Q ε R) := by
    change ContDiffOn ℝ 1 (fun y => (p y,
      -ε / 2 + h₁ (p y) + section4FlatteningDelta ε h₀ h₁ (p y) *
        ((q y + ε) / (2 * ε)))) _
    exact ContDiffOn.prodMk hp.contDiffOn hver
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  have hlp : ContDiff ℝ 1 lp := lp.contDiff
  have hcoords : ContDiffOn ℝ 1 (fun y => lp (coord y)) (section4FlatteningY Q ε R) :=
    ContDiff.comp_contDiffOn hlp hcoord
  let outer : WithLp 2 (Section4FlatteningE (n - 1) × ℝ) → Section4FlatteningE n := fun w => a + Q.symm w
  have houter : ContDiff ℝ 1 outer := by
    have hsymm : ContDiff ℝ 1 (fun w : WithLp 2 (Section4FlatteningE (n - 1) × ℝ) => Q.symm w) :=
      Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    simpa [outer] using contDiff_const.add hsymm
  change ContDiffOn ℝ 1 (fun y => outer (lp (coord y))) (section4FlatteningY Q ε R)
  exact ContDiff.comp_contDiffOn (g := outer) houter hcoords

theorem section3C1FlatteningInv_contDiffOn {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (h₀C1 : ContDiffOn ℝ 1 h₀ (Metric.ball 0 R))
    (h₁C1 : ContDiffOn ℝ 1 h₁ (Metric.ball 0 R))
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    ContDiffOn ℝ 1 (section4FlatteningInv ε h₀ h₁ a Q)
      (section4FlatteningW a Q ε R h₀ h₁) := by
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let tau : Section4FlatteningE n → Section4FlatteningE n := fun x => x - a
  let p : Section4FlatteningE n → Section4FlatteningE (n - 1) := fun x => pL (tau x)
  let q : Section4FlatteningE n → ℝ := fun x => qL (tau x)
  have htau : ContDiff ℝ 1 tau := by fun_prop
  have hp : ContDiff ℝ 1 p := by
    exact pL.contDiff.comp htau
  have hq : ContDiff ℝ 1 q := by
    exact qL.contDiff.comp htau
  have hpmap : Set.MapsTo p (section4FlatteningW a Q ε R h₀ h₁) (Metric.ball 0 R) := by
    intro x hx
    simp only [section4FlatteningW, PaperFormalization.Section3.section3GapSet,
      section4FlatteningPair_zero, section4FlatteningPair_one, Set.mem_ofPred_eq,
      Set.mem_univ, true_and] at hx
    rw [Metric.mem_ball, dist_zero_right]
    simpa [p, pL, tau] using hx.1
  have h₀p : ContDiffOn ℝ 1 (fun x => h₀ (p x)) (section4FlatteningW a Q ε R h₀ h₁) := by
    exact ContDiffOn.comp h₀C1 hp.contDiffOn hpmap
  have h₁p : ContDiffOn ℝ 1 (fun x => h₁ (p x)) (section4FlatteningW a Q ε R h₀ h₁) := by
    exact ContDiffOn.comp h₁C1 hp.contDiffOn hpmap
  have hδp : ContDiffOn ℝ 1
      (fun x => section4FlatteningDelta ε h₀ h₁ (p x)) (section4FlatteningW a Q ε R h₀ h₁) := by
    change ContDiffOn ℝ 1 (fun x => ε + h₀ (p x) - h₁ (p x)) _
    exact ContDiffOn.sub (ContDiffOn.add contDiffOn_const h₀p) h₁p
  have hδpos : ∀ x ∈ section4FlatteningW a Q ε R h₀ h₁,
      0 < section4FlatteningDelta ε h₀ h₁ (p x) := by
    intro x hx
    exact (section4FlatteningDelta_lower_bound hε hc₁ h₀ h₁ hgeom (hpmap hx)).2
  have hδne : ∀ x ∈ section4FlatteningW a Q ε R h₀ h₁,
      section4FlatteningDelta ε h₀ h₁ (p x) ≠ 0 := by
    intro x hx
    exact ne_of_gt (hδpos x hx)
  have hnum : ContDiffOn ℝ 1
      (fun x => q x + ε / 2 - h₁ (p x)) (section4FlatteningW a Q ε R h₀ h₁) := by
    exact ContDiffOn.sub (ContDiffOn.add hq.contDiffOn contDiffOn_const) h₁p
  have hfrac : ContDiffOn ℝ 1
      (fun x => (q x + ε / 2 - h₁ (p x)) /
        section4FlatteningDelta ε h₀ h₁ (p x)) (section4FlatteningW a Q ε R h₀ h₁) :=
    ContDiffOn.div hnum hδp hδne
  let coord : Section4FlatteningE n → Section4FlatteningE (n - 1) × ℝ := fun x =>
    (p x, 2 * ε * ((q x + ε / 2 - h₁ (p x)) /
      section4FlatteningDelta ε h₀ h₁ (p x)) - ε)
  have hcoord : ContDiffOn ℝ 1 coord (section4FlatteningW a Q ε R h₀ h₁) := by
    change ContDiffOn ℝ 1 (fun x => (p x,
      2 * ε * ((q x + ε / 2 - h₁ (p x)) /
        section4FlatteningDelta ε h₀ h₁ (p x)) - ε)) _
    exact ContDiffOn.prodMk hp.contDiffOn
      (ContDiffOn.sub (ContDiffOn.mul contDiffOn_const hfrac) contDiffOn_const)
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  have hlp : ContDiff ℝ 1 lp := lp.contDiff
  have hcoords : ContDiffOn ℝ 1 (fun x => lp (coord x))
      (section4FlatteningW a Q ε R h₀ h₁) := ContDiff.comp_contDiffOn hlp hcoord
  let outer : WithLp 2 (Section4FlatteningE (n - 1) × ℝ) → Section4FlatteningE n := fun w => Q.symm w
  have houter : ContDiff ℝ 1 outer := by
    have hsymm : ContDiff ℝ 1 (fun w : WithLp 2 (Section4FlatteningE (n - 1) × ℝ) => Q.symm w) :=
      Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    simpa [outer] using hsymm
  change ContDiffOn ℝ 1 (fun x => outer (lp (coord x)))
    (section4FlatteningW a Q ε R h₀ h₁)
  exact ContDiff.comp_contDiffOn (g := outer) houter hcoords


end PaperFormalization.Internal
