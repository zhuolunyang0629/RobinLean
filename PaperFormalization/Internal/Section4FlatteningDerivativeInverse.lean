module

public import PaperFormalization.Internal.Section4FlatteningDerivative
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

set_option autoImplicit false
@[expose] public section

open scoped Topology

namespace PaperFormalization.Internal

noncomputable def section4FlatteningInvDerivative {n : ℕ} (ε : ℝ)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (x : Section4FlatteningE n) :
    Section4FlatteningE n →L[ℝ] Section4FlatteningE n := by
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let t := pL (x - a)
  let d := section4FlatteningDelta ε h₀ h₁ t
  let A := qL (x - a) + ε / 2 - h₁ t
  let D₀ := fderiv ℝ h₀ t
  let D₁ := fderiv ℝ h₁ t
  let Dδ := D₀.comp pL - D₁.comp pL
  let DA := qL - D₁.comp pL
  let Di := (ContinuousLinearMap.toSpanSingleton ℝ (-(d ^ 2)⁻¹)).comp Dδ
  let Dfrac := A • Di + d⁻¹ • DA
  let Dv := (2 * ε) • Dfrac
  exact Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (lp.comp (pL.prod Dv))

theorem section4FlatteningInv_fderiv {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (h₀C2 : ContDiffOn ℝ 2 h₀ (Metric.ball 0 R))
    (h₁C2 : ContDiffOn ℝ 2 h₁ (Metric.ball 0 R))
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {x : Section4FlatteningE n} (hx : x ∈ section4FlatteningW a Q ε R h₀ h₁) :
    fderiv ℝ (section4FlatteningInv ε h₀ h₁ a Q) x =
      section4FlatteningInvDerivative ε h₀ h₁ a Q x := by
  let pL : Section4FlatteningE n →L[ℝ] Section4FlatteningE (n - 1) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let qL : Section4FlatteningE n →L[ℝ] ℝ :=
    (WithLp.sndL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let lp : Section4FlatteningE (n - 1) × ℝ →L[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap
  let t := pL (x - a)
  let s := qL (x - a)
  let d := section4FlatteningDelta ε h₀ h₁ t
  let A := s + ε / 2 - h₁ t
  let D₀ := fderiv ℝ h₀ t
  let D₁ := fderiv ℝ h₁ t
  let Dδ := D₀.comp pL - D₁.comp pL
  let DA := qL - D₁.comp pL
  let Di := (ContinuousLinearMap.toSpanSingleton ℝ (-(d ^ 2)⁻¹)).comp Dδ
  let Dfrac := A • Di + d⁻¹ • DA
  let Dv := (2 * ε) • Dfrac
  let pFun : Section4FlatteningE n → Section4FlatteningE (n - 1) := fun z => pL (z - a)
  let qFun : Section4FlatteningE n → ℝ := fun z => qL (z - a)
  have hx' := hx
  simp only [section4FlatteningW, PaperFormalization.Section3.section3GapSet,
    section4FlatteningPair_zero, section4FlatteningPair_one, Set.mem_ofPred_eq,
    Set.mem_univ, true_and] at hx'
  rcases hx' with ⟨ht, _, _, _⟩
  have ht' : ‖t‖ < R := by simpa [t, pL] using ht
  have htball : t ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact ht'
  have hδpos : 0 < d := by
    dsimp [d]
    exact (section4FlatteningDelta_lower_bound hε hc₁ h₀ h₁ hgeom htball).2
  have h₀diff : DifferentiableAt ℝ h₀ t :=
    (h₀C2.contDiffAt (Metric.isOpen_ball.mem_nhds htball)).differentiableAt (by decide)
  have h₁diff : DifferentiableAt ℝ h₁ t :=
    (h₁C2.contDiffAt (Metric.isOpen_ball.mem_nhds htball)).differentiableAt (by decide)
  have hsub : HasFDerivAt (fun z : Section4FlatteningE n => z - a)
      (ContinuousLinearMap.id ℝ _) x := by
    simpa using (hasFDerivAt_id x).sub_const a
  have hp0 : HasFDerivAt (fun z : Section4FlatteningE n => pL (z - a)) pL x := by
    simpa [Function.comp_def] using pL.hasFDerivAt.comp x hsub
  have hq0 : HasFDerivAt (fun z : Section4FlatteningE n => qL (z - a)) qL x := by
    simpa [Function.comp_def] using qL.hasFDerivAt.comp x hsub
  have h₀at : HasFDerivAt h₀ D₀ t := by simpa [D₀] using h₀diff.hasFDerivAt
  have h₁at : HasFDerivAt h₁ D₁ t := by simpa [D₁] using h₁diff.hasFDerivAt
  have h₀p : HasFDerivAt (fun z => h₀ (pFun z)) (D₀.comp pL) x := by
    simpa [pFun, D₀, t, Function.comp_def] using h₀at.comp x hp0
  have h₁p : HasFDerivAt (fun z => h₁ (pFun z)) (D₁.comp pL) x := by
    simpa [pFun, D₁, t, Function.comp_def] using h₁at.comp x hp0
  have hδ : HasFDerivAt (fun z : Section4FlatteningE n =>
      section4FlatteningDelta ε h₀ h₁ (pFun z)) Dδ x := by
    have hsum := (hasFDerivAt_const ε x).add h₀p
    have hsub' := hsum.sub h₁p
    change HasFDerivAt
      ((fun _ : Section4FlatteningE n => ε) + (fun z => h₀ (pFun z)) -
        (fun z => h₁ (pFun z))) Dδ x
    simpa [Dδ, D₀, D₁, t] using hsub'
  have hA : HasFDerivAt
      (fun z : Section4FlatteningE n => qFun z + ε / 2 - h₁ (pFun z)) DA x := by
    have hsum := hq0.add_const (ε / 2)
    have hsub' := hsum.sub h₁p
    convert hsub' using 1
    all_goals
      ext z
      simp [DA, D₁, t, pFun, qFun]
  have hδne : d ≠ 0 := ne_of_gt hδpos
  have hinvBase : HasFDerivAt Inv.inv
      (ContinuousLinearMap.toSpanSingleton ℝ (-(d ^ 2)⁻¹)) d := hasFDerivAt_inv hδne
  have hinv : HasFDerivAt (fun z : Section4FlatteningE n =>
      (section4FlatteningDelta ε h₀ h₁ (pFun z))⁻¹) Di x := by
    convert hinvBase.comp x hδ using 1
    all_goals
      ext z
      simp [Di, d]
  have hfrac : HasFDerivAt
      (fun z : Section4FlatteningE n =>
        (qFun z + ε / 2 - h₁ (pFun z)) *
          (section4FlatteningDelta ε h₀ h₁ (pFun z))⁻¹) Dfrac x := by
    convert hA.mul hinv using 1
    all_goals
      ext z
      simp [Dfrac, Di, A, d, t, Dδ, D₀, D₁, DA, pFun, qFun,
        section4FlatteningDelta]
  have hscale := hfrac.const_smul (2 * ε)
  have hver : HasFDerivAt
      (fun z : Section4FlatteningE n => -ε + (2 * ε) •
        ((qFun z + ε / 2 - h₁ (pFun z)) *
          (section4FlatteningDelta ε h₀ h₁ (pFun z))⁻¹)) Dv x := by
    simpa [Dv] using hscale.const_add (-ε)
  have hpair := hp0.prodMk hver
  have hlp : HasFDerivAt (fun z => lp (pFun z,
      -ε + (2 * ε) • ((qFun z + ε / 2 - h₁ (pFun z)) *
        (section4FlatteningDelta ε h₀ h₁ (pFun z))⁻¹)))
      (lp.comp (pL.prod Dv)) x := by
    have hlin : HasFDerivAt (fun u : Section4FlatteningE (n - 1) × ℝ => lp u) lp
        (pFun x, -ε + (2 * ε) • ((qFun x + ε / 2 - h₁ (pFun x)) *
          (section4FlatteningDelta ε h₀ h₁ (pFun x))⁻¹)) := lp.hasFDerivAt
    exact hlin.comp x hpair
  have houter : HasFDerivAt (fun u => Q.symm u)
      Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (lp (pFun x, -ε + (2 * ε) • ((qFun x + ε / 2 - h₁ (pFun x)) *
        (section4FlatteningDelta ε h₀ h₁ (pFun x))⁻¹))) :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hX := houter.comp x hlp
  change fderiv ℝ (fun z => Q.symm (WithLp.toLp 2
      (pFun z, 2 * ε * ((qFun z + ε / 2 - h₁ (pFun z)) /
        section4FlatteningDelta ε h₀ h₁ (pFun z)) - ε))) x = _
  have hfun : (fun z => Q.symm (WithLp.toLp 2
      (pFun z, 2 * ε * ((qFun z + ε / 2 - h₁ (pFun z)) /
        section4FlatteningDelta ε h₀ h₁ (pFun z)) - ε))) =
      (fun z => Q.symm (WithLp.toLp 2
        (pFun z, -ε + (2 * ε) • ((qFun z + ε / 2 - h₁ (pFun z)) *
          (section4FlatteningDelta ε h₀ h₁ (pFun z))⁻¹)))) := by
    funext z
    congr 1
    simp only [div_eq_mul_inv, smul_eq_mul]
    ring_nf
  rw [hfun]
  simpa [section4FlatteningInvDerivative, pL, qL, lp, t, s, d, A, D₀, D₁,
    Dδ, DA, Di, Dfrac, Dv, pFun, qFun, Function.comp_def] using hX.fderiv



end PaperFormalization.Internal
