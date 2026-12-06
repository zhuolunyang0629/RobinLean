module

public import PaperFormalization.Internal.Section4ReducedEquationAlgebra
public import PaperFormalization.Internal.Section4FibreAveraging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! # Section 4: average

Tangential tests of the local Robin relation and exact normalized fibre averages.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem section4Reduced_fibre_integral {d : ℕ} {ν : Measure ℝ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (δ k : ℝ)
    (p q : ℝ → EuclideanSpace ℝ (Fin d)) (hp : Integrable p ν) (hq : Integrable q ν) :
    (∫ z, k * L (δ • p z + q z) ∂ν) =
      L (δ • (k • ∫ z, p z ∂ν) + k • ∫ z, q z ∂ν) := by
  have hδ : Integrable (fun z => δ • p z) ν := hp.smul δ
  have hs : Integrable (fun z => δ • p z + q z) ν := hδ.add hq
  rw [integral_const_mul, L.integral_comp_comm hs,
    integral_add hδ hq, integral_smul]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem section4Reduced_cross_integrable {d : ℕ} {ε : ℝ}
    (_hε : 0 < ε) (u v : EuclideanSpace ℝ (Fin d))
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo (-ε) ε)) :
    IntegrableOn (fun z => f z • ((-2 * ε) • u - (z + ε) • v))
      (Set.Ioo (-ε) ε) := by
  have hz : IntegrableOn (fun z => (z + ε) * f z) (Set.Ioo (-ε) ε) := by
    apply hf.bdd_mul (by fun_prop) (c := 2 * ε)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hz.1])]
    linarith [hz.2]
  apply ((hf.smul_const ((-2 * ε) • u)).sub (hz.smul_const v)).congr
  filter_upwards [] with z
  simp only [Pi.sub_apply, smul_sub, smul_smul]
  rw [mul_comm (f z) (z + ε)]

theorem section4Reduced_ae_fibres {n : ℕ} {ε R : ℝ}
    (hε : 0 < ε)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (DV : E n → E n)
    (hDV : MemLp DV 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}))
    (h₀ h₁ : E (n - 1) → ℝ) :
    ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : E (n - 1)) R)),
      IntegrableOn (fun z => (Q (DV (Q.symm (WithLp.toLp 2 (t,z))))).fst)
        (Set.Ioo (-ε) ε) ∧
      IntegrableOn (fun z => (Q (DV (Q.symm (WithLp.toLp 2 (t,z))))).snd)
        (Set.Ioo (-ε) ε) ∧
      IntegrableOn (fun z => (Q (DV (Q.symm (WithLp.toLp 2 (t,z))))).snd •
        ((-2 * ε) • gradient h₁ t - (z + ε) • (gradient h₀ t - gradient h₁ t)))
        (Set.Ioo (-ε) ε) := by
  let B : Set (E (n - 1)) := Metric.ball 0 R
  let I : Set ℝ := Set.Ioo (-ε) ε
  let μ := volume.restrict B
  let ν := volume.restrict I
  let D := fun q : E (n - 1) × ℝ => Q (DV (Q.symm (WithLp.toLp 2 q)))
  have hC : MeasurableSet (B ×ˢ I) := Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
  have hDVprod : MemLp (fun q : E (n - 1) × ℝ => DV (Q.symm (WithLp.toLp 2 q)))
      2 (μ.prod ν) := by
    rw [Measure.prod_restrict]
    apply (memLp_fibreCoordinateEquiv_iff Q hC _).2
    rw [fibreCylinder_preimage]
    simpa [Function.comp_def, fibreCoordinateEquiv] using hDV
  have hD : MemLp D 2 (μ.prod ν) :=
    hDVprod.continuousLinearMap_comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure ν := by dsimp [ν, I]; infer_instance
  have hp := (hD.prodLp_fst.integrable (by norm_num)).prod_right_ae
  have hd := (hD.prodLp_snd.integrable (by norm_num)).prod_right_ae
  filter_upwards [hp, hd] with t hpt hdt
  exact ⟨hpt, hdt, section4Reduced_cross_integrable hε
    (gradient h₁ t) (gradient h₀ t - gradient h₁ t) hdt⟩

theorem section4Reduced_average_volume {n : ℕ} {ε R : ℝ}
    (hε : 0 < ε)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (DV : E n → E n)
    (hDV : MemLp DV 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}))
    (h₀ h₁ : E (n - 1) → ℝ) (μ : ℝ)
    (ψ : E (n - 1) → ℝ)
    (hInt : IntegrableOn (fun y => (2 * ε)⁻¹ * (fderiv ℝ ψ (Q y).fst)
      ((ε + h₀ (Q y).fst - h₁ (Q y).fst) • (Q (DV y)).fst + (Q (DV y)).snd •
        ((-2 * ε) • gradient h₁ (Q y).fst - ((Q y).snd + ε) •
          (gradient h₀ (Q y).fst - gradient h₁ (Q y).fst))))
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) :
    let p := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t,z))))).fst
    let d := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t,z))))).snd
    let c := fun t z => (-2 * ε) • gradient h₁ t -
      (z + ε) • (gradient h₀ t - gradient h₁ t)
    let Db := fun t => (2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, p t z
    let F := fun t => -((2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, d t z • c t z) -
      (h₀ t - h₁ t - μ * ‖t‖ ^ 2) • Db t
    Integrable (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t))
      (volume.restrict (Metric.ball 0 R)) ∧
    (∫ y in {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε},
      (2 * ε)⁻¹ * (fderiv ℝ ψ (Q y).fst)
        ((ε + h₀ (Q y).fst - h₁ (Q y).fst) • (Q (DV y)).fst + (Q (DV y)).snd •
          ((-2 * ε) • gradient h₁ (Q y).fst - ((Q y).snd + ε) •
            (gradient h₀ (Q y).fst - gradient h₁ (Q y).fst)))) =
    ∫ t in Metric.ball 0 R, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • Db t - F t) := by
  dsimp only
  let B : Set (E (n - 1)) := Metric.ball 0 R
  let I : Set ℝ := Set.Ioo (-ε) ε
  let ν := volume.restrict I
  let m := volume.restrict B
  let p := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t,z))))).fst
  let d := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t,z))))).snd
  let c := fun t z => (-2 * ε) • gradient h₁ t -
    (z + ε) • (gradient h₀ t - gradient h₁ t)
  let H := fun q : E (n - 1) × ℝ => (2 * ε)⁻¹ * (fderiv ℝ ψ q.1)
    ((ε + h₀ q.1 - h₁ q.1) • p q.1 q.2 + d q.1 q.2 • c q.1 q.2)
  have hprod : Integrable H (m.prod ν) := by
    rw [Measure.prod_restrict]
    apply (integrableOn_fibreCoordinateEquiv_iff Q H).2
    rw [fibreCylinder_preimage]
    simpa [H, p, d, c, Function.comp_def, fibreCoordinateEquiv] using hInt
  let J := fun t => (fderiv ℝ ψ t)
    ((ε + μ * ‖t‖ ^ 2) • ((2 * ε)⁻¹ • ∫ z in I, p t z) -
      (-((2 * ε)⁻¹ • ∫ z in I, d t z • c t z) -
        (h₀ t - h₁ t - μ * ‖t‖ ^ 2) • ((2 * ε)⁻¹ • ∫ z in I, p t z)))
  have hEq : (fun t => ∫ z, H (t,z) ∂ν) =ᵐ[m] J := by
    filter_upwards [section4Reduced_ae_fibres hε Q DV hDV h₀ h₁] with t ht
    dsimp only [H, J]
    rw [section4Reduced_fibre_integral (fderiv ℝ ψ t) _ _ (p t)
      (fun z => d t z • c t z) ht.1 ht.2.2]
    rw [section4Reduced_forcing_flux]
  refine ⟨hprod.integral_prod_left.congr hEq, ?_⟩
  have hcoord := integral_fibreCoordinateEquiv Q (s := B ×ˢ I) H
  rw [fibreCylinder_preimage, ← Measure.prod_restrict] at hcoord
  have hcoord' : (∫ y in {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε},
      (2 * ε)⁻¹ * (fderiv ℝ ψ (Q y).fst)
        ((ε + h₀ (Q y).fst - h₁ (Q y).fst) • (Q (DV y)).fst + (Q (DV y)).snd •
          ((-2 * ε) • gradient h₁ (Q y).fst - ((Q y).snd + ε) •
            (gradient h₀ (Q y).fst - gradient h₁ (Q y).fst)))) = ∫ q, H q ∂(m.prod ν) := by
    simpa [H, p, d, c, Function.comp_def, fibreCoordinateEquiv] using hcoord
  exact hcoord'.trans ((integral_prod H hprod).trans (integral_congr_ae hEq))

end PaperFormalization.Internal

end
