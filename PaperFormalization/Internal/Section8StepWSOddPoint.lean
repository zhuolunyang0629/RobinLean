module

public import PaperFormalization.Internal.Section8StepWSOddCalc
public import PaperFormalization.Internal.Section8StepWSOddGeom
public import PaperFormalization.Internal.Section4BoundsGeometry
public import PaperFormalization.Internal.Section4FlatteningCore
public import PaperFormalization.Internal.Section5UHReducedTransport
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # STEPW-S (Section 8): pointwise oddness bound

For `V` odd under the reflection in `t_j`, `C¹` on the gap with `|∇V| ≤ K q^{-s}` (`s < 1/2`): for every
`t ∈ ball 0 (R₀/2)` and fibre height `z ∈ (-ε, ε)`,
`|V(X(t,z))| ≤ (1 + M₀ + 2M₁)/(1 − 2s) · K ‖t‖ (ε + ‖t‖²)^{-s}`. -/

set_option autoImplicit false

public section

open MeasureTheory Set Metric
open scoped NNReal
open PaperFormalization PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem section8_anchorX_eq {n : ℕ} {R : ℝ} (ε : ℝ) (h : Fin 2 → section4C2Graph (n - 1) R)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ) :
    section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))) =
      a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))) := by
  rw [← section4FlatteningMap_eq_anchorX]
  simp [section4FlatteningMap, section4FlatteningDelta, mul_div_assoc]

theorem section8_odd_point {n : ℕ} (hn : 2 ≤ n) {R₀ c₁ ε K s : ℝ} (σ : ℝ≥0) (M : Fin 2 → ℝ)
    (hR₀ : 0 < R₀) (hc₁ : 0 < c₁) (hε : 0 < ε) (hK : 0 ≤ K) (hs0 : 0 ≤ s) (hs : s < 1 / 2)
    (hM : ∀ i, 0 ≤ M i) (h : Fin 2 → section4C2Graph (n - 1) R₀)
    (hgeom : Section3.section3_graph_geometry R₀ c₁ (1 + M 0 + M 1) (fun i => (h i).val))
    (hnorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (hV : ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))))
    (hgrad : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
      ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s))
    (j : Fin (n - 1))
    (hVodd : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))),
      V (a + Q.symm (WithLp.toLp 2
        ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) •
          (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (x - a)).snd))) = -V x)
    (t : EuclideanSpace ℝ (Fin (n - 1))) (ht : ‖t‖ < R₀ / 2) (z : ℝ) (hz : z ∈ Set.Ioo (-ε) ε) :
    |V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))| ≤
      (1 + M 0 + 2 * M 1) / (1 - 2 * s) * K * ‖t‖ * (ε + ‖t‖ ^ 2) ^ (-s) := by
  have hc₂ : (0 : ℝ) < 1 + M 0 + M 1 := by linarith [hM 0, hM 1]
  set e : EuclideanSpace ℝ (Fin (n - 1)) := PiLp.single 2 j (1 : ℝ) with he
  set T : ℝ := t j with hT
  have hTa : |T| ≤ ‖t‖ := section8_odd_coord_le t j
  have hT2 : T ^ 2 ≤ ‖t‖ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg T) hTa
    nlinarith [sq_abs T]
  set a₀ : ℝ := ε + ‖t‖ ^ 2 - T ^ 2 with ha₀
  have ha₀pos : 0 < a₀ := by rw [ha₀]; linarith
  set y₀ : EuclideanSpace ℝ (Fin n) := Q.symm (WithLp.toLp 2 (t - T • e, z)) with hy₀
  set v : EuclideanSpace ℝ (Fin n) := Q.symm (WithLp.toLp 2 (T • e, (0 : ℝ))) with hv
  have hpath : ∀ τ : ℝ, Q (y₀ + τ • v) = WithLp.toLp 2 (t - ((1 - τ) * T) • e, z) :=
    fun τ => section8_odd_Qpath Q t z T e τ
  have hfst : ∀ τ : ℝ, (Q (y₀ + τ • v)).fst = t - ((1 - τ) * T) • e := fun τ => by rw [hpath]; rfl
  have hsnd : ∀ τ : ℝ, (Q (y₀ + τ • v)).snd = z := fun τ => by rw [hpath]; rfl
  have hnsq : ∀ τ : ℝ, ‖(Q (y₀ + τ • v)).fst‖ ^ 2 = ‖t‖ ^ 2 - T ^ 2 + τ ^ 2 * T ^ 2 := fun τ => by
    rw [hfst]; exact section8_odd_path_norm_sq t j τ
  have hyτ : ∀ τ ∈ Icc (0 : ℝ) 1, ‖(Q (y₀ + τ • v)).fst‖ < R₀ / 2 ∧ |(Q (y₀ + τ • v)).snd| < ε := by
    intro τ hτ
    refine ⟨?_, by rw [hsnd]; exact abs_lt.2 ⟨hz.1, hz.2⟩⟩
    have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
    have h1 : ‖(Q (y₀ + τ • v)).fst‖ ^ 2 ≤ ‖t‖ ^ 2 := by
      rw [hnsq]; nlinarith [sq_nonneg T]
    by_contra hcon
    push Not at hcon
    nlinarith [norm_nonneg t, norm_nonneg (Q (y₀ + τ • v)).fst]
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, section4FlatteningAnchorX ε h a Q (y₀ + τ • v) ∈
      Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2) ∧
      (Q (section4FlatteningAnchorX ε h a Q (y₀ + τ • v) - a)).fst = (Q (y₀ + τ • v)).fst :=
    fun τ hτ => section5_rd_X_mem_gap hn hε hR₀ hc₁ hc₂ h hgeom a Q _ (hyτ τ hτ)
  have hYm : ∀ τ ∈ Icc (0 : ℝ) 1, (y₀ + τ • v) ∈ section4FlatteningAnchorY Q ε R₀ := fun τ hτ =>
    ⟨by linarith [(hyτ τ hτ).1], (hyτ τ hτ).2⟩
  have hWm : ∀ τ ∈ Icc (0 : ℝ) 1, section4FlatteningAnchorX ε h a Q (y₀ + τ • v) ∈
      (W : Set (EuclideanSpace ℝ (Fin n))) := by
    intro τ hτ
    rw [hW]
    exact section4FlatteningAnchor_map_mapsTo hn hε hR₀ hc₁ hc₂ h hgeom a Q (hYm τ hτ)
  have hopen : IsOpen (section4FlatteningAnchorY Q ε R₀) := section4FlatteningY_isOpen Q
  have hXd : ∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (section4FlatteningAnchorX ε h a Q) (y₀ + τ • v) :=
    fun τ hτ => ((section4FlatteningAnchor_map_contDiffOn hn hε hR₀ hc₁ hc₂ h hgeom a Q).differentiableOn
      (by norm_num)).differentiableAt (hopen.mem_nhds (hYm τ hτ))
  have hVd : ∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ V
      (section4FlatteningAnchorX ε h a Q (y₀ + τ • v)) :=
    fun τ hτ => (hV.differentiableOn one_ne_zero).differentiableAt (W.isOpen.mem_nhds (hWm τ hτ))
  have hder : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun τ : ℝ => V (section4FlatteningAnchorX ε h a Q (y₀ + τ • v)))
      (fderiv ℝ V (section4FlatteningAnchorX ε h a Q (y₀ + τ • v))
        (fderiv ℝ (section4FlatteningAnchorX ε h a Q) (y₀ + τ • v) v)) τ := by
    intro τ hτ
    have hp : HasDerivAt (fun τ : ℝ => y₀ + τ • v) v τ := by
      simpa using ((hasDerivAt_id τ).smul_const v).const_add y₀
    exact (hVd τ hτ).hasFDerivAt.comp_hasDerivAt τ ((hXd τ hτ).hasFDerivAt.comp_hasDerivAt τ hp)
  have hbd : ∀ τ ∈ Ioc (0 : ℝ) 1,
      |fderiv ℝ V (section4FlatteningAnchorX ε h a Q (y₀ + τ • v))
        (fderiv ℝ (section4FlatteningAnchorX ε h a Q) (y₀ + τ • v) v)| ≤
      K * (1 + M 0 + 2 * M 1) * |T| * (a₀ + τ ^ 2 * T ^ 2) ^ (-s) := by
    intro τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
    obtain ⟨hmg, hfs⟩ := hmem τ hτ'
    have hg := hgrad _ hmg
    rw [hfs, hnsq τ] at hg
    have hq : ε + (‖t‖ ^ 2 - T ^ 2 + τ ^ 2 * T ^ 2) = a₀ + τ ^ 2 * T ^ 2 := by rw [ha₀]; ring
    rw [hq] at hg
    have hyR : ‖(Q (y₀ + τ • v)).fst‖ < R₀ ∧ |(Q (y₀ + τ • v)).snd| < ε :=
      ⟨by linarith [(hyτ τ hτ').1], (hyτ τ hτ').2⟩
    have hDX := section8_odd_DX_horizontal hε hc₁ h hgeom a Q (y₀ + τ • v) hyR (T • e)
    have hball : (Q (y₀ + τ • v)).fst ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀ :=
      mem_ball_zero_iff.2 hyR.1
    have hd : ∀ i, ‖fderiv ℝ (h i).val (Q (y₀ + τ • v)).fst‖ ≤ M i := fun i =>
      (section4_c2_graph_deriv_norm_bounds σ (h i) (M i) (hM i) (hnorm i) (hgeom.1 i).2.1 hball).2
    have hTe : ‖T • e‖ = |T| := by
      rw [norm_smul, he, PiLp.norm_single]; simp
    rw [hTe] at hDX
    have hDX' : ‖fderiv ℝ (section4FlatteningAnchorX ε h a Q) (y₀ + τ • v) v‖ ≤
        (1 + M 0 + 2 * M 1) * |T| :=
      hDX.trans (mul_le_mul_of_nonneg_right (by linarith [hd 0, hd 1]) (abs_nonneg _))
    calc _ ≤ ‖fderiv ℝ V (section4FlatteningAnchorX ε h a Q (y₀ + τ • v))‖ *
          ‖fderiv ℝ (section4FlatteningAnchorX ε h a Q) (y₀ + τ • v) v‖ := by
          simpa [Real.norm_eq_abs] using (fderiv ℝ V _).le_opNorm
            (fderiv ℝ (section4FlatteningAnchorX ε h a Q) (y₀ + τ • v) v)
      _ ≤ (K * (a₀ + τ ^ 2 * T ^ 2) ^ (-s)) * ((1 + M 0 + 2 * M 1) * |T|) :=
          mul_le_mul hg hDX' (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hf0 : V (section4FlatteningAnchorX ε h a Q (y₀ + (0 : ℝ) • v)) = 0 := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨-, hfs⟩ := hmem 0 h0
    have hj : (Q (section4FlatteningAnchorX ε h a Q (y₀ + (0 : ℝ) • v) - a)).fst j = 0 := by
      rw [hfs, hfst]; simp [he, hT]
    have := hVodd _ (hWm 0 h0)
    rw [section8_odd_refl Q a _ j hj] at this
    linarith
  have hmain := section8_odd_path_bound (c := K * (1 + M 0 + 2 * M 1)) (T := T) (a := a₀) (s := s)
    (f := fun τ : ℝ => V (section4FlatteningAnchorX ε h a Q (y₀ + τ • v)))
    (f' := fun τ : ℝ => fderiv ℝ V (section4FlatteningAnchorX ε h a Q (y₀ + τ • v))
        (fderiv ℝ (section4FlatteningAnchorX ε h a Q) (y₀ + τ • v) v))
    (by have := hM 0; have := hM 1; positivity) hs0 hs ha₀pos hder hbd hf0
  have h1 : y₀ + (1 : ℝ) • v = Q.symm (WithLp.toLp 2 (t, z)) := by
    rw [← Q.symm_apply_apply (y₀ + (1 : ℝ) • v), hpath 1]; simp
  simp only [h1, section8_anchorX_eq] at hmain
  have hsum : a₀ + T ^ 2 = ε + ‖t‖ ^ 2 := by rw [ha₀]; ring
  rw [hsum] at hmain
  have hX0 : 0 ≤ (ε + ‖t‖ ^ 2) ^ (-s) := by positivity
  have hM0 := hM 0
  have hM1 := hM 1
  have hs2 : 0 < 1 - 2 * s := by linarith
  refine hmain.trans ?_
  calc K * (1 + M 0 + 2 * M 1) * |T| * (ε + ‖t‖ ^ 2) ^ (-s) / (1 - 2 * s)
      = (1 + M 0 + 2 * M 1) / (1 - 2 * s) * K * |T| * (ε + ‖t‖ ^ 2) ^ (-s) := by ring
    _ ≤ (1 + M 0 + 2 * M 1) / (1 - 2 * s) * K * ‖t‖ * (ε + ‖t‖ ^ 2) ^ (-s) := by gcongr

end PaperFormalization.Internal

end
