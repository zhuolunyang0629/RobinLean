module

public import PaperFormalization.Internal.GT836DirichletTransfer
public import PaperFormalization.Internal.GT836DirichletMainArith
public import PaperFormalization.Internal.GT836DirichletChartPackage
public import PaperFormalization.Internal.GT836DirichletChartRegularity
public import PaperFormalization.Internal.GT836BundleC1BetaComp

/-! # Outer Dirichlet estimate, final assembly: transfer of the `C^{1,β}` bound back through the inverse chart

`main_S_facts`: the target `S = W ∩ B(a, r/(8(M+1)))` lies in the chart domain `U₀` and `χ(S)` lies in
`T = B(0,1) ∩ {z_j > 0}`. `main_c1beta`: the `C^{1,β}` bound of a composition (`gt836_c1beta_comp`, `χ` is `3/s`-Lipschitz with
`[Dχ]_β ≤ L² s M 3^β`) and `main_jet_T` bound `‖V ∘ χ‖_{C^{1,β}(S)}` by the `gt_core` jet bound. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11

/-- The target `S` lies in the chart domain and is mapped by `χ` into `B(0,1) ∩ {z_j > 0}`. -/
theorem main_S_facts {n : ℕ} {j : Fin n} (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n)
    (hK : ∀ (y : E (n - 1)) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (W : Set (E n)) (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (b : E (n - 1) → ℝ)
    {s M r : ℝ} (hs : 0 < s) (hM : 0 < M) (hsr : 4 * (M + 1) * s = r) (hs3 : s * 3 ≤ r)
    (hbabs : ∀ y ∈ Metric.ball (0 : E (n - 1)) r, |b y| ≤ M * ‖y‖)
    (hgraph : ∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
      (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ W ↔ b y < t))
    (hrs : r / (8 * (M + 1)) = s / 2) {x : E n}
    (hx : x ∈ W ∩ Metric.ball a (r / (8 * (M + 1)))) :
    (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r ∧
      chartInv a Q K b s M x ∈ {z ∈ Metric.ball (0 : E n) 1 | 0 < z j} := by
  have hxa : dist x a < s / 2 := by
    have h := hx.2
    rw [hrs] at h
    exact h
  have h := chartInv_mem a Q K b hK hs hM hsr hbabs hgraph hx.1 hxa
  have hU := chart_mem_U0 a Q K b (M := M) hs hs3
    (z := chartInv a Q K b s M x) (mem_ball_zero_iff.2 (h.1.trans (by norm_num)))
  rw [chart_chartInv a Q K b hs.ne' (by linarith) x] at hU
  exact ⟨hU, mem_ball_zero_iff.2 h.1, h.2⟩

/-- The `C^{1,β}` composition bound (`gt836_c1beta_comp`) applied to `V ∘ χ` on `S`, with the jet bound of `V` on `S* = B(0,1) ∩ {z_j ≥ 0}`. -/
theorem main_c1beta {n : ℕ} (j : Fin n) (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n)
    (hK : ∀ (y : E (n - 1)) (t : ℝ), K (WithLp.toLp 2 (y, t)) j = t)
    (β : ℝ≥0) (hβ0 : 0 < β) (W H : Set (E n))
    (hH : H = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (b : E (n - 1) → ℝ) {s M r : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hsr : 4 * (M + 1) * s = r) (hs3 : s * 3 ≤ r)
    (hrs : r / (8 * (M + 1)) = s / 2)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    (hbabs : ∀ y ∈ Metric.ball (0 : E (n - 1)) r, |b y| ≤ M * ‖y‖)
    (hHol : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    (hgraph : ∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
      (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ W ↔ b y < t))
    (V : E n → ℝ) (DV : E n → E n) (hVd : ∀ x ∈ H, HasFDerivAt V (innerSL ℝ (DV x)) x)
    (hv : ∀ x ∈ W ∩ Metric.ball a (r / (8 * (M + 1))),
      DifferentiableAt ℝ (fun x => V (chartInv a Q K b s M x)) x) :
    Section2.section2C1BetaNorm β (W ∩ Metric.ball a (r / (8 * (M + 1))))
        ⟨fun x => V (chartInv a Q K b s M x), hv⟩ ≤
      ENNReal.ofReal (1 + 3 / s + (3 / s) ^ (1 + (β : ℝ)) +
          (2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * 3 ^ (β : ℝ)))) *
        (((n : ℝ≥0∞) + 1) *
          ((⨆ x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j}, ENNReal.ofReal |V x|) +
            (⨆ i : Fin n, ⨆ x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j},
              ENNReal.ofReal |DV x i|) +
            (⨆ i : Fin n, eHolderNorm β
              (fun x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j} => DV x i)))) := by
  have hSf : ∀ x ∈ W ∩ Metric.ball a (r / (8 * (M + 1))),
      (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r ∧
        chartInv a Q K b s M x ∈ {z ∈ Metric.ball (0 : E n) 1 | 0 < z j} := fun x hx =>
    main_S_facts K hK W a Q b hs hM hsr hs3 hbabs hgraph hrs hx
  have hTH : {z ∈ Metric.ball (0 : E n) 1 | 0 < z j} ⊆ H := fun z hz => by
    rw [hH]
    exact ⟨Metric.ball_subset_ball (by norm_num) hz.1, hz.2⟩
  have hTS : {z ∈ Metric.ball (0 : E n) 1 | 0 < z j} ⊆
      {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j} := fun z hz => ⟨hz.1, hz.2.le⟩
  have hSU : W ∩ Metric.ball a (r / (8 * (M + 1))) ⊆
      {x : E n | (Q (x - a)).fst ∈ Metric.ball (0 : E (n - 1)) r} := fun x hx => (hSf x hx).1
  have hχC := chartInv_contDiffOn a Q K b (s := s) (M := M) hbC
  have hχd : ∀ x ∈ W ∩ Metric.ball a (r / (8 * (M + 1))),
      DifferentiableAt ℝ (chartInv a Q K b s M) x := fun x hx =>
    (hχC.contDiffAt ((isOpen_U0 a Q r).mem_nhds (hSU hx))).differentiableAt one_ne_zero
  have hLip := (chartInv_lipschitz a Q K b hs hM hbL).mono hSU
  have hDχ : ∀ x ∈ W ∩ Metric.ball a (r / (8 * (M + 1))),
      ‖fderiv ℝ (chartInv a Q K b s M) x‖ ≤ 3 / s := fun x hx =>
    chartInv_fderiv_norm_le a Q K b hs hM hbL (hSU hx)
  have hHχ := chartInv_fderiv_holderSeminorm_le a Q K b β hs hM hs3 hbC hbL hHol hSU
    (fun x hx => Metric.ball_subset_ball (by norm_num) (hSf x hx).2.1)
  have hVT : ∀ y ∈ {z ∈ Metric.ball (0 : E n) 1 | 0 < z j}, HasFDerivAt V (innerSL ℝ (DV y)) y :=
    fun y hy => hVd y (hTH hy)
  have hvT : ∀ y ∈ {z ∈ Metric.ball (0 : E n) 1 | 0 < z j}, DifferentiableAt ℝ V y :=
    fun y hy => (hVT y hy).differentiableAt
  have hcomp := GT836Bundle.gt836_c1beta_comp n β hβ0 (W ∩ Metric.ball a (r / (8 * (M + 1))))
    {z ∈ Metric.ball (0 : E n) 1 | 0 < z j} V (chartInv a Q K b s M) (3 / s)
    ((2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * 3 ^ (β : ℝ)))) (by positivity) (by positivity)
    (fun x hx => (hSf x hx).2) hχd hLip hDχ hHχ hvT hv
  have hjet := main_jet_T β j V DV hTS hvT (c1beta_le_of_jet β V DV hVT hvT)
  exact hcomp.trans (mul_le_mul_right hjet _)

/-- Nonnegativity of the factor of the composition bound `1 + L + L^{1+β} + Nχ` with `L = 3/s`. -/
theorem main_c1_nonneg (β : ℝ≥0) {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    0 ≤ 1 + 3 / s + (3 / s) ^ (1 + (β : ℝ)) +
      (2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * 3 ^ (β : ℝ))) := by
  positivity

end PaperFormalization.Internal.GT836V11

end
