module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section5AffineCoefficients
public import PaperFormalization.Internal.Section5UHReflection
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

/-! # Setup helpers (Theorems 1.1 / 1.5): representatives, bounds, odd affine part

* `section5_setup_eqOn_of_ae`, `section5_setup_supNorm_fderiv_le`: two continuous representatives of the
  inclusion phase agree on each open inclusion, so the `C¹` one transfers its derivative bound.
* `section5_setup_abs_le_closure`: a bound on an open set passes to its closure by continuity.
* `section5_setup_face_mem_graph`, `section5_setup_c2_abs_le`, `section5_setup_affine_contDiff`: elementary
  facts about the face points, the `C²` graphs and the affine subtraction.
* `section5_setup_odd_deriv`, `section5_setup_coeff_odd`: a face datum that is odd in `t_j` near `0` vanishes
  at `0`, has an odd derivative there, and its affine coefficients are `A = bN = 0` with `bT` odd.
* `section5_setup_V_arith`, `section5_setup_K_bounds`, `section5_setup_z_bound`, `section5_setup_D_sub`: small
  arithmetic / set facts kept out of the large setup context. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Two functions continuous on an open set `Dᵢ ⊆ D` and a.e. equal to the same function on `D` agree on `Dᵢ`. -/
theorem section5_setup_eqOn_of_ae {n : ℕ} {Di Dall : Set (EuclideanSpace ℝ (Fin n))} (hDi : IsOpen Di)
    (hsub : Di ⊆ Dall) {v w um : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : v =ᵐ[volume.restrict Dall] um) (hw : w =ᵐ[volume.restrict Dall] um)
    (hvc : ContinuousOn v Di) (hwc : ContinuousOn w Di) : Set.EqOn v w Di := by
  have h1 : v =ᵐ[volume.restrict Di] w :=
    ae_restrict_of_ae_restrict_of_subset hsub (hv.trans hw.symm)
  exact Measure.eqOn_open_of_ae_eq h1 hDi hvc hwc

/-- The derivative sup-norm on an open set only sees the function on that set. -/
theorem section5_setup_supNorm_fderiv_le {n : ℕ} {Di : Set (EuclideanSpace ℝ (Fin n))} (hDi : IsOpen Di)
    {v w : EuclideanSpace ℝ (Fin n) → ℝ} (heq : Set.EqOn v w Di) {X Y : ℝ≥0∞}
    (h : section3SupNorm Di (fderiv ℝ w) + X ≤ Y) :
    section3SupNorm Di (fderiv ℝ v) ≤ Y := by
  have hfd : ∀ x ∈ Di, fderiv ℝ v x = fderiv ℝ w x := fun x hx =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hDi.mem_nhds hx) heq)
  have hsup : section3SupNorm Di (fderiv ℝ v) = section3SupNorm Di (fderiv ℝ w) := by
    unfold section3SupNorm
    refine iSup_congr fun x => ?_
    rw [hfd x.1 x.2]
  rw [hsup]
  exact le_trans le_self_add h

/-- A bound on an open set passes to the closure for a function continuous on the closure. -/
theorem section5_setup_abs_le_closure {n : ℕ} {Di : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} (hc : ContinuousOn v (closure Di))
    (h : ∀ x ∈ Di, |v x| ≤ c) : ∀ x ∈ closure Di, |v x| ≤ c := by
  intro x hx
  have hcl : IsClosed {y : ℝ | |y| ≤ c} := isClosed_le continuous_abs continuous_const
  have himg : v '' Di ⊆ {y : ℝ | |y| ≤ c} := by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  have h1 : v x ∈ closure (v '' Di) := hc.image_closure ⟨x, hx, rfl⟩
  exact closure_minimal himg hcl h1

/-- The face point over `t ∈ ball 0 R` lies on the face graph. -/
theorem section5_setup_face_mem_graph {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (i : Fin 2)
    {t : EuclideanSpace ℝ (Fin (n - 1))} (ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) :
    a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) ∈ section3Graph a Q ε R h i := by
  refine ⟨?_, ?_⟩
  · simpa [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply] using ht
  · simp only [add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]

/-- A `C²` graph with `C^{2,σ}` norm `M` is bounded by `M` on its ball. -/
theorem section5_setup_c2_abs_le {d : ℕ} {R : ℝ} {σ : ℝ≥0} (h : section4C2Graph d R) {M : ℝ} (hM : 0 ≤ M)
    (hn : section4C2HolderNorm σ h = ENNReal.ofReal M) :
    ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |h.val t| ≤ M := by
  intro t ht
  have h1 : ENNReal.ofReal ‖h.val t‖ ≤ section3SupNorm (Metric.ball 0 R) h.val :=
    le_iSup (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R => ENNReal.ofReal ‖h.val x‖) ⟨t, ht⟩
  have h2 : section3SupNorm (Metric.ball 0 R) h.val ≤ section4C2HolderNorm σ h := by
    unfold section4C2HolderNorm
    exact le_self_add.trans (le_self_add.trans le_self_add)
  rw [hn] at h2
  rw [← Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp (h1.trans h2)

/-- The affine subtraction is smooth. -/
theorem section5_setup_affine_contDiff {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (A : ℝ) (bT : EuclideanSpace ℝ (Fin (n - 1))) (bN : ℝ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => A + inner ℝ bT (Q (x - a)).fst + bN * (Q (x - a)).snd) := by
  have hQ : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => Q (x - a)) :=
    Q.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)
  have hf : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).fst) :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).contDiff.comp hQ
  have hs : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => (Q (x - a)).snd) :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).contDiff.comp hQ
  exact (contDiff_const.add (contDiff_const.inner ℝ hf)).add (contDiff_const.mul hs)

/-- A function odd in `t_j` near `0` and differentiable at `0` vanishes there and has an odd derivative. -/
theorem section5_setup_odd_deriv {d : ℕ} (j : Fin d) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : DifferentiableAt ℝ g 0)
    (hodd : ∀ᶠ t in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), g (section5ReflE j t) = -g t) :
    g 0 = 0 ∧ ∀ t, fderiv ℝ g 0 (section5ReflE j t) = -fderiv ℝ g 0 t := by
  have hE0 : section5ReflE j 0 = 0 := map_zero _
  refine ⟨?_, ?_⟩
  · have h0 := hodd.self_of_nhds
    rw [hE0] at h0
    linarith
  · intro t
    have hEd : HasFDerivAt (fun t => section5ReflE j t)
        ((section5ReflE j).toContinuousLinearEquiv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 :=
      (section5ReflE j).toContinuousLinearEquiv.hasFDerivAt
    have hg' : HasFDerivAt g (fderiv ℝ g 0) (section5ReflE j 0) := by
      rw [hE0]; exact hg.hasFDerivAt
    have h1 := hg'.comp (0 : EuclideanSpace ℝ (Fin d)) hEd
    have h2 : HasFDerivAt (fun t => g (section5ReflE j t)) (-fderiv ℝ g 0) 0 :=
      hg.hasFDerivAt.neg.congr_of_eventuallyEq hodd
    have h3 := h1.unique h2
    have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => L t) h3
    simpa using h4

/-- If both face data vanish at `0` with odd derivatives, the affine coefficients are `A = bN = 0`
and `t ↦ ⟪bT, t⟫` is odd in `t_j`. -/
theorem section5_setup_coeff_odd {d : ℕ} (ε μ γ : ℝ) (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ)
    (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) 0) (j : Fin d)
    (h0 : ∀ i, g i 0 = 0) (hD : ∀ i t, fderiv ℝ (g i) 0 (section5ReflE j t) = -fderiv ℝ (g i) 0 t) :
    (section5AffineCoefficients ε μ γ hε hμ hγ g hg).1 = 0 ∧
    (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.2 = 0 ∧
    ∀ t, inner ℝ (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.1 (section5ReflE j t) =
      -inner ℝ (section5AffineCoefficients ε μ γ hε hμ hγ g hg).2.1 t := by
  have hgr : ∀ i v, inner ℝ (gradient (g i) 0) v = fderiv ℝ (g i) 0 v := fun i v => by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · simp [section5AffineCoefficients, h0]
  · simp [section5AffineCoefficients, h0]
  · intro t
    unfold section5AffineCoefficients
    split_ifs with hres
    · simp
    · simp only [inner_smul_left, inner_add_left, hgr, hD]
      simp only [RCLike.conj_to_real]
      ring

/-- Arithmetic for the bound `|V| ≤ K` on the gap chart. -/
theorem section5_setup_V_arith {vp A ip bN z CA L R M0 M1 ε : ℝ} (hvp : |vp| ≤ 1) (hA : |A| ≤ 1)
    (hip : |ip| ≤ CA * L * R) (hbN : |bN| ≤ CA) (hz : |z| ≤ ε / 2 + M0 + M1) (hε : ε / 2 ≤ R)
    (hCA : 0 ≤ CA) (hL : 0 ≤ L) (hR : 0 ≤ R) (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) :
    |vp - (A + ip + bN * z)| ≤ 2 + CA * (L + 1) * (1 + 2 * R + M0 + M1) := by
  have hbz : |bN * z| ≤ CA * (R + M0 + M1) := by
    rw [abs_mul]
    exact mul_le_mul hbN (by linarith) (abs_nonneg _) hCA
  have hpos : 0 ≤ CA * (L + L * R + L * M0 + L * M1 + 1 + R) := mul_nonneg hCA (by positivity)
  have hid : CA * (L + 1) * (1 + 2 * R + M0 + M1) - (CA * L * R + CA * (R + M0 + M1)) =
      CA * (L + L * R + L * M0 + L * M1 + 1 + R) := by ring
  rw [abs_le] at hvp hA hip hbz ⊢
  constructor <;> nlinarith [hvp.1, hvp.2, hA.1, hA.2, hip.1, hip.2, hbz.1, hbz.2]

/-- Arithmetic for the constant `K = 2 + K₁ (1 + 2R₀ + M₀ + M₁)`, `K₁ = C_A (L + 1)`. -/
theorem section5_setup_K_bounds {CA L R M0 M1 : ℝ} (hCA : 0 < CA) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) :
    0 ≤ CA * (L + 1) ∧ CA * (L + 1) ≤ 2 + CA * (L + 1) * (1 + 2 * R + M0 + M1) ∧
    CA ≤ CA * (L + 1) ∧ CA * L ≤ CA * (L + 1) := by
  have h1 : 0 ≤ CA * (L + 1) := mul_nonneg hCA.le (by linarith)
  have h2 : 0 ≤ CA * (L + 1) * (2 * R + M0 + M1) := mul_nonneg h1 (by linarith)
  have h3 : 0 ≤ CA * L := mul_nonneg hCA.le hL
  refine ⟨h1, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- The normal coordinate of a gap point is bounded by `ε/2 + M₀ + M₁`. -/
theorem section5_setup_z_bound {z h0 h1 ε M0 M1 : ℝ} (hz1 : -ε / 2 + h1 < z) (hz2 : z < ε / 2 + h0)
    (hh0 : |h0| ≤ M0) (hh1 : |h1| ≤ M1) : |z| ≤ ε / 2 + M0 + M1 := by
  rw [abs_le] at hh0 hh1 ⊢
  constructor <;> linarith

/-- Each inclusion lies in the union of the two. -/
theorem section5_setup_D_sub {X : Type*} (D : Fin 2 → Set X) (i : Fin 2) : D i ⊆ D 0 ∪ D 1 := by
  intro x hx
  fin_cases i
  · exact Or.inl hx
  · exact Or.inr hx

end PaperFormalization.Internal

end
