module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section3Mean
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3DatumPatch
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5UHS3Global
public import PaperFormalization.Internal.Section5UHGapPaths
public import PaperFormalization.Internal.Section5GapScales
public import PaperFormalization.Internal.Section5UHThinSymmetricNorms
public import PaperFormalization.Internal.Section5UHThinGeneralAux
public import PaperFormalization.Internal.Section5MainStepSymS3CAux
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-! # Theorems 1.1/1.5: Theorem 3.1 at a small centre with a Lipschitz datum

`section5_s3_global_representative` at the fixed exponent θ, at a centre `x₀` with `‖ξ‖ < R/16`
(legal since `ε ≤ R²/16`). The datum vanishes at 0, so `J = 0` and the centre value of the first
estimate is 0; the datum patch lies in `ball 0 (R/2)` where `g` is `K`-Lipschitz, so
`r^θ G ≤ 16 K r`. First estimate: `‖∇V(x₀)‖ ≤ 16 C₁ (m/r + K)`; second estimate (the mean is the
`L²` minimiser up to the factor 2, `section5_tg_avgL2_mean_ae`): `‖∇V(x₀)‖ ≤ 17 C₂ (m/r + K)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-- Theorem 3.1 at a small centre with a Lipschitz datum vanishing at 0. -/
theorem section5_s3_centre_gradient : s3_centre_gradient_statement := by
  intro hS3 n hn θ hθ hθ1 γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  have hA1x := section5_s3_global_representative hS3 n hn θ hθ hθ1 γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨C₁, hC₁, hA1⟩ := hA1x
  refine ⟨16 * C₁, by positivity, fun γ hγγ => ?_⟩
  have hA1y := hA1 γ hγγ
  obtain ⟨C₂, hC₂, hA1γ⟩ := hA1y
  refine ⟨17 * C₂, by positivity, ?_⟩
  intro ε hε hεR4 hεR16 a Q h hgeom W hb hl hW g u V K hK hsol hV hVu hVbd hg0 hgθ hglip x₀ hx₀
    c m hm
  have hθ1' : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1.le
  have hθ0 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  have hgapW : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h ξ s =
        section3GapSet Set.univ a Q ε R h ξ s :=
    fun ξ s => section5_ts_gapSet_W hW ξ s
  have hNsubW : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      section3GapSet Set.univ a Q ε R h ξ s ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) := by
    intro ξ s; rw [← hgapW ξ s]; exact section5_sg_gapSet_subset _ _ _ _ _ _ _ _
  have hhc : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) :=
    fun i => (hgeom.1 i).2.2.continuousOn
  have hNopen : ∀ (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ),
      IsOpen (section3GapSet Set.univ a Q ε R h ξ s) :=
    fun ξ s => section5_uh_gap_set_isOpen a Q ε R h hhc ξ s
  have hA1z := hA1γ ε hε hεR4 a Q h hgeom W hb hl hW g u V
    (fun i => lt_of_le_of_lt (hgθ i) ENNReal.ofReal_lt_top) hsol hV hVu
  have hξ : ‖(Q (x₀ - a)).fst‖ < R / 16 := by
    have := hx₀.2.2.2.2; rwa [sub_zero] at this
  have hleg := (section5_legal_small_gap_scale (n - 1) R ε (Q (x₀ - a)).fst hR hε hεR16
    (by linarith)).le
  have hx₀W : x₀ ∈ section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h 0 (R / 2) := by
    rw [hgapW]; exact section5_ts_gapSet_mono (by linarith) hx₀
  have hA1w := hA1z x₀ hx₀W hleg
  obtain ⟨hL1, hL2⟩ := hA1w
  have hr : 0 < section3Scale ε (Q (x₀ - a)).fst := by unfold section3Scale; positivity
  -- the datum seminorm on the datum patch, from the Lipschitz bound on `ball 0 (R/2)`
  have hpatch := section5_s3c_patch hR hε hεR16 hξ
  obtain ⟨hPin, hPdiam⟩ := hpatch
  have hGi : ∀ i, section3HolderSeminorm θ (section3DatumPatch R (Q (x₀ - a)).fst
      (4 * section3Scale ε (Q (x₀ - a)).fst)) (g i) ≤
        ENNReal.ofReal (K * (8 * section3Scale ε (Q (x₀ - a)).fst) ^ (1 - (θ : ℝ))) :=
    fun i => section5_s3c_holder_of_lip hK (by positivity) hθ1'
      (fun x hx y hy => hglip i x (hPin x hx) y (hPin y hy)) hPdiam
  have hG : section3HolderSeminorm θ (section3DatumPatch R (Q (x₀ - a)).fst
      (4 * section3Scale ε (Q (x₀ - a)).fst)) (g 0) +
      section3HolderSeminorm θ (section3DatumPatch R (Q (x₀ - a)).fst
        (4 * section3Scale ε (Q (x₀ - a)).fst)) (g 1) ≤
        ENNReal.ofReal (2 * (K * (8 * section3Scale ε (Q (x₀ - a)).fst) ^ (1 - (θ : ℝ)))) := by
    have hk0 : 0 ≤ K * (8 * section3Scale ε (Q (x₀ - a)).fst) ^ (1 - (θ : ℝ)) := by positivity
    calc _ ≤ ENNReal.ofReal (K * (8 * section3Scale ε (Q (x₀ - a)).fst) ^ (1 - (θ : ℝ))) +
          ENNReal.ofReal (K * (8 * section3Scale ε (Q (x₀ - a)).fst) ^ (1 - (θ : ℝ))) :=
          add_le_add (hGi 0) (hGi 1)
      _ = _ := by rw [← ENNReal.ofReal_add hk0 hk0, two_mul]
  have hGa := section5_s3c_G_arith hr hK hθ0
  have hx₀N : x₀ ∈ section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
      (section3Scale ε (Q (x₀ - a)).fst) :=
    ⟨trivial, hx₀.2.1, hx₀.2.2.1, hx₀.2.2.2.1, by rw [sub_self, norm_zero]; exact hr⟩
  have hsubN₂ : section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
      (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst) ⊆
        (W : Set (EuclideanSpace ℝ (Fin n))) :=
    section5_sg_gapSet_subset _ _ _ _ _ _ _ _
  intro ξ r N₂ havg
  constructor
  · -- first estimate (centre value `0`)
    intro hc0
    have havg1 : section3AverageL2 (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst))
        (fun x => (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x - (g 0 0 + g 1 0) / 2) ≤
          ENNReal.ofReal m := by
      rw [section5_ts_avgL2_congr (hgapW _ _) (g := fun x => V x - c) ?_]
      · exact havg
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubN₂ hVu] with x hx
        rw [hg0 0, hg0 1, ← hx, hc0]; ring
    have h1 := section5_ts_grad_of_s3 hr hC₁.le hm (by positivity) (by positivity) hL1 havg1
      (section5_ts_J_zero g hg0 _) hG x₀ (by rw [hgapW]; exact hx₀N)
    exact section5_s3c_first_arith hC₁.le hm hr hGa h1
  · -- second estimate (any centre value, vertical derivative bounded on `N₂`)
    intro hsN
    have hx₀N₂ : x₀ ∈ section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst) :=
      ⟨trivial, hx₀.2.1, hx₀.2.2.1, hx₀.2.2.2.1, by rw [sub_self, norm_zero]; positivity⟩
    have hmeas := (hNopen (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst)).measurableSet
    have hN₂0 : volume (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst)) ≠ 0 :=
      (hNopen _ _).measure_ne_zero volume ⟨x₀, hx₀N₂⟩
    have hN₂top : volume (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst)) ≠ (∞ : ℝ≥0∞) :=
      ((hb.subset (hNsubW _ _)).measure_lt_top).ne
    have : IsFiniteMeasure (volume.restrict (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst))) := isFiniteMeasure_restrict.2 hN₂top
    have hVmem : MemLp V 2 (volume.restrict (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
        (2 * section3Scale ε (Q (x₀ - a)).fst))) :=
      MemLp.of_bound ((hV.continuousOn.mono (hNsubW _ _)).aestronglyMeasurable hmeas) K
        ((ae_restrict_iff' hmeas).2 (Eventually.of_forall fun y hy => by
          rw [Real.norm_eq_abs]; exact hVbd y (hNsubW _ _ hy)))
    have hae : (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
          (2 * section3Scale ε (Q (x₀ - a)).fst))] V := by
      have hae0 : V =ᵐ[volume.restrict (section3GapSet Set.univ a Q ε R h (Q (x₀ - a)).fst
          (2 * section3Scale ε (Q (x₀ - a)).fst))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) :=
        ae_restrict_of_ae_restrict_of_subset (hNsubW _ _) hVu
      exact hae0.symm
    have havg' : section3AverageL2 (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst))
        (fun x => (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x -
          section3Mean (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
            (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst))
            (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ)) ≤ ENNReal.ofReal (2 * m) := by
      rw [hgapW]
      exact section5_tg_avgL2_mean_ae hN₂0 hN₂top hae c m hVmem havg
    have hsup : section3SupNorm (section3GapSet (W : Set (EuclideanSpace ℝ (Fin n))) a Q ε R h
        (Q (x₀ - a)).fst (2 * section3Scale ε (Q (x₀ - a)).fst))
        (fun x => fderiv ℝ V x (Q.symm (WithLp.toLp 2
          ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))) ≤ ENNReal.ofReal K := by
      rw [hgapW]; exact section5_tg_supNorm_le hsN
    have h2 := section5_tg_grad_of_s3 hr hC₂.le (by positivity) (by positivity) (by positivity)
      hK hL2 havg' (section5_ts_J_zero g hg0 _) hG hsup x₀ (by rw [hgapW]; exact hx₀N)
    exact section5_s3c_second_arith hC₂.le hm hr hGa h2

end PaperFormalization.Internal

end
