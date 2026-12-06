module

public import PaperFormalization.Internal.Section5UHS3Global
public import PaperFormalization.Internal.Section2InclusionExponent
public import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! # Section 5 (Lemma 5.5): sup/Hölder/average-norm helpers and gap-chart fibres -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-! ### norm helpers -/

theorem section5_ts_avgL2_le {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ) (hf : AEStronglyMeasurable f (volume.restrict S))
    (hK : ∀ᵐ x ∂(volume.restrict S), |f x| ≤ K) :
    section3AverageL2 S f ≤ ENNReal.ofReal K := by
  unfold section3AverageL2
  have hK' : ∀ᵐ x ∂((volume S)⁻¹ • volume.restrict S), ‖f x‖ ≤ K :=
    Measure.ae_smul_measure (hK.mono fun x hx => by rwa [Real.norm_eq_abs]) _
  refine (eLpNorm_le_of_ae_bound (hf.smul_measure _) hK').trans ?_
  have hmass : ((volume S)⁻¹ • volume.restrict S) Set.univ ≤ 1 := by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  calc _ ≤ 1 * ENNReal.ofReal K := by
        gcongr
        exact ENNReal.rpow_le_one hmass (by norm_num)
    _ = ENNReal.ofReal K := one_mul _

theorem section5_ts_avgL2_congr {n : ℕ} {S T : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hST : S = T) (hfg : f =ᵐ[volume.restrict S] g) :
    section3AverageL2 S f = section3AverageL2 T g := by
  subst hST
  unfold section3AverageL2
  exact eLpNorm_congr_ae (Measure.ae_smul_measure hfg _)

theorem section5_ts_holder_pt {d : ℕ} {θ : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : section3HolderSeminorm θ S f ≤ ENNReal.ofReal K) :
    ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * ‖x - y‖ ^ (θ : ℝ) := by
  intro x hx y hy
  unfold section3HolderSeminorm at h
  have hmem : MemHolder θ (fun z : S => f z) :=
    eHolderNorm_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have hle : ((nnHolderNorm θ (fun z : S => f z) : ℝ≥0) : ℝ) ≤ K := by
    have h2 : ((nnHolderNorm θ (fun z : S => f z) : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal K := by
      rw [hmem.coe_nnHolderNorm_eq_eHolderNorm]; exact h
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hK] at h2
    exact h2
  have h3 := hmem.holderWith.dist_le ⟨x, hx⟩ ⟨y, hy⟩
  rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at h3
  calc |f x - f y| ≤ (nnHolderNorm θ (fun z : S => f z) : ℝ) * ‖x - y‖ ^ (θ : ℝ) := h3
    _ ≤ K * ‖x - y‖ ^ (θ : ℝ) := by gcongr

theorem section5_ts_grad_of_s3 {n : ℕ} {N : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {r C₁ m Kg rθ : ℝ} {avg J G H : ℝ≥0∞} (hr : 0 < r)
    (hC₁ : 0 ≤ C₁) (hm : 0 ≤ m) (hKg : 0 ≤ Kg) (hrθ : 0 ≤ rθ)
    (hL : ENNReal.ofReal r * section3SupNorm N (fderiv ℝ V) + H ≤
      ENNReal.ofReal C₁ * (avg + J + ENNReal.ofReal rθ * G))
    (havg : avg ≤ ENNReal.ofReal m) (hJ : J = 0) (hG : G ≤ ENNReal.ofReal Kg) :
    ∀ y ∈ N, ‖fderiv ℝ V y‖ ≤ C₁ * (m + rθ * Kg) / r := by
  intro y hy
  have h1 : ENNReal.ofReal ‖fderiv ℝ V y‖ ≤ section3SupNorm N (fderiv ℝ V) :=
    le_iSup (fun x : N => ENNReal.ofReal ‖fderiv ℝ V x‖) ⟨y, hy⟩
  have h2 : ENNReal.ofReal (r * ‖fderiv ℝ V y‖) ≤ ENNReal.ofReal (C₁ * (m + rθ * Kg)) := by
    rw [ENNReal.ofReal_mul hr.le]
    calc ENNReal.ofReal r * ENNReal.ofReal ‖fderiv ℝ V y‖
        ≤ ENNReal.ofReal r * section3SupNorm N (fderiv ℝ V) := by gcongr
      _ ≤ ENNReal.ofReal r * section3SupNorm N (fderiv ℝ V) + H := le_self_add
      _ ≤ ENNReal.ofReal C₁ * (avg + J + ENNReal.ofReal rθ * G) := hL
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal m + 0 + ENNReal.ofReal rθ * ENNReal.ofReal Kg) := by
          rw [hJ]; gcongr
      _ = ENNReal.ofReal (C₁ * (m + rθ * Kg)) := by
          rw [add_zero, ← ENNReal.ofReal_mul hrθ, ← ENNReal.ofReal_add hm (by positivity),
            ← ENNReal.ofReal_mul hC₁]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [le_div_iff₀ hr]
  calc ‖fderiv ℝ V y‖ * r = r * ‖fderiv ℝ V y‖ := mul_comm _ _
    _ ≤ _ := h2

theorem section5_ts_J_zero {d : ℕ} (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg0 : ∀ i, g i 0 = 0) (r : ℝ) : ENNReal.ofReal (r * |g 0 0 - g 1 0|) = 0 := by
  rw [hg0 0, hg0 1]; simp

theorem section5_ts_G_le {d : ℕ} {R K : ℝ} {θ : ℝ≥0} (hK : 0 ≤ K)
    (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hgθ : ∀ i, section3HolderNorm θ (Metric.ball 0 R) (g i) ≤ ENNReal.ofReal K)
    (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    section3HolderSeminorm θ (section3DatumPatch R ξ s) (g 0) +
      section3HolderSeminorm θ (section3DatumPatch R ξ s) (g 1) ≤ ENNReal.ofReal (2 * K) := by
  have h : ∀ i, section3HolderSeminorm θ (section3DatumPatch R ξ s) (g i) ≤ ENNReal.ofReal K := by
    intro i
    refine (section2_holder_seminorm_mono_set (S := section3DatumPatch R ξ s) (T := Metric.ball 0 R)
      θ (fun x hx => hx.1) (g i)).trans ?_
    refine le_trans ?_ (hgθ i)
    unfold section3HolderNorm
    exact le_add_self
  calc _ ≤ ENNReal.ofReal K + ENNReal.ofReal K := add_le_add (h 0) (h 1)
    _ = ENNReal.ofReal (2 * K) := by rw [← ENNReal.ofReal_add hK hK, two_mul]

/-! ### gap sets -/

theorem section5_ts_gapSet_W {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R : ℝ} {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : W = section3GapSet Set.univ a Q ε R h 0 R) (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    section3GapSet W a Q ε R h ξ s = section3GapSet Set.univ a Q ε R h ξ s := by
  ext x
  constructor
  · rintro ⟨-, hx⟩; exact ⟨trivial, hx⟩
  · rintro ⟨-, hx⟩
    refine ⟨?_, hx⟩
    rw [hW]
    exact ⟨trivial, hx.1, hx.2.1, hx.2.2.1, by rw [sub_zero]; exact hx.1⟩

theorem section5_ts_gapSet_mono {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {ε R : ℝ} {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ξ : EuclideanSpace ℝ (Fin (n - 1))}
    {s s' : ℝ} (hss : s ≤ s') : section3GapSet U a Q ε R h ξ s ⊆ section3GapSet U a Q ε R h ξ s' :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, lt_of_lt_of_le hx.2.2.2.2 hss⟩

theorem section5_ts_fibre_bounds {d : ℕ} {ε : ℝ} (hε : 0 < ε) {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : EuclideanSpace ℝ (Fin d)} (hδ0 : 0 ≤ h 0 t - h 1 t) {y : ℝ} (hy : y ∈ Set.Ioo (-ε) ε) :
    -ε / 2 + h 1 t < -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (y + ε) / (2 * ε) ∧
      -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (y + ε) / (2 * ε) < ε / 2 + h 0 t := by
  obtain ⟨hy1, hy2⟩ := hy
  have hpos : 0 < ε + h 0 t - h 1 t := by linarith
  constructor
  · have : 0 < (ε + h 0 t - h 1 t) * (y + ε) / (2 * ε) :=
      div_pos (mul_pos hpos (by linarith)) (by linarith)
    linarith
  · have key : (ε + h 0 t - h 1 t) * (y + ε) / (2 * ε) < ε + h 0 t - h 1 t := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [mul_pos hpos (show 0 < ε - y by linarith)]
    linarith

theorem section5_ts_X_mem {n : ℕ} {R c₁ c₂ ε : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {t : EuclideanSpace ℝ (Fin (n - 1))} (ht : ‖t‖ < R) {z : ℝ} (hz : z ∈ Set.Ioo (-ε) ε)
    (x : EuclideanSpace ℝ (Fin n))
    (hx : x = a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) :
    (Q (x - a)).fst = t ∧
      (Q (x - a)).snd = -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε) ∧
      x ∈ section3GapSet Set.univ a Q ε R h 0 R := by
  have hQ : Q (x - a) = WithLp.toLp 2 (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)) := by
    rw [hx, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
  have hδ0 : 0 ≤ h 0 t - h 1 t := le_trans (by positivity) (hg.2.1 t (mem_ball_zero_iff.2 ht))
  obtain ⟨hlow, hup⟩ := section5_ts_fibre_bounds hε hδ0 hz
  have hfst : (Q (x - a)).fst = t := by simp [hQ]
  have hsnd : (Q (x - a)).snd = -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε) := by
    simp [hQ]
  refine ⟨hfst, hsnd, trivial, ?_, ?_, ?_, ?_⟩
  · rw [hfst]; exact ht
  · rw [hfst, hsnd]; exact hlow
  · rw [hfst, hsnd]; exact hup
  · rw [hfst, sub_zero]; exact ht

theorem section5_ts_X_continuousOn {n : ℕ} {R ε z : ℝ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hh : ∀ i, ContinuousOn (h i) (Metric.ball 0 R)) :
    ContinuousOn (fun t => a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) (Metric.ball 0 R) := by
  refine continuousOn_const.add (Q.symm.continuous.comp_continuousOn
    ((WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn (continuousOn_id.prodMk ?_)))
  exact (continuousOn_const.add (hh 1)).add
    ((((continuousOn_const.add (hh 0)).sub (hh 1)).mul continuousOn_const).div_const _)

theorem section5_ts_Xz_continuous {n : ℕ} {ε : ℝ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (t : EuclideanSpace ℝ (Fin (n - 1))) :
    Continuous (fun z : ℝ => a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) :=
  continuous_const.add (Q.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
    (continuous_const.prodMk (by fun_prop))))

end PaperFormalization.Internal
