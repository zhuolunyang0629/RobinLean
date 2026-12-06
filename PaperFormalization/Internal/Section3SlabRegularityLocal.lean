module

public import PaperFormalization.Internal.Section3SlabRegularityBall
public import PaperFormalization.Internal.Section3SlabRegularityPatch
public import PaperFormalization.Internal.Section3SlabRegularityHolder
public import PaperFormalization.Internal.Section3LipschitzRepresentative
public import PaperFormalization.Internal.H1Restriction
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # X2: local and glued continuous representatives of the gradient -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabLocal

/-- Local C⁰ representative of the gradient on `B(z₀, ρ/2) ∩ P`: the reconstruction from the Dong ball estimate's
horizontal gradient, its vertical flux and the Lipschitz representative of the folded function. -/
theorem section3_slab_local_rep (hX1 : section3_dong_ball_statement) {n : ℕ} (hn : 2 ≤ n)
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {ν K ρ₀ : ℝ} (hν : 0 < ν) (hK : 0 < K)
    (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1) :
    ∃ N : ℝ, 0 < N ∧
    ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (r D : ℝ), 0 < r → 0 ≤ D →
    ∀ (Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
      (Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (B b F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (c f : EuclideanSpace ℝ (Fin n) → ℝ),
    Section3SlabHyp Q β ν K r D Pₒ w Dw A B b F c f →
    ∀ (z₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), ρ₀ ≤ ρ → ρ ≤ 1 →
      Metric.ball z₀ ρ ⊆ section3ReflBox Q 2 0 (r + 1) →
    ∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      MemLp (fun z => w (section3ReflFold Q r z)) 2 (volume.restrict (Metric.ball z₀ ρ)) ∧
      ContinuousOn G (Metric.ball z₀ (ρ / 2) ∩ section3ReflBox Q 2 0 r) ∧
      G =ᵐ[volume.restrict (Metric.ball z₀ (ρ / 2) ∩ section3ReflBox Q 2 0 r)] Dw ∧
      let Mr := N * (K * D + K * D + K * D +
          (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
            (volume.restrict (Metric.ball z₀ ρ))).toReal)
      let W := 2 * Mr * (ρ / 2) + max 1 ((volume (Metric.ball z₀ (ρ / 2))).toReal)⁻¹ *
          (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
            (volume.restrict (Metric.ball z₀ (ρ / 2)))).toReal
      (∀ x ∈ Metric.ball z₀ (ρ / 2) ∩ section3ReflBox Q 2 0 r, ‖G x‖ ≤ Mr) ∧
      ∀ x ∈ Metric.ball z₀ (ρ / 2) ∩ section3ReflBox Q 2 0 r,
        ∀ y ∈ Metric.ball z₀ (ρ / 2) ∩ section3ReflBox Q 2 0 r, dist x y ≤ 1 →
          ‖G x - G y‖ ≤ (Mr + (Mr + 4 * K * Mr + K * W + K * D) / ν + Mr * K / ν) *
            dist x y ^ (β : ℝ) := by
  obtain ⟨N, hN, hball⟩ := section3_slab_dong_ball hX1 hn hβ0 hβ1 hν hK hρ₀ hρ₀1
  refine ⟨N, hN, ?_⟩
  intro Q r D hr hD Pₒ w Dw A B b F c f h z₀ ρ hρ₀ρ hρ1 hsub
  obtain ⟨Gr, V, hwB, hwLB, hGr, hV, hGb, hGh⟩ :=
    hball Q r D hr hD Pₒ w Dw A B b F c f h z₀ ρ hρ₀ρ hρ1 hsub
  set Mr := N * (K * D + K * D + K * D + (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
    (volume.restrict (Metric.ball z₀ ρ))).toReal) with hMr
  have hρ : 0 < ρ := hρ₀.trans_le hρ₀ρ
  have hPm : MeasurableSet (section3ReflBox Q 2 0 r) :=
    (section3_refl_isOpen_box Q 2 0 r).measurableSet
  have hOopen : IsOpen (Metric.ball z₀ (ρ / 2) ∩ section3ReflBox Q 2 0 r) :=
    Metric.isOpen_ball.inter (section3_refl_isOpen_box Q 2 0 r)
  have hOm : MeasurableSet (Metric.ball z₀ (ρ / 2) ∩ section3ReflBox Q 2 0 r) :=
    hOopen.measurableSet
  let U2 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball z₀ (ρ / 2), Metric.isOpen_ball⟩
  have hU2 : U2 ≤ ⟨Metric.ball z₀ ρ, Metric.isOpen_ball⟩ :=
    Metric.ball_subset_ball (by linarith)
  obtain ⟨wt, hwtL, hwtae⟩ := section3_lipschitz_representative n U2
    (fun z => w (section3ReflFold Q r z))
    (fun z => section3SlabIso Q r z (Dw (section3ReflFold Q r z))) Mr (convex_ball z₀ (ρ / 2))
    (has_weak_gradient_on_mono hwB hU2) (by
      filter_upwards [hGr, ae_restrict_mem measurableSet_ball] with x hx hxb
      rw [← hx]
      exact hGb x hxb)
  have hHc : ContinuousOn (fun z => section3SlabHor Q (Gr z)) (Metric.ball z₀ (ρ / 2)) :=
    section3_slab_continuousOn_of_holder hβ0 (fun x hx y hy => by
      rw [section3_slab_norm_hor_sub]
      exact (hGh x hx y hy).1)
  have hVc : ContinuousOn V (Metric.ball z₀ (ρ / 2)) :=
    section3_slab_continuousOn_of_holder hβ0 (fun x hx y hy => by
      rw [Real.norm_eq_abs]
      exact (hGh x hx y hy).2)
  have hwtc : ContinuousOn wt (Metric.ball z₀ (ρ / 2)) :=
    section3_slab_continuousOn_of_holder (β := 1) one_pos (M := Mr) (fun x hx y hy => by
      rw [NNReal.coe_one, Real.rpow_one, Real.norm_eq_abs, dist_eq_norm]
      exact hwtL x hx y hy)
  set G := section3SlabRecon Q A B F (fun z => section3SlabHor Q (Gr z)) V wt with hGdef
  have hGc : ContinuousOn G (Metric.ball z₀ (ρ / 2) ∩ section3ReflBox Q 2 0 r) :=
    section3_slab_recon_continuousOn Q (h.A_cont.mono inter_subset_right)
      (h.B_cont.mono inter_subset_right) (h.F_cont.mono inter_subset_right)
      (hHc.mono inter_subset_left) (hVc.mono inter_subset_left) (hwtc.mono inter_subset_left)
      (fun z hz => (hν.trans_le (section3_slab_up_coercive Q (h.A_bd z hz.2))).ne')
  have hGae : G =ᵐ[volume.restrict (Metric.ball z₀ (ρ / 2) ∩ section3ReflBox Q 2 0 r)] Dw := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hGr,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hV,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hwtae, ae_restrict_mem hOm]
      with x hGx hVx hwx hxO
    have hxP : |(Q x).snd| < r := by
      have := hxO.2.2
      rwa [sub_zero] at this
    obtain ⟨hf, hI⟩ := section3_slab_fold_of_abs_lt Q hr hxP
    simp only [hf, hI] at hGx hVx hwx
    refine section3_slab_recon_eq Q
      (hν.trans_le (section3_slab_up_coercive Q (h.A_bd x hxO.2))).ne' ?_ ?_
    · simp only [hGx]
    · rw [hVx, hwx]
  have hGb' : ∀ x ∈ Metric.ball z₀ (ρ / 2) ∩ section3ReflBox Q 2 0 r, ‖G x‖ ≤ Mr := by
    refine section3_slab_le_of_ae_le hOopen (f := fun x => ‖G x‖) hGc.norm ?_
    filter_upwards [hGae, ae_restrict_of_ae_restrict_of_subset inter_subset_left hGr,
      ae_restrict_mem hOm] with x h1 h2 hxO
    have hxP : |(Q x).snd| < r := by
      have := hxO.2.2
      rwa [sub_zero] at this
    obtain ⟨hf, hI⟩ := section3_slab_fold_of_abs_lt Q hr hxP
    simp only [hf, hI] at h2
    rw [h1, ← h2]
    exact hGb x hxO.1
  have hMr0 : 0 ≤ Mr := (norm_nonneg _).trans (hGb z₀ (Metric.mem_ball_self (by linarith)))
  have hwsup : ∀ y ∈ Metric.ball z₀ (ρ / 2), |wt y| ≤ 2 * Mr * (ρ / 2) +
      max 1 ((volume (Metric.ball z₀ (ρ / 2))).toReal)⁻¹ *
        (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
          (volume.restrict (Metric.ball z₀ (ρ / 2)))).toReal := by
    intro y hy
    have hae2 : wt =ᵐ[volume.restrict (Metric.ball z₀ (ρ / 2))]
        (fun z => w (section3ReflFold Q r z)) := hwtae
    have := section3_slab_abs_le_of_lip (half_pos hρ) hMr0 (fun a ha b hb => hwtL a ha b hb) hy
    rwa [eLpNorm_congr_ae hae2] at this
  refine ⟨G, hwLB, hGc, hGae, hGb', fun x hx y hy hxy => ?_⟩
  have hAl : ‖A x - A y‖ ≤ K * dist x y := by
    rw [dist_eq_norm]; exact (h.lip x hx.2 y hy.2).1
  have hBl : ‖B x - B y‖ ≤ K * dist x y := by
    rw [dist_eq_norm]; exact (h.lip x hx.2 y hy.2).2
  have hwl : |wt x - wt y| ≤ Mr * dist x y := by
    rw [dist_eq_norm]; exact hwtL x hx.1 y hy.1
  exact section3_slab_recon_holder Q hβ1.le hν hK.le hMr0 hxy (h.A_bd y hy.2).1
    (section3_slab_up_coercive Q (h.A_bd x hx.2)) (section3_slab_up_coercive Q (h.A_bd y hy.2))
    hAl (h.B_bd x hx.2).1 hBl (h.F_hol x hx.2 y hy.2) (hGb x hx.1) (hGh x hx.1 y hy.1).1
    (hGh x hx.1 y hy.1).2 hwl (hwsup y hy.1) (hGb' y hy)

end SlabLocal

section SlabGlue

/-- A continuous representative of the gradient on the whole slab, agreeing with every continuous
local representative. -/
theorem section3_slab_glued (hX1 : section3_dong_ball_statement) {n : ℕ} (hn : 2 ≤ n)
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    {Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {B b F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : Section3SlabHyp Q β ν K r D Pₒ w Dw A B b F c f) :
    ∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn G (section3ReflBox Q 2 0 r) ∧
      G =ᵐ[volume.restrict (section3ReflBox Q 2 0 r)] Dw ∧
      ∀ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O → O ⊆ section3ReflBox Q 2 0 r →
        ∀ g' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContinuousOn g' O →
          g' =ᵐ[volume.restrict O] Dw → EqOn G g' O := by
  refine section3_slab_patch Dw (fun z hz => ?_)
  have hz2 : ‖(Q z).fst‖ < 2 := hz.1
  set ρ := min 1 (2 - ‖(Q z).fst‖) with hρdef
  have hρ : 0 < ρ := lt_min one_pos (by linarith)
  obtain ⟨N, -, hloc⟩ := section3_slab_local_rep hX1 hn hβ0 hβ1 hν hK hρ (min_le_left _ _)
  obtain ⟨G, -, hGc, hGae, -⟩ := hloc Q r D hr hD Pₒ w Dw A B b F c f h z ρ le_rfl
    (min_le_left _ _)
    (section3_slab_ball_subset_column Q hz (min_le_left _ _) (min_le_right _ _))
  exact ⟨Metric.ball z (ρ / 2) ∩ section3ReflBox Q 2 0 r,
    Metric.isOpen_ball.inter (section3_refl_isOpen_box Q 2 0 r),
    ⟨Metric.mem_ball_self (by linarith), hz⟩, inter_subset_right, G, hGc, hGae⟩

end SlabGlue

end PaperFormalization.Internal

end
