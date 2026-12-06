module

public import PaperFormalization.Internal.Section3SlabRegularityHyp
public import PaperFormalization.Internal.Section3DongBallStatement
public import PaperFormalization.Internal.H1Restriction
public import PaperFormalization.Internal.H1Restriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # Slab regularity: Dong on balls of the folded column -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace PaperFormalization.Internal

section SlabDong

/-- Dong on balls applied on a ball `B(z₀, ρ)`, `ρ₀ ≤ ρ ≤ 1`, inside the folded column of height `r + 1`. -/
theorem section3_slab_dong_ball (hX1 : section3_dong_ball_statement) {n : ℕ} (hn : 2 ≤ n)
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
    ∃ (Gr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (V : EuclideanSpace ℝ (Fin n) → ℝ),
      Sobolev.has_weak_gradient_on
        (⟨Metric.ball z₀ ρ, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (fun z => w (section3ReflFold Q r z))
        (fun z => section3SlabIso Q r z (Dw (section3ReflFold Q r z))) ∧
      MemLp (fun z => w (section3ReflFold Q r z)) 2 (volume.restrict (Metric.ball z₀ ρ)) ∧
      Gr =ᵐ[volume.restrict (Metric.ball z₀ (ρ / 2))]
        (fun z => section3SlabIso Q r z (Dw (section3ReflFold Q r z))) ∧
      V =ᵐ[volume.restrict (Metric.ball z₀ (ρ / 2))]
        (fun z => (Q (section3SlabIso Q r z
          (A (section3ReflFold Q r z) (Dw (section3ReflFold Q r z)) +
            w (section3ReflFold Q r z) • B (section3ReflFold Q r z) -
            F (section3ReflFold Q r z)))).snd) ∧
      (∀ x ∈ Metric.ball z₀ (ρ / 2), ‖Gr x‖ ≤ N * (K * D + K * D + K * D +
          (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
            (volume.restrict (Metric.ball z₀ ρ))).toReal)) ∧
      (∀ x ∈ Metric.ball z₀ (ρ / 2), ∀ y ∈ Metric.ball z₀ (ρ / 2),
        ‖(Q (Gr x)).fst - (Q (Gr y)).fst‖ ≤ N * (K * D + K * D + K * D +
          (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
            (volume.restrict (Metric.ball z₀ ρ))).toReal) * dist x y ^ (β : ℝ) ∧
        |V x - V y| ≤ N * (K * D + K * D + K * D +
          (eLpNorm (fun z => w (section3ReflFold Q r z)) 2
            (volume.restrict (Metric.ball z₀ ρ))).toReal) * dist x y ^ (β : ℝ)) := by
  obtain ⟨N, hN, hX⟩ := hX1 n hn β hβ0 hβ1 (min ν K) (2 * K) ρ₀ (lt_min hν hK) (by positivity)
    hρ₀ hρ₀1
  refine ⟨N, hN, ?_⟩
  intro Q r D hr hD Pₒ w Dw A B b F c f h z₀ ρ hρ₀ρ hρ1 hball
  have hβ1' : β ≤ 1 := hβ1.le
  have hKD : 0 ≤ K * D := mul_nonneg hK.le hD
  have hPm : MeasurableSet (section3ReflBox Q 2 0 r) :=
    (section3_refl_isOpen_box Q 2 0 r).measurableSet
  have hCm : MeasurableSet (section3ReflBox Q 2 0 (r + 1)) :=
    (section3_refl_isOpen_box Q 2 0 (r + 1)).measurableSet
  let Cₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨section3ReflBox Q 2 0 (r + 1), section3_refl_isOpen_box Q 2 0 (r + 1)⟩
  have hPeq : (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r} :=
    h.hP.trans (section3_refl_box_zero Q 2 r)
  have hCeq : (Cₒ : Set (EuclideanSpace ℝ (Fin n))) =
      {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r + 1} := section3_refl_box_zero Q 2 (r + 1)
  have hwP : MemLp w 2 (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [h.hP]; exact h.w_L2
  have hDP : MemLp Dw 2 (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [h.hP]; exact h.Dw_L2
  have hΦP : MemLp (fun z => A z (Dw z) + w z • B z - F z) 2
      (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [h.hP]; exact h.flux_memLp hr
  have hsP : MemLp (fun z => inner ℝ (b z) (Dw z) + c z * w z - f z) 2
      (volume.restrict (Pₒ : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [h.hP]; exact h.source_memLp hr
  obtain ⟨hwC, hwLC, hDLC, heqC⟩ := section3_refl_main Q (ρ := 2) hr (by linarith) Pₒ Cₒ hPeq hCeq
    w Dw (fun z => A z (Dw z) + w z • B z - F z)
    (fun z => inner ℝ (b z) (Dw z) + c z * w z - f z) h.weak hwP hDP hΦP hsP
    (fun ζ h1 h2 h3 => by rw [h.hP]; exact h.eqn ζ h1 h2 h3)
  have hflip : (fun z => section3ReflFlipBy Q (section3ReflSigma r (Q z).snd)
      (Dw (section3ReflFold Q r z))) =
      fun z => section3SlabIso Q r z (Dw (section3ReflFold Q r z)) :=
    funext fun z => section3_slab_flipBy_eq Q r z _
  rw [hflip] at hwC hDLC
  have hSC : Metric.ball z₀ ρ ⊆ section3ReflBox Q 2 0 (r + 1) := hball
  have hmono : volume.restrict (Metric.ball z₀ ρ) ≤
      volume.restrict (section3ReflBox Q 2 0 (r + 1)) := Measure.restrict_mono hSC le_rfl
  have hfoldC : ∀ᵐ z ∂(volume.restrict (section3ReflBox Q 2 0 (r + 1))),
      section3ReflFold Q r z ∈ section3ReflBox Q 2 0 r := by
    filter_upwards [ae_restrict_of_ae (section3_slab_ae_fold_mem Q (ρ := 2) hr
      (by linarith : r ≤ r + 1)), ae_restrict_mem hCm] with z hz hzC
    exact hz hzC
  -- measurability of the folded coefficients
  have hAm := (section3_slab_foldA_aesm Q (m := min ν K) (H := r + 1) hr h.A_cont).mono_measure
    hmono
  have hBm := (section3_slab_foldV_aesm Q (H := r + 1) hr
    (h.B_cont.aestronglyMeasurable hPm)).mono_measure hmono
  have hbm := (section3_slab_foldV_aesm Q (H := r + 1) hr h.b_meas).mono_measure hmono
  have hcm := (section3_slab_foldS_aesm Q (H := r + 1) hr h.c_meas).mono_measure hmono
  have hFm := (section3_slab_foldV_aesm Q (H := r + 1) hr
    (h.F_cont.aestronglyMeasurable hPm)).mono_measure hmono
  have hfm := (section3_slab_foldS_aesm Q (H := r + 1) hr h.f_meas).mono_measure hmono
  -- pointwise bounds
  have hAbd : ∀ x ∈ Metric.ball z₀ ρ, ‖section3SlabFoldA Q r (min ν K) A x‖ ≤ 2 * K ∧
      ∀ v, min ν K * ‖v‖ ^ 2 ≤ inner ℝ (section3SlabFoldA Q r (min ν K) A x v) v := by
    intro x _
    obtain ⟨h1, h2⟩ := section3_slab_foldA_bound Q hν hK h.A_bd x
    exact ⟨h1.trans (by linarith), h2⟩
  have hBbd : ∀ x ∈ Metric.ball z₀ ρ, ‖section3SlabFoldV Q r B x‖ ≤ 2 * K ∧
      ‖section3SlabFoldV Q r b x‖ ≤ 2 * K ∧ |section3SlabFoldS Q r c x| ≤ 2 * K := by
    intro x _
    refine ⟨(section3_slab_foldV_bound Q hK.le (fun z hz => (h.B_bd z hz).1) x).trans
      (by linarith), (section3_slab_foldV_bound Q hK.le (fun z hz => (h.B_bd z hz).2.1) x).trans
      (by linarith), (section3_slab_foldS_bound Q hK.le (fun z hz => (h.B_bd z hz).2.2) x).trans
      (by linarith)⟩
  have hdist : ∀ x ∈ Metric.ball z₀ ρ, ∀ y ∈ Metric.ball z₀ ρ, dist x y ≤ 2 := by
    intro x hx y hy
    have := dist_triangle_right x y z₀
    rw [Metric.mem_ball] at hx hy
    linarith
  have hhol : ∀ x ∈ Metric.ball z₀ ρ, ∀ y ∈ Metric.ball z₀ ρ, (Q x).snd = (Q y).snd →
      ‖section3SlabFoldA Q r (min ν K) A x - section3SlabFoldA Q r (min ν K) A y‖ ≤
          2 * K * dist x y ^ (β : ℝ) ∧
        ‖section3SlabFoldV Q r B x - section3SlabFoldV Q r B y‖ ≤ 2 * K * dist x y ^ (β : ℝ) := by
    intro x hx y hy hxy
    exact ⟨section3_slab_foldA_holder Q hK.le hβ1' (fun z hz y hy => (h.lip z hz y hy).1) hxy
      (hSC hx).1 (hSC hy).1 (hdist x hx y hy),
      section3_slab_foldV_lip Q hK.le hβ1' (fun z hz y hy => (h.lip z hz y hy).2) hxy
      (hSC hx).1 (hSC hy).1 (hdist x hx y hy)⟩
  have hFbd : ∀ x ∈ Metric.ball z₀ ρ, ‖section3SlabFoldV Q r F x‖ ≤ K * D ∧
      |section3SlabFoldS Q r f x| ≤ K * D := fun x _ =>
    ⟨section3_slab_foldV_bound Q hKD (fun z hz => (h.F_bd z hz).1) x,
      section3_slab_foldS_bound Q hKD (fun z hz => (h.F_bd z hz).2) x⟩
  have hFhol : ∀ x ∈ Metric.ball z₀ ρ, ∀ y ∈ Metric.ball z₀ ρ, (Q x).snd = (Q y).snd →
      ‖section3SlabFoldV Q r F x - section3SlabFoldV Q r F y‖ ≤ K * D * dist x y ^ (β : ℝ) :=
    fun x hx y hy hxy => section3_slab_foldV_holder Q hKD h.F_hol hxy (hSC hx).1 (hSC hy).1
  -- the folded equation on the ball
  have heqS : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball z₀ ρ →
      ∫ x in Metric.ball z₀ ρ, (fderiv ℝ ψ x)
          (section3SlabFoldA Q r (min ν K) A x
              (section3SlabIso Q r x (Dw (section3ReflFold Q r x))) +
            w (section3ReflFold Q r x) • section3SlabFoldV Q r B x -
            section3SlabFoldV Q r F x) =
        ∫ x in Metric.ball z₀ ρ, (inner ℝ (section3SlabFoldV Q r b x)
            (section3SlabIso Q r x (Dw (section3ReflFold Q r x))) +
          section3SlabFoldS Q r c x * w (section3ReflFold Q r x) - section3SlabFoldS Q r f x) *
            ψ x := by
    intro ψ hψ hψc hψs
    have h1 := heqC ψ hψ hψc (hψs.trans hSC)
    change ∫ z in section3ReflBox Q 2 0 (r + 1), _ = ∫ z in section3ReflBox Q 2 0 (r + 1), _
      at h1
    have hz1 : ∀ x, x ∉ Metric.ball z₀ ρ → x ∉ tsupport ψ := fun x hx h' => hx (hψs h')
    have hz2 : ∀ x, x ∉ section3ReflBox Q 2 0 (r + 1) → x ∉ tsupport ψ :=
      fun x hx h' => hx (hSC (hψs h'))
    have e1 : ∫ x in Metric.ball z₀ ρ, (fderiv ℝ ψ x)
          (section3SlabFoldA Q r (min ν K) A x
              (section3SlabIso Q r x (Dw (section3ReflFold Q r x))) +
            w (section3ReflFold Q r x) • section3SlabFoldV Q r B x -
            section3SlabFoldV Q r F x) =
        ∫ x in section3ReflBox Q 2 0 (r + 1), (fderiv ℝ ψ x)
          (section3SlabFoldA Q r (min ν K) A x
              (section3SlabIso Q r x (Dw (section3ReflFold Q r x))) +
            w (section3ReflFold Q r x) • section3SlabFoldV Q r B x -
            section3SlabFoldV Q r F x) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [fderiv_of_notMem_tsupport ℝ (hz1 x hx), ContinuousLinearMap.zero_apply]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [fderiv_of_notMem_tsupport ℝ (hz2 x hx), ContinuousLinearMap.zero_apply])]
    have e2 : ∫ x in Metric.ball z₀ ρ, (inner ℝ (section3SlabFoldV Q r b x)
            (section3SlabIso Q r x (Dw (section3ReflFold Q r x))) +
          section3SlabFoldS Q r c x * w (section3ReflFold Q r x) - section3SlabFoldS Q r f x) *
            ψ x =
        ∫ x in section3ReflBox Q 2 0 (r + 1), (inner ℝ (section3SlabFoldV Q r b x)
            (section3SlabIso Q r x (Dw (section3ReflFold Q r x))) +
          section3SlabFoldS Q r c x * w (section3ReflFold Q r x) - section3SlabFoldS Q r f x) *
            ψ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (hz1 x hx), mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (hz2 x hx), mul_zero])]
    have hL : ∫ x in section3ReflBox Q 2 0 (r + 1), (fderiv ℝ ψ x)
          (section3SlabFoldA Q r (min ν K) A x
              (section3SlabIso Q r x (Dw (section3ReflFold Q r x))) +
            w (section3ReflFold Q r x) • section3SlabFoldV Q r B x -
            section3SlabFoldV Q r F x) =
        ∫ x in section3ReflBox Q 2 0 (r + 1), (fderiv ℝ ψ x)
          (section3ReflFlipBy Q (section3ReflSigma r (Q x).snd)
            (A (section3ReflFold Q r x) (Dw (section3ReflFold Q r x)) +
              w (section3ReflFold Q r x) • B (section3ReflFold Q r x) -
              F (section3ReflFold Q r x))) := by
      refine setIntegral_congr_ae hCm ?_
      filter_upwards [section3_slab_ae_fold_mem Q (ρ := 2) hr (by linarith : r ≤ r + 1)]
        with x hx hxC
      rw [section3_slab_fold_flux Q (hx hxC), section3_slab_flipBy_eq]
    have hR : ∫ x in section3ReflBox Q 2 0 (r + 1), (inner ℝ (section3SlabFoldV Q r b x)
            (section3SlabIso Q r x (Dw (section3ReflFold Q r x))) +
          section3SlabFoldS Q r c x * w (section3ReflFold Q r x) - section3SlabFoldS Q r f x) *
            ψ x =
        ∫ x in section3ReflBox Q 2 0 (r + 1), (inner ℝ (b (section3ReflFold Q r x))
            (Dw (section3ReflFold Q r x)) + c (section3ReflFold Q r x) * w (section3ReflFold Q r x) -
            f (section3ReflFold Q r x)) * ψ x := by
      refine setIntegral_congr_ae hCm ?_
      filter_upwards [section3_slab_ae_fold_mem Q (ρ := 2) hr (by linarith : r ≤ r + 1)]
        with x hx hxC
      rw [section3_slab_fold_source Q (hx hxC)]
    exact e1.trans (hL.trans (h1.trans (hR.symm.trans e2.symm)))
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball z₀ ρ, Metric.isOpen_ball⟩
  have hUC : U ≤ Cₒ := fun x hx => hSC hx
  obtain ⟨Gr, V, hGr, hV, hb⟩ := hX Q z₀ ρ hρ₀ρ hρ1 U rfl (section3SlabFoldA Q r (min ν K) A)
    (section3SlabFoldV Q r B) (section3SlabFoldV Q r b) (section3SlabFoldV Q r F)
    (section3SlabFoldS Q r c) (section3SlabFoldS Q r f) (fun z => w (section3ReflFold Q r z))
    (fun z => section3SlabIso Q r z (Dw (section3ReflFold Q r z))) (K * D) (K * D) (K * D)
    hAm hBm hbm hcm hFm hfm hAbd hBbd hhol hFbd hFhol (has_weak_gradient_on_mono hwC hUC)
    (hwLC.mono_measure hmono) (hDLC.mono_measure hmono) heqS
  refine ⟨Gr, V, has_weak_gradient_on_mono hwC hUC, hwLC.mono_measure hmono, hGr, ?_, hb.1,
    hb.2⟩
  have hsub : Metric.ball z₀ (ρ / 2) ⊆ section3ReflBox Q 2 0 (r + 1) :=
    (Metric.ball_subset_ball (by linarith [hρ₀.trans_le hρ₀ρ])).trans hSC
  filter_upwards [hV, ae_restrict_of_ae (section3_slab_ae_fold_mem Q (ρ := 2) hr
      (by linarith : r ≤ r + 1)), ae_restrict_mem measurableSet_ball]
    with x hVx hx hxb
  rw [hVx, section3_slab_fold_flux Q (hx (hsub hxb))]

end SlabDong

end PaperFormalization.Internal

end
