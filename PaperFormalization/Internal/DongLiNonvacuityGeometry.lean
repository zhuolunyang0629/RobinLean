module

public import PaperFormalization.Internal.DongLiNonvacuityBasic
public import PaperFormalization.Internal.DongLiNonvacuityScalar
public import PaperFormalization.Internal.DongLiNonvacuityCoordinates
public import PaperFormalization.Frozen.DongLiAssumptionIdentity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The disk charts and the shifted-cylinder measure condition for the Dong–Li witness. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem dongli_disk_lipschitz_domain (R : ℝ) (hR : 0 < R) (hR' : R ≤ 1 / 16) :
    dongli_lipschitz_domain 2 4 R ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ := by
  refine ⟨by norm_num, hR, ?_⟩
  intro x hx
  have hnx : ‖x‖ = 1 := by
    simpa using Metric.frontier_ball_subset_sphere hx
  exact (dongli_disk_inward_coordinates x hnx).elim fun Q hQ =>
    dongli_disk_graph_extension.elim fun ψ hψ => by
      refine ⟨Q, ψ, hψ.1, ?_⟩
      intro z hz
      have hz' : ‖z - x‖ < R := by simpa [dist_eq_norm] using hz
      have hcoord : ‖Q (z - x)‖ < R := by rwa [Q.norm_map]
      have ha : ‖(Q (z - x)).ofLp.1‖ ≤ 1 / 2 :=
        (WithLp.norm_fst_le (dongli_E 1) (Q (z - x))).trans (by linarith)
      have ht : (Q (z - x)).ofLp.2 < 1 := by
        have h := WithLp.norm_snd_le (dongli_E 1) (Q (z - x))
        rw [Real.norm_eq_abs] at h
        exact ((le_abs_self _).trans h).trans_lt (by linarith)
      rw [hψ.2 _ ha]
      change dist z 0 < 1 ↔ _
      rw [dist_zero_right]
      rw [← dongli_disk_graph_iff _ _ ht, ← dongli_disk_norm_sq x z Q hQ]
      constructor <;> intro h <;> nlinarith [norm_nonneg z]

theorem dongli_horizontal_ball_volume (r : ℝ) :
    volume (Metric.ball (0 : dongli_E 1) r) = ENNReal.ofReal (2 * r) := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]
  norm_num [mul_comm]
  rw [ENNReal.ofReal_mul' (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem dongli_disk_strip_volume (x : dongli_E 2)
    (Q : dongli_E 2 ≃ₗᵢ[ℝ] dongli_Y 2)
    (hx : Q x = WithLp.toLp 2 (0, (-1 : ℝ)))
    (r θ : ℝ) (hr : 0 < r) (hθ : 2 * r ≤ θ) :
    let o := (1 - r ^ 2) • x
    let y := fun z => (Q (z - o)).ofLp
    volume {z : dongli_E 2 | z ∈ Metric.ball 0 1 ∧ ‖(y z).1‖ < r ∧
      -(4 * r) < (y z).2 ∧ (y z).2 < 0} ≤
      ENNReal.ofReal θ * volume (Metric.ball (0 : dongli_E 2) r) := by
  dsimp only
  let o := (1 - r ^ 2) • x
  let F : dongli_E 2 → dongli_E 1 × ℝ := fun z => (Q (z - o)).ofLp
  have hF : MeasurePreserving F :=
    (WithLp.volume_preserving_ofLp (dongli_E 1) ℝ).comp
      (Q.measurePreserving.comp (measurePreserving_sub_right volume o))
  have hsub : {z : dongli_E 2 | z ∈ Metric.ball 0 1 ∧ ‖(F z).1‖ < r ∧
      -(4 * r) < (F z).2 ∧ (F z).2 < 0} ⊆
      F ⁻¹' (Metric.ball (0 : dongli_E 1) r ×ˢ Set.Ioo (-(r ^ 2)) 0) := by
    intro z hz
    refine ⟨by simpa using hz.2.1, ?_, hz.2.2.2⟩
    apply dongli_disk_negative_strip r ‖(F z).1‖ (F z).2
    rw [← dongli_disk_shifted_norm_sq x z Q hx (r ^ 2)]
    have hn : ‖z‖ < 1 := by simpa using hz.1
    nlinarith [norm_nonneg z]
  calc
    _ ≤ volume (F ⁻¹' (Metric.ball (0 : dongli_E 1) r ×ˢ Set.Ioo (-(r ^ 2)) 0)) :=
      measure_mono hsub
    _ = volume (Metric.ball (0 : dongli_E 1) r) * volume (Set.Ioo (-(r ^ 2)) 0) := by
      rw [hF.measure_preimage (measurableSet_ball.prod measurableSet_Ioo).nullMeasurableSet]
      exact Measure.prod_prod _ _
    _ = ENNReal.ofReal (2 * r) * ENNReal.ofReal (r ^ 2) := by
      rw [dongli_horizontal_ball_volume, Real.volume_Ioo, sub_neg_eq_add, zero_add]
    _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (r ^ 2) :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hθ) _
    _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal Real.pi) := by
      apply mul_le_mul_right
      apply le_mul_of_one_le_right (bot_le)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.two_le_pi])
    _ = ENNReal.ofReal θ * volume (Metric.ball (0 : dongli_E 2) r) := by
      rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_pow hr.le]

theorem dongli_disk_assumption_identity (R θ : ℝ) (hR : 0 < R)
    (hR' : R ≤ 1 / 16) (hθ : 2 * R ≤ θ) :
    dongli_assumption_identity 2 4 R θ ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ := by
  refine ⟨by norm_num, hR, by linarith, ?_, ?_⟩
  · intro x hx r hr hrR hball
    exact ⟨dongli_plane_split, dongli_identity_oscillation_nonneg 2 r θ hr (by linarith)⟩
  · intro x hx r hr hrR
    have hnx : ‖x‖ = 1 := by
      simpa using Metric.frontier_ball_subset_sphere hx
    have hrr : r ≤ 1 / 16 := hrR.trans hR'
    exact (dongli_disk_inward_coordinates x hnx).elim fun Q hQ => by
      let o := (1 - r ^ 2) • x
      let y := fun z => (Q (z - o)).ofLp
      have hyx : y x = (0, -(r ^ 2)) := by
        rw [show y x = (Q (x - (1 - r ^ 2) • x)).ofLp from rfl,
          dongli_disk_shifted_boundary x Q hQ]
      refine ⟨o, Q, ?_, ?_, ?_,
        dongli_identity_oscillation_nonneg 2 r θ hr (by linarith), ?_, ?_, ?_⟩
      · change (y x).1 = 0
        rw [hyx]
      · change -(4 * r) < (y x).2
        rw [hyx]
        have : r ^ 2 ≤ r / 16 := by nlinarith
        dsimp only
        linarith
      · change (y x).2 ≤ 0
        rw [hyx]
        exact neg_nonpos.mpr (sq_nonneg r)
      · intro z ha ht ht'
        change dist z 0 < 1
        rw [dist_zero_right]
        have hs := dongli_disk_positive_cylinder r ‖(y z).1‖ (y z).2 hr hrr
          (norm_nonneg _) ha ht ht'
        rw [← dongli_disk_shifted_norm_sq x z Q hQ (r ^ 2)] at hs
        nlinarith [norm_nonneg z]
      · intro z ha ht ht' hz
        have hn : ‖z‖ < 1 := by simpa using hz
        apply dongli_disk_lower_exclusion r ‖(y z).1‖ (y z).2 hr hrr ht'
        rw [← dongli_disk_shifted_norm_sq x z Q hQ (r ^ 2)]
        nlinarith [norm_nonneg z]
      · exact dongli_disk_strip_volume x Q hQ r θ hr (by linarith)

end PaperFormalization.Internal

end
