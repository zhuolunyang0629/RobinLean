module

public import PaperFormalization.Internal.Section2MatrixHolderLocal
import PaperFormalization.Internal.Section2MatrixHolderTransport
import PaperFormalization.Internal.Section2MatrixCaccioppoli
import PaperFormalization.Internal.Section2RigidSets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Matrix Hölder estimate (GT 8.36 route): exponents, collar geometry and the bound of the localised function

* the exponent sequence `p j = 1 / max (1/2 - j/n) ((1-β)/n)` (`p 0 = 2`, `p n = n/(1-β)`, Sobolev steps);
* the collar data of `B` at `y`, translated by `c`, give the localisation hypotheses at `x₀ = y + c`;
* `∂D ∩ B(x₀,4r) ⊆ ∂W` (the `Γ` of the Caccioppoli estimate), translation invariance of `𝓗^{n-1}(∂D)`;
* `|ηu| ≤ Ku` on the collar. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The exponent sequence of the iteration. -/
noncomputable def section2_matrix_holder_exponent (n : ℕ) (β : ℝ≥0) (j : ℕ) : ℝ :=
  1 / max (1 / 2 - (j : ℝ) / n) ((1 - (β : ℝ)) / n)

theorem section2_matrix_holder_exponent_spec {n : ℕ} (hn : 2 ≤ n) {β : ℝ≥0} (hβ : 0 < β)
    (hβ1 : β < 1) :
    section2_matrix_holder_exponent n β 0 = 2 ∧
    section2_matrix_holder_exponent n β n = (n : ℝ) / (1 - (β : ℝ)) ∧
    ∀ j : ℕ, (n : ℝ) / ((n : ℝ) - 1) < section2_matrix_holder_exponent n β (j + 1) ∧
      2 ≤ section2_matrix_holder_exponent n β (j + 1) ∧
      0 < section2_matrix_holder_exponent n β (j + 1) * n /
        (section2_matrix_holder_exponent n β (j + 1) + n) ∧
      section2_matrix_holder_exponent n β (j + 1) * n /
          (section2_matrix_holder_exponent n β (j + 1) + n) ≤
        section2_matrix_holder_exponent n β j := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hβR : (0 : ℝ) < β := hβ
  have hβR1 : (β : ℝ) < 1 := hβ1
  have hb0 : 0 < (1 - (β : ℝ)) / n := div_pos (by linarith) hn0
  have hbh : (1 - (β : ℝ)) / n < 1 / 2 := by
    rw [div_lt_iff₀ hn0]
    nlinarith
  refine ⟨?_, ?_, fun j => ?_⟩
  · simp only [section2_matrix_holder_exponent, Nat.cast_zero, zero_div, sub_zero]
    rw [max_eq_left hbh.le]
    norm_num
  · simp only [section2_matrix_holder_exponent]
    rw [div_self hn0.ne', max_eq_right (by linarith), one_div_div]
  · simp only [section2_matrix_holder_exponent]
    set m := max (1 / 2 - ((j + 1 : ℕ) : ℝ) / n) ((1 - (β : ℝ)) / n) with hm
    set m0 := max (1 / 2 - (j : ℝ) / n) ((1 - (β : ℝ)) / n) with hm0
    have hmpos : 0 < m := lt_of_lt_of_le hb0 (le_max_right _ _)
    have hm0pos : 0 < m0 := lt_of_lt_of_le hb0 (le_max_right _ _)
    have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / n := by positivity
    have hmh : m < 1 / 2 := max_lt (by linarith) hbh
    have hkey : m0 ≤ m + 1 / n := by
      refine max_le ?_ ?_
      · have h1 : 1 / 2 - ((j + 1 : ℕ) : ℝ) / n ≤ m := le_max_left _ _
        have h2 : ((j + 1 : ℕ) : ℝ) / n = (j : ℝ) / n + 1 / n := by
          push_cast
          ring
        linarith
      · have h1 : (1 - (β : ℝ)) / n ≤ m := le_max_right _ _
        have h2 : (0 : ℝ) < 1 / n := by positivity
        linarith
    have hp : 2 < 1 / m := by
      rw [lt_one_div (by norm_num) hmpos]
      linarith
    have hnn : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have ht : 0 < 1 / m := one_div_pos.2 hmpos
    refine ⟨by linarith, by linarith, div_pos (mul_pos ht hn0) (add_pos ht hn0), ?_⟩
    have h3 : (n : ℝ) * m0 ≤ n * m + 1 := by
      have h := mul_le_mul_of_nonneg_left hkey hn0.le
      rwa [mul_add, mul_one_div_cancel hn0.ne'] at h
    have hnm : 1 / m * (n * m + 1) = n + 1 / m := by
      rw [mul_add, mul_one, mul_comm (n : ℝ) m, ← mul_assoc, one_div_mul_cancel hmpos.ne', one_mul]
    rw [div_le_div_iff₀ (add_pos ht hn0) hm0pos]
    calc 1 / m * n * m0 = 1 / m * (n * m0) := by ring
      _ ≤ 1 / m * (n * m + 1) := mul_le_mul_of_nonneg_left h3 ht.le
      _ = n + 1 / m := hnm
      _ = 1 * (1 / m + n) := by ring

/-- Translates of open sets, as `Opens`. -/
def section2_matrix_holder_translate {n : ℕ} (K : 𝒪 n) (c : 𝔼 n) : 𝒪 n :=
  ⟨(fun x => x + c) '' (K : Set (𝔼 n)), isOpenMap_add_right c _ K.isOpen⟩

theorem section2_matrix_holder_translate_sets {n : ℕ} (c : 𝔼 n) (S : Set (𝔼 n)) :
    closure ((fun x => x + c) '' S) = (fun x => x + c) '' closure S ∧
    frontier ((fun x => x + c) '' S) = (fun x => x + c) '' frontier S := by
  have h := section2_rigid_sets n (LinearIsometryEquiv.refl ℝ (𝔼 n)) c S
  simp only [LinearIsometryEquiv.coe_refl, id_eq] at h
  exact h

/-- The collar data of `B` at `y`, translated by `c`, give the localisation hypotheses at `y + c`. -/
theorem section2_matrix_holder_geometry {n : ℕ} {B K₀ : 𝒪 n} {r₀ r : ℝ} (hrr₀ : r ≤ r₀)
    (hK₀B : Disjoint (K₀ : Set (𝔼 n)) (closure (B : Set (𝔼 n)))) {y : 𝔼 n}
    (h1 : Metric.ball y (4 * r₀) \ closure (B : Set (𝔼 n)) ⊆ (K₀ : Set (𝔼 n)))
    (h2 : frontier (B : Set (𝔼 n)) ∩ Metric.ball y (4 * r₀) ⊆ frontier (K₀ : Set (𝔼 n)))
    (c x₀ : 𝔼 n) (hx₀ : y + c = x₀) :
    Metric.ball x₀ (4 * r) \ closure ((fun x => x + c) '' (B : Set (𝔼 n))) ⊆
        ((section2_matrix_holder_translate K₀ c : 𝒪 n) : Set (𝔼 n)) ∧
      Disjoint ((section2_matrix_holder_translate K₀ c : 𝒪 n) : Set (𝔼 n))
        (closure ((fun x => x + c) '' (B : Set (𝔼 n)))) ∧
      frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r) ⊆
        frontier ((section2_matrix_holder_translate K₀ c : 𝒪 n) : Set (𝔼 n)) := by
  have hball : ∀ z, z ∈ Metric.ball x₀ (4 * r) → z + -c ∈ Metric.ball y (4 * r₀) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have he : z + -c - y = z - x₀ := by rw [← hx₀]; abel
    rw [he]
    linarith
  have hK : ((section2_matrix_holder_translate K₀ c : 𝒪 n) : Set (𝔼 n)) =
      (fun x => x + c) '' (K₀ : Set (𝔼 n)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨hz, hzD⟩
    rw [(section2_matrix_holder_translate_sets c _).1, Set.image_add_right] at hzD
    rw [hK, Set.image_add_right]
    exact h1 ⟨hball z hz, hzD⟩
  · rw [hK, (section2_matrix_holder_translate_sets c _).1]
    exact (Set.disjoint_image_iff (add_left_injective c)).2 hK₀B
  · rintro z ⟨hz, hzb⟩
    rw [(section2_matrix_holder_translate_sets c _).2, Set.image_add_right] at hz
    rw [hK, (section2_matrix_holder_translate_sets c _).2, Set.image_add_right]
    exact h2 ⟨hz, hball z hzb⟩

/-- `∂D ∩ B(x₀,4r) ⊆ ∂W`. -/
theorem section2_matrix_holder_frontier_sub {n : ℕ} {W K : 𝒪 n} {x₀ : 𝔼 n} {r : ℝ}
    {D : Set (𝔼 n)}
    (hWD : (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) = Metric.ball x₀ (4 * r) \ closure D)
    (hDK : Metric.ball x₀ (4 * r) \ closure D ⊆ (K : Set (𝔼 n)))
    (hKD : Disjoint (K : Set (𝔼 n)) (closure D))
    (hfr : frontier D ∩ Metric.ball x₀ (4 * r) ⊆ frontier (K : Set (𝔼 n))) :
    frontier D ∩ Metric.ball x₀ (4 * r) ⊆ frontier (W : Set (𝔼 n)) := by
  rintro z ⟨hzD, hzb⟩
  have hzK : z ∈ closure (K : Set (𝔼 n)) := frontier_subset_closure (hfr ⟨hzD, hzb⟩)
  rw [W.isOpen.frontier_eq]
  refine ⟨?_, fun hzW => ?_⟩
  · have h := Metric.isOpen_ball.inter_closure ⟨hzb, hzK⟩
    rw [section2_matrix_holder_inter_eq le_rfl hWD hDK hKD] at h
    exact closure_mono Set.inter_subset_left h
  · have h : z ∈ (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) := ⟨hzW, hzb⟩
    rw [hWD] at h
    exact h.2 (frontier_subset_closure hzD)

/-- `𝓗^{n-1}(∂(B + c)) = 𝓗^{n-1}(∂B)`. -/
theorem section2_matrix_holder_hausdorff_translate {n : ℕ} (B : 𝒪 n) (c : 𝔼 n) :
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n))
        (frontier ((fun x => x + c) '' (B : Set (𝔼 n)))) =
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)) (frontier (B : Set (𝔼 n))) := by
  obtain ⟨-, hsurf, -⟩ := section2_matrix_translate_measures c B
    (section2_matrix_holder_translate B c) rfl
  have h := hsurf.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
  simp only [RigidSigma, Set.preimage_univ, Measure.restrict_apply_univ] at h
  exact h.symm

/-- The localised function is bounded by `Ku` on the collar. -/
theorem section2_matrix_holder_fst_bound {n : ℕ} {W K : 𝒪 n} {x₀ : 𝔼 n} {r : ℝ}
    {D : Set (𝔼 n)}
    (hWD : (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) = Metric.ball x₀ (4 * r) \ closure D)
    (hDK : Metric.ball x₀ (4 * r) \ closure D ⊆ (K : Set (𝔼 n)))
    (hKD : Disjoint (K : Set (𝔼 n)) (closure D))
    (u : ↥(Sobolev.h1_subspace W)) {Ku : ℝ} (hKu : 0 ≤ Ku)
    (hu : eLpNorm (u.val.fst : 𝔼 n → ℝ) ∞
      (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r))) ≤ ENNReal.ofReal Ku)
    (v : ↥(Sobolev.h1_subspace K)) {η : 𝔼 n → ℝ} (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hηs : tsupport η ⊆ Metric.ball x₀ (4 * r))
    (hv : (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (K : Set (𝔼 n))]
      fun x => η x * (u.val.fst : 𝔼 n → ℝ) x) :
    ∀ᵐ x ∂volume.restrict (K : Set (𝔼 n)), ‖(v.val.fst : 𝔼 n → ℝ) x‖ ≤ Ku := by
  have hess := section2_matrix_caccioppoli_ess (W := W) measurableSet_ball
    (Lp.stronglyMeasurable u.val.fst).aestronglyMeasurable hKu hu
  rw [ae_restrict_iff' W.isOpen.measurableSet] at hess
  filter_upwards [hv, ae_restrict_of_ae hess, ae_restrict_mem K.isOpen.measurableSet] with
    x hx hux hxK
  rw [hx, Real.norm_eq_abs, abs_mul]
  by_cases hxb : x ∈ Metric.ball x₀ (4 * r)
  · have hxW : x ∈ (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) := by
      rw [← section2_matrix_holder_inter_eq le_rfl hWD hDK hKD]
      exact ⟨hxb, hxK⟩
    have hη1 : |η x| ≤ 1 := abs_le.2 ⟨by linarith [(hη01 x).1], (hη01 x).2⟩
    calc |η x| * |(u.val.fst : 𝔼 n → ℝ) x| ≤ 1 * Ku :=
          mul_le_mul hη1 (hux hxW.1 hxb) (abs_nonneg _) zero_le_one
      _ = Ku := one_mul _
  · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxb (hηs h)
    rw [h0, abs_zero, zero_mul]
    exact hKu

end PaperFormalization.Internal

end
