module

public import PaperFormalization.Internal.Section2MatrixHolderDefs
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
import PaperFormalization.Internal.Section2MatrixHolderShape
import PaperFormalization.Internal.Section2MatrixHolderLocal
import PaperFormalization.Internal.Section2MatrixHolderMorrey
import PaperFormalization.Internal.Section2MatrixCaccioppoli
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Matrix Hölder estimate (GT 8.36 route): the final localisation at `p = n/(1-β)` and the Morrey step

From `∇u ∈ L^{p₀}(W ∩ B(x₀,ρ))` (end of the iteration), a cutoff `= 1` on `B(x₀,r)` localises `u` onto the
collar `K` with `∇(ηu) ∈ L^{n/(1-β)}(K)` (the fixed-shape Dong–Li estimate), and the Morrey bound of `K` gives the `C^β` representative. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The Sobolev exponent of the final step. -/
theorem section2_matrix_holder_final_exponent {n : ℕ} (hn : 2 ≤ n) {β : ℝ≥0} (hβ1 : β < 1) :
    0 < (n : ℝ) / (1 - (β : ℝ)) * n / ((n : ℝ) / (1 - (β : ℝ)) + n) ∧
    (n : ℝ) / (1 - (β : ℝ)) * n / ((n : ℝ) / (1 - (β : ℝ)) + n) ≤ (n : ℝ) / (1 - (β : ℝ)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hβR1 : (β : ℝ) < 1 := hβ1
  have hPpos : 0 < (n : ℝ) / (1 - (β : ℝ)) := div_pos (by linarith) (by linarith)
  refine ⟨div_pos (mul_pos hPpos (by linarith)) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Caccioppoli start of the iteration on the translated collar: `‖∇u‖_{L²(W ∩ B(x₀,2r))}` with the surface
factor bounded by `𝓗^{n-1}(∂B)` (translation invariant). -/
theorem section2_matrix_holder_start {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ (B K : 𝒪 n) (c x₀ : 𝔼 n) (W : 𝒪 n)
      (hWb : Bornology.IsBounded (W : Set (𝔼 n))) (hWL : Geometry.has_lipschitz_boundary W),
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)) (frontier (B : Set (𝔼 n))) < ⊤ →
      (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) =
        Metric.ball x₀ (4 * r) \ closure ((fun x => x + c) '' (B : Set (𝔼 n))) →
      Metric.ball x₀ (4 * r) \ closure ((fun x => x + c) '' (B : Set (𝔼 n))) ⊆ (K : Set (𝔼 n)) →
      Disjoint (K : Set (𝔼 n)) (closure ((fun x => x + c) '' (B : Set (𝔼 n)))) →
      frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r) ⊆
        frontier (K : Set (𝔼 n)) →
      ∀ (u : ↥(Sobolev.h1_subspace W)) (q : 𝔼 n → ℝ) (Ku Kq : ℝ), 0 ≤ Ku → 0 ≤ Kq →
      eLpNorm (u.val.fst : 𝔼 n → ℝ) ∞
        (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r))) ≤ ENNReal.ofReal Ku →
      AEStronglyMeasurable q ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r))) →
      (∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r)), |q x| ≤ Kq) →
      (∀ v : ↥(Sobolev.h1_subspace W),
        (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict
          ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 →
        (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
          ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x
            ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
              (frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r))) →
      MemLp (u.val.snd : 𝔼 n → 𝔼 n) 2 (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (2 * r))) ∧
      eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) 2
          (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (2 * r))) ≤
        ENNReal.ofReal (Ca * (1 + ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n))
          (frontier (B : Set (𝔼 n)))).toReal)) * ENNReal.ofReal (Ku + Kq) := by
  obtain ⟨Ca, hCa, hcac⟩ := section2_matrix_caccioppoli n hn r hr
  refine ⟨Ca, hCa, ?_⟩
  intro B K c x₀ W hWb hWL hBfin hWD hDK hKD hfr u q Ku Kq hKu hKq hu hqm hqK hid
  have hΓW := section2_matrix_holder_frontier_sub hWD hDK hKD hfr
  have hΓ : (frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r)) ∩
      Metric.ball x₀ (4 * r) =
      frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r) := by
    rw [Set.inter_assoc, Set.inter_self]
  have hqm' : AEStronglyMeasurable q ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict ((frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩
        Metric.ball x₀ (4 * r)) ∩ Metric.ball x₀ (4 * r))) :=
    (congrArg (fun S : Set (𝔼 n) => AEStronglyMeasurable q
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict S)) hΓ).mpr hqm
  have hqK' : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      ((frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r)) ∩
        Metric.ball x₀ (4 * r)), |q x| ≤ Kq :=
    (congrArg (fun S : Set (𝔼 n) => ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (𝔼 n)).restrict S, |q x| ≤ Kq) hΓ).mpr hqK
  have hid' : ∀ v : ↥(Sobolev.h1_subspace W),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict
        ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 →
      (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
        ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            ((frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r)) ∩
              Metric.ball x₀ (4 * r)) :=
    (congrArg (fun S : Set (𝔼 n) => ∀ v : ↥(Sobolev.h1_subspace W),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict
        ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 →
      (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
        ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict S) hΓ).mpr hid
  have hE0 := hcac x₀ W hWb hWL _ hΓW u q Ku Kq hKu hKq hu hqm' hqK' hid'
  have e1 : ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      ((frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r)) ∩
        Metric.ball x₀ (4 * r))) Set.univ =
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n))
        (frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r)) :=
    (Measure.restrict_apply_univ _).trans
      (congrArg (fun S : Set (𝔼 n) => (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)) S) hΓ)
  have hσ : (((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      ((frontier ((fun x => x + c) '' (B : Set (𝔼 n))) ∩ Metric.ball x₀ (4 * r)) ∩
        Metric.ball x₀ (4 * r))) Set.univ).toReal
        ≤ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n))
          (frontier (B : Set (𝔼 n)))).toReal :=
    (le_of_eq (congrArg ENNReal.toReal e1)).trans (ENNReal.toReal_mono hBfin.ne
      ((measure_mono Set.inter_subset_left).trans
        (le_of_eq (section2_matrix_holder_hausdorff_translate B c))))
  refine ⟨(Lp.memLp _).mono_measure (Measure.restrict_mono_set volume Set.inter_subset_left),
    hE0.trans ?_⟩
  have hH0 : 0 ≤ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n))
      (frontier (B : Set (𝔼 n)))).toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul (mul_nonneg hCa.le (add_nonneg zero_le_one hH0))]
  apply ENNReal.ofReal_le_ofReal
  have hKK : 0 ≤ Ku + Kq := by linarith
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_left hσ 1) (mul_nonneg hCa.le hKK)
  linarith

/-- The final localisation and Morrey step, with the explicit constant. -/
theorem section2_matrix_holder_final {n : ℕ} (hn : 2 ≤ n) {β : ℝ≥0} (hβ1 : β < 1) {W K : 𝒪 n}
    (hWb : Bornology.IsBounded (W : Set (𝔼 n))) (hWL : Geometry.has_lipschitz_boundary W)
    {x₀ : 𝔼 n} {r : ℝ} (hr : 0 < r) {D : Set (𝔼 n)}
    (hWD : (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) = Metric.ball x₀ (4 * r) \ closure D)
    (hDK : Metric.ball x₀ (4 * r) \ closure D ⊆ (K : Set (𝔼 n)))
    (hKD : Disjoint (K : Set (𝔼 n)) (closure D))
    (hfr : frontier D ∩ Metric.ball x₀ (4 * r) ⊆ frontier (K : Set (𝔼 n)))
    (u : ↥(Sobolev.h1_subspace W)) (q : 𝔼 n → ℝ) {Ku Kq : ℝ} (hKu : 0 ≤ Ku) (hKq : 0 ≤ Kq)
    (hu : eLpNorm (u.val.fst : 𝔼 n → ℝ) ∞
      (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r))) ≤ ENNReal.ofReal Ku)
    (hqm : AEStronglyMeasurable q ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier D ∩ Metric.ball x₀ (4 * r))))
    (hqK : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier D ∩ Metric.ball x₀ (4 * r)), |q x| ≤ Kq)
    (hid : ∀ v : ↥(Sobolev.h1_subspace W),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict ((W : Set (𝔼 n)) \ Metric.closedBall x₀ (3 * r))] 0 →
      (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (𝔼 n))) =
        ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : 𝔼 n → ℝ) x
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
            (frontier D ∩ Metric.ball x₀ (4 * r)))
    {Nf CM Lf ρ p₀ : ℝ} {An V₀ : ℝ≥0∞}
    (hNf : section2_matrix_e1_grad_bound n ((n : ℝ) / (1 - (β : ℝ))) K Nf)
    (hM : section2_matrix_morrey_bound n β K CM)
    (hvolK : volume (K : Set (𝔼 n)) = V₀) (hV₀ : V₀ < ⊤)
    (hρr : r ≤ ρ) (hρ : ρ ≤ 2 * r) (hLf : 0 ≤ Lf)
    (hsPle : (n : ℝ) / (1 - (β : ℝ)) * n / ((n : ℝ) / (1 - (β : ℝ)) + n) ≤ p₀)
    (hcut : ∃ η : 𝔼 n → ℝ, ContDiff ℝ ∞ η ∧ (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧
      tsupport η ⊆ Metric.ball x₀ ρ ∧ (∀ y ∈ Metric.ball x₀ r, η y = 1) ∧
      (∀ y ∈ Metric.ball x₀ r, gradient η y = 0) ∧
      (∀ y, y ∉ Metric.ball x₀ ρ → gradient η y = 0) ∧
      (∀ y, ‖gradient η y‖ ≤ Lf) ∧ Continuous (gradient η))
    (hG : MemLp (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p₀)
        (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ)) ∧
      eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal p₀)
        (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ ρ)) ≤ An * ENNReal.ofReal (Ku + Kq)) :
    ∃ w : 𝔼 n → ℝ,
      w =ᵐ[volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ r)] (u.val.fst : 𝔼 n → ℝ) ∧
      ContinuousOn w (closure ((W : Set (𝔼 n)) ∩ Metric.ball x₀ r)) ∧
      Section3.section3SupNorm ((W : Set (𝔼 n)) ∩ Metric.ball x₀ r) w +
        Section3.section3HolderSeminorm β ((W : Set (𝔼 n)) ∩ Metric.ball x₀ r) w ≤
      ENNReal.ofReal CM * (V₀ ^ (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))).toReal⁻¹ +
        ENNReal.ofReal Nf *
          (volume (Metric.ball (0 : 𝔼 n) ρ) ^
              (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))).toReal⁻¹ * ENNReal.ofReal Lf +
            ENNReal.ofReal Lf * (An * volume (Metric.ball (0 : 𝔼 n) ρ) ^
              (1 / (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)) * n /
                  ((n : ℝ) / (1 - (β : ℝ)) + n))).toReal -
                1 / (ENNReal.ofReal p₀).toReal)) + 1)) * ENNReal.ofReal (Ku + Kq) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hβR1 : (β : ℝ) < 1 := hβ1
  have hPpos : 0 < (n : ℝ) / (1 - (β : ℝ)) := div_pos (by linarith) (by linarith)
  have hsP := (section2_matrix_holder_final_exponent hn hβ1).1
  obtain ⟨η, hη, hη01, hηs, hη1, hdη1, hdη0, hdη, hdηc⟩ := hcut
  obtain ⟨v, hv1, hvm, -, -, hvb⟩ := section2_matrix_holder_local_step hn hWb hWL hr hWD hDK hKD
    hfr u q hKu hKq hu hqm hqK hid hNf hsP hsPle hη hη01 hηs (by linarith) hρr hη1 hdη1 hdη0
    hdη hdηc hG.1
  have hfb := section2_matrix_holder_fst_bound hWD hDK hKD u hKu hu v hη01
    (hηs.trans (Metric.ball_subset_ball (by linarith))) hv1
  have hKfin : volume (K : Set (𝔼 n)) < ⊤ := hvolK ▸ hV₀
  have hS : (W : Set (𝔼 n)) ∩ Metric.ball x₀ r ⊆ (K : Set (𝔼 n)) := by
    rintro z ⟨hzW, hzb⟩
    have hz : z ∈ (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) :=
      ⟨hzW, Metric.ball_subset_ball (by linarith) hzb⟩
    rw [hWD] at hz
    exact hDK hz
  have hu' : (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ r)]
      (u.val.fst : 𝔼 n → ℝ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS hv1,
      ae_restrict_mem (W.isOpen.measurableSet.inter measurableSet_ball)] with x hx hxS
    rw [hx, hη1 x hxS.2, one_mul]
  obtain ⟨w, hw1, hw2, hw3⟩ := section2_matrix_holder_morrey_step hM hKfin v hfb hvm hS _ hu'
  refine ⟨w, hw1, hw2, hw3.trans ?_⟩
  have hfinal : eLpNorm (v.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ))))
      (volume.restrict (K : Set (𝔼 n))) ≤ ENNReal.ofReal Nf *
          (volume (Metric.ball (0 : 𝔼 n) ρ) ^
              (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))).toReal⁻¹ * ENNReal.ofReal Lf +
            ENNReal.ofReal Lf * (An * volume (Metric.ball (0 : 𝔼 n) ρ) ^
              (1 / (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)) * n /
                  ((n : ℝ) / (1 - (β : ℝ)) + n))).toReal -
                1 / (ENNReal.ofReal p₀).toReal)) + 1) * ENNReal.ofReal (Ku + Kq) := by
    refine hvb.trans ?_
    rw [Measure.addHaar_ball_center]
    have e1 : ENNReal.ofReal (Ku * Lf) ≤ ENNReal.ofReal Lf * ENNReal.ofReal (Ku + Kq) := by
      rw [← ENNReal.ofReal_mul hLf]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have e3 : ENNReal.ofReal Kq ≤ ENNReal.ofReal (Ku + Kq) := ENNReal.ofReal_le_ofReal (by linarith)
    calc _ ≤ ENNReal.ofReal Nf *
          (volume (Metric.ball (0 : 𝔼 n) ρ) ^
              (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))).toReal⁻¹ *
              (ENNReal.ofReal Lf * ENNReal.ofReal (Ku + Kq)) +
            ENNReal.ofReal Lf * ((An * ENNReal.ofReal (Ku + Kq)) *
              volume (Metric.ball (0 : 𝔼 n) ρ) ^
              (1 / (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)) * n /
                  ((n : ℝ) / (1 - (β : ℝ)) + n))).toReal -
                1 / (ENNReal.ofReal p₀).toReal)) +
            ENNReal.ofReal (Ku + Kq)) :=
          mul_le_mul_right (add_le_add (add_le_add (mul_le_mul_right e1 _)
            (mul_le_mul_right (mul_le_mul_left hG.2 _) _)) e3) _
      _ = _ := by ring
  have eu : ENNReal.ofReal Ku ≤ ENNReal.ofReal (Ku + Kq) := ENNReal.ofReal_le_ofReal (by linarith)
  rw [hvolK]
  calc _ ≤ ENNReal.ofReal CM * (V₀ ^ (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))).toReal⁻¹ *
          ENNReal.ofReal (Ku + Kq) + _) :=
        mul_le_mul_right (add_le_add (mul_le_mul_right eu _) hfinal) _
    _ = _ := by ring

end PaperFormalization.Internal

end
