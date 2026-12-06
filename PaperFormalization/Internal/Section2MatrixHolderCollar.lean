module

public import PaperFormalization.Internal.Section2MatrixHolderDefs
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
import PaperFormalization.Internal.Section2MatrixHolderShape
import PaperFormalization.Internal.Section2MatrixHolderIterate
import PaperFormalization.Internal.Section2MatrixHolderFinal
import PaperFormalization.Internal.Section2MatrixHolderTransport
import PaperFormalization.Internal.Section2MatrixCaccioppoli
import PaperFormalization.Internal.LipschitzBoundaryMeasure
import PaperFormalization.Internal.Section2RegBridgeN08
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Matrix Hölder estimate (GT 8.36 route): the estimate for one collar shape

For one collar shape `K₀` of `B` (see the collar shapes) and a radius `r`, all constants (the Caccioppoli estimate, the fixed-shape Dong–Li estimate at the exponents
`p j`, cutoffs, Morrey) are chosen before the translation `c`, the point `x₀`, the domain and the data;
then the Caccioppoli estimate starts the iteration in `L²`, `section2_matrix_holder_iterate` reaches `p n = n/(1-β)` and
`section2_matrix_holder_final` concludes on the translated collar `K₀ + c`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The per-placement conclusion of the matrix local Hölder estimate for one collar shape `K₀` of `B` with constant `T`. -/
def section2_matrix_holder_collar_concl {n : ℕ} (hn : 2 ≤ n) (β : ℝ≥0) (B K₀ : 𝒪 n)
    (r₀ r T : ℝ) : Prop :=
    ∀ (c x₀ y : 𝔼 n), y + c = x₀ →
      Metric.ball y (4 * r₀) \ closure (B : Set (𝔼 n)) ⊆ (K₀ : Set (𝔼 n)) →
      frontier (B : Set (𝔼 n)) ∩ Metric.ball y (4 * r₀) ⊆ frontier (K₀ : Set (𝔼 n)) →
      ∀ (W : 𝒪 n) (hWb : Bornology.IsBounded (W : Set (𝔼 n)))
        (hWL : Geometry.has_lipschitz_boundary W),
      (W : Set (𝔼 n)) ∩ Metric.ball x₀ (4 * r) =
        Metric.ball x₀ (4 * r) \ closure ((fun x => x + c) '' (B : Set (𝔼 n))) →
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
      ∃ v : 𝔼 n → ℝ,
        v =ᵐ[volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ r)] (u.val.fst : 𝔼 n → ℝ) ∧
        ContinuousOn v (closure ((W : Set (𝔼 n)) ∩ Metric.ball x₀ r)) ∧
        Section3.section3SupNorm ((W : Set (𝔼 n)) ∩ Metric.ball x₀ r) v +
          Section3.section3HolderSeminorm β ((W : Set (𝔼 n)) ∩ Metric.ball x₀ r) v ≤
            ENNReal.ofReal (T * (Ku + Kq))

/-- The matrix local Hölder estimate for one collar shape `K₀` of `B`: a constant chosen before the placement. -/
theorem section2_matrix_holder_collar (hE1 : dongli_thm26_identity_statement)
    (hE2 : section2_evans_morrey_statement) {n : ℕ} (hn : 2 ≤ n) {β : ℝ≥0} (hβ : 0 < β)
    (hβ1 : β < 1) (B K₀ : 𝒪 n) (hBb : Bornology.IsBounded (B : Set (𝔼 n)))
    (hB : Section2.section2_has_c1beta_boundary β B)
    (hK₀b : Bornology.IsBounded (K₀ : Set (𝔼 n))) (hK₀c : IsConnected (K₀ : Set (𝔼 n)))
    (hK₀ : Section2.section2_has_c1beta_boundary β K₀)
    (hK₀B : Disjoint (K₀ : Set (𝔼 n)) (closure (B : Set (𝔼 n))))
    {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r ≤ r₀) :
    ∃ T : ℝ, 0 ≤ T ∧ section2_matrix_holder_collar_concl hn β B K₀ r₀ r T := by
  obtain ⟨hp0, hpn, hpj⟩ := section2_matrix_holder_exponent_spec hn hβ hβ1
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hβR1 : (β : ℝ) < 1 := hβ1
  have hPpos : 0 < (n : ℝ) / (1 - (β : ℝ)) := div_pos (by linarith) (by linarith)
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hPgt : (n : ℝ) / ((n : ℝ) - 1) < (n : ℝ) / (1 - (β : ℝ)) := by
    have h := (hpj (n - 1)).1
    rwa [hn1, hpn] at h
  have hP2 : 2 ≤ (n : ℝ) / (1 - (β : ℝ)) := by
    have h := (hpj (n - 1)).2.1
    rwa [hn1, hpn] at h
  -- radii `ρ j = r (1 + 2^{-j})`
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ → ℝ, ρ = fun j => r * (1 + (1 / 2 : ℝ) ^ j) := ⟨_, rfl⟩
  have hρs : ∀ j, ρ (j + 1) < ρ j := by
    intro j
    have h : 0 < (1 / 2 : ℝ) ^ j := by positivity
    simp only [hρdef, pow_succ]
    nlinarith
  have hρr : ∀ j, r < ρ j := by
    intro j
    have h : 0 < (1 / 2 : ℝ) ^ j := by positivity
    simp only [hρdef]
    nlinarith
  have hρ0 : ρ 0 = 2 * r := by
    simp only [hρdef, pow_zero]
    ring
  have hρle : ∀ j, ρ j ≤ 2 * r := fun j =>
    (antitone_nat_of_succ_le (fun j => (hρs j).le) (Nat.zero_le j)).trans hρ0.le
  -- cutoffs
  have hcut := fun j => section2_matrix_holder_cutoff n (lt_trans hr (hρr (j + 1))) (hρs j)
  choose L hL hcutL using hcut
  obtain ⟨Lf, hLf, hcutf⟩ := section2_matrix_holder_cutoff n hr (hρr n)
  -- Dong–Li constants on the fixed collar
  have hNex : ∀ j : ℕ, ∃ N : ℝ, 0 < N ∧
      section2_matrix_e1_grad_bound n (section2_matrix_holder_exponent n β (j + 1)) K₀ N :=
    fun j => section2_matrix_e1_grad_bound_exists hE1 hn hβ hβ1 (hpj j).1 (hpj j).2.1 K₀ hK₀b
      hK₀c hK₀
  choose N hNpos hN using hNex
  obtain ⟨Nf, hNf, hNfb⟩ := section2_matrix_e1_grad_bound_exists hE1 hn hβ hβ1 hPgt hP2 K₀ hK₀b
    hK₀c hK₀
  -- Morrey (Evans), Caccioppoli, surface bound
  obtain ⟨CM, hCM, hM⟩ := section2_matrix_morrey_bound_exists hE2 hn hβ hβ1 K₀ hK₀b hK₀
  obtain ⟨Ca, hCa, hstart⟩ := section2_matrix_holder_start hn hr
  have hHfin : (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n))
      (frontier (B : Set (𝔼 n))) < ⊤ :=
    euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hBb
      (section2_c1beta_boundary_bridges n hn β B hB).1
  obtain ⟨Hb, hHb⟩ : ∃ Hb : ℝ, Hb = ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n))
    (frontier (B : Set (𝔼 n)))).toReal := ⟨_, rfl⟩
  have hHb0 : 0 ≤ Hb := by rw [hHb]; exact ENNReal.toReal_nonneg
  -- iteration constants
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → ℝ≥0∞, A = fun j => Nat.rec (motive := fun _ => ℝ≥0∞) (ENNReal.ofReal (Ca * (1 + Hb)))
    (fun j Aj => ENNReal.ofReal (N j) *
      (volume (Metric.ball (0 : 𝔼 n) (ρ j)) ^
          (ENNReal.ofReal (section2_matrix_holder_exponent n β (j + 1))).toReal⁻¹ *
          ENNReal.ofReal (L j) +
        ENNReal.ofReal (L j) * (Aj * volume (Metric.ball (0 : 𝔼 n) (ρ j)) ^
          (1 / (ENNReal.ofReal (section2_matrix_holder_exponent n β (j + 1) * n /
              (section2_matrix_holder_exponent n β (j + 1) + n))).toReal -
            1 / (ENNReal.ofReal (section2_matrix_holder_exponent n β j)).toReal)) + 1)) j :=
    ⟨_, rfl⟩
  have hVne : ∀ s : ℝ, 0 < s → volume (Metric.ball (0 : 𝔼 n) s) ≠ 0 ∧
      volume (Metric.ball (0 : 𝔼 n) s) ≠ ⊤ := fun s hs =>
    ⟨(Metric.measure_ball_pos volume 0 hs).ne', measure_ball_lt_top.ne⟩
  have hAfin : ∀ j, A j ≠ ⊤ := by
    subst hAdef
    intro j
    induction j with
    | zero => exact ENNReal.ofReal_ne_top
    | succ j ih =>
      obtain ⟨h0, ht⟩ := hVne (ρ j) (lt_trans hr (hρr j))
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
        ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero h0 ht)
          ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.mul_ne_top ih (ENNReal.rpow_ne_top_of_ne_zero h0 ht))⟩, ENNReal.one_ne_top⟩)
  obtain ⟨Af, hAf⟩ : ∃ Af : ℝ≥0∞, Af = ENNReal.ofReal Nf *
      (volume (Metric.ball (0 : 𝔼 n) (ρ n)) ^
          (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))).toReal⁻¹ * ENNReal.ofReal Lf +
        ENNReal.ofReal Lf * (A n * volume (Metric.ball (0 : 𝔼 n) (ρ n)) ^
          (1 / (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)) * n / ((n : ℝ) / (1 - (β : ℝ)) + n))).toReal -
            1 / (ENNReal.ofReal (section2_matrix_holder_exponent n β n)).toReal)) + 1) := ⟨_, rfl⟩
  have hAffin : Af ≠ ⊤ := by
    rw [hAf]
    obtain ⟨h0, ht⟩ := hVne (ρ n) (lt_trans hr (hρr n))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero h0 ht)
        ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top (hAfin n) (ENNReal.rpow_ne_top_of_ne_zero h0 ht))⟩, ENNReal.one_ne_top⟩)
  have hK₀fin : volume (K₀ : Set (𝔼 n)) < ⊤ := hK₀b.measure_lt_top
  obtain ⟨Tt, hTt⟩ : ∃ Tt : ℝ≥0∞, Tt = ENNReal.ofReal CM * (volume (K₀ : Set (𝔼 n)) ^
      (ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))).toReal⁻¹ + Af) := ⟨_, rfl⟩
  have hTtfin : Tt ≠ ⊤ := by
    rw [hTt]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hK₀fin.ne, hAffin⟩)
  refine ⟨Tt.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro c x₀ y hyx h1 h2 W hWb hWL hWD u q Ku Kq hKu hKq hu hqm hqK hid
  -- geometry of the translated collar
  obtain ⟨hDK, hKD, hfr⟩ := section2_matrix_holder_geometry (r := r) hrr₀ hK₀B h1 h2 c x₀ hyx
  have hN' : ∀ j, section2_matrix_e1_grad_bound n (section2_matrix_holder_exponent n β (j + 1))
      (section2_matrix_holder_translate K₀ c) (N j) := fun j => section2_matrix_e1_grad_bound_translate c rfl (hN j)
  have hNf' : section2_matrix_e1_grad_bound n ((n : ℝ) / (1 - (β : ℝ)))
      (section2_matrix_holder_translate K₀ c) Nf :=
    section2_matrix_e1_grad_bound_translate c rfl hNfb
  have hM' : section2_matrix_morrey_bound n β (section2_matrix_holder_translate K₀ c) CM :=
    section2_matrix_morrey_bound_translate c rfl hM
  -- Caccioppoli start
  have h0 : MemLp (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal (section2_matrix_holder_exponent n β 0))
        (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (ρ 0))) ∧
      eLpNorm (u.val.snd : 𝔼 n → 𝔼 n) (ENNReal.ofReal (section2_matrix_holder_exponent n β 0))
        (volume.restrict ((W : Set (𝔼 n)) ∩ Metric.ball x₀ (ρ 0))) ≤
          A 0 * ENNReal.ofReal (Ku + Kq) := by
    rw [hp0, hρ0, ENNReal.ofReal_ofNat]
    obtain ⟨hm, hb⟩ := hstart B (section2_matrix_holder_translate K₀ c) c x₀ W hWb hWL hHfin hWD
      hDK hKD hfr u q Ku Kq hKu hKq hu hqm hqK hid
    refine ⟨hm, hb.trans (le_of_eq ?_)⟩
    have hA0 : A 0 = ENNReal.ofReal (Ca * (1 + Hb)) := by subst hAdef; rfl
    rw [hA0, hHb]
  -- the iteration up to `p n = n/(1-β)` on `B(x₀, ρ n)`
  have hit := section2_matrix_holder_iterate hn hWb hWL hr hWD hDK hKD hfr u q hKu hKq hu hqm hqK
    hid (section2_matrix_holder_exponent n β) ρ N L A hN' (fun j => (hpj j).2.2.1)
    (fun j => (hpj j).2.2.2) (fun j => (hρs j).le) (by rw [hρ0]; linarith) hL
    (fun j => hcutL j x₀) (fun j => by subst hAdef; rfl) h0 n
  have hsPle : (n : ℝ) / (1 - (β : ℝ)) * n / ((n : ℝ) / (1 - (β : ℝ)) + n) ≤
      section2_matrix_holder_exponent n β n := by
    rw [hpn]
    exact (section2_matrix_holder_final_exponent hn hβ1).2
  have hvolK : volume ((section2_matrix_holder_translate K₀ c : 𝒪 n) : Set (𝔼 n)) =
      volume (K₀ : Set (𝔼 n)) := by
    obtain ⟨hvol, -, -⟩ := section2_matrix_translate_measures c K₀
      (section2_matrix_holder_translate K₀ c) rfl
    have h := hvol.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    simp only [Set.preimage_univ, Measure.restrict_apply_univ] at h
    exact h.symm
  -- final localisation and Morrey step
  obtain ⟨w, hw1, hw2, hw3⟩ := section2_matrix_holder_final hn hβ1 hWb hWL hr hWD hDK hKD hfr u q
    hKu hKq hu hqm hqK hid hNf' hM' hvolK hK₀fin (hρr n).le (hρle n) hLf hsPle (hcutf x₀) hit
  have hTT : Tt * ENNReal.ofReal (Ku + Kq) = ENNReal.ofReal (Tt.toReal * (Ku + Kq)) := by
    rw [ENNReal.ofReal_mul (q := Ku + Kq) (ENNReal.toReal_nonneg (a := Tt)),
      ENNReal.ofReal_toReal hTtfin]
  refine ⟨w, hw1, hw2, hw3.trans (le_of_eq ((?_ : _ = Tt * ENNReal.ofReal (Ku + Kq)).trans hTT))⟩
  rw [hTt, hAf]

end PaperFormalization.Internal

end
