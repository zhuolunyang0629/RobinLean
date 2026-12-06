module

public import PaperFormalization.Internal.Section2RegBridgeN08
public import PaperFormalization.Internal.Section2RegMorreyClosure
public import PaperFormalization.Internal.Section2RegMorreyNorm
public import PaperFormalization.Frozen.WeakGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators Topology
namespace PaperFormalization.Internal
/-- The exact Evans proposition, retained only as an explicit consumer premise.
This definition does not assert the proposition or admit an external input. -/
@[expose] def section2_evans_morrey_statement : Prop :=
open MeasureTheory in
open scoped NNReal ENNReal ContDiff BigOperators in
let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
let wpNorm := fun {n : ℕ} (W : TopologicalSpace.Opens (E n))
    (p : ℝ≥0∞) (u : E n → ℝ) (g : E n → E n) =>
  let μ := volume.restrict (W : Set (E n))
  if p = (⊤ : ℝ≥0∞) then eLpNorm u ∞ μ + ∑ i : Fin n, eLpNorm (fun x => g x i) ∞ μ
  else (eLpNorm u p μ ^ p.toReal +
    ∑ i : Fin n, eLpNorm (fun x => g x i) p μ ^ p.toReal) ^ (1 / p.toReal)
∀ (n : ℕ), 0 < n → ∀ (p : ℝ≥0∞), (n : ℝ≥0∞) < p →
∀ (W : TopologicalSpace.Opens (E n)),
  Bornology.IsBounded (W : Set (E n)) → PaperFormalization.Geometry.evans_c1_boundary W →
  ∃ C : ℝ, 0 < C ∧
  ∀ (u : E n → ℝ) (g : E n → E n),
    PaperFormalization.Sobolev.has_weak_gradient_on W u g →
    MemLp u p (volume.restrict (W : Set (E n))) →
    MemLp g p (volume.restrict (W : Set (E n))) →
    ∃ v : E n → ℝ,
      v =ᵐ[volume.restrict (W : Set (E n))] u ∧
      (⨆ x : W, ENNReal.ofReal |v x|) +
        eHolderNorm (if p = (⊤ : ℝ≥0∞) then 1 else Real.toNNReal (1 - (n : ℝ) / p.toReal))
          (fun x : W => v x) ≤
        ENNReal.ofReal C * wpNorm W p u g

local notation "E" => (fun n : ℕ => EuclideanSpace ℝ (Fin n))
local notation "O" => (fun n : ℕ => TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))

/-- Conditional Evans consumption with exactly the exponent and closure norms of the Evans statement. -/
theorem section2_morrey_from_evans : ∀
    (hEvansMorrey : section2_evans_morrey_statement)
    (n : ℕ), 2 ≤ n → ∀ (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (W : O n), Bornology.IsBounded (W : Set (E n)) →
    Section2.section2_has_c1beta_boundary β W →
  ∃ C : ℝ, 0 < C ∧ ∀ (u : E n → ℝ) (g : E n → E n),
    let p : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))
    Sobolev.has_weak_gradient_on W u g →
    MemLp u p (volume.restrict (W : Set (E n))) →
    MemLp g p (volume.restrict (W : Set (E n))) →
    ∃ v : E n → ℝ,
      ContinuousOn v (closure (W : Set (E n))) ∧
      v =ᵐ[volume.restrict (W : Set (E n))] u ∧
      Section3.section3SupNorm (closure (W : Set (E n))) v +
        Section3.section3HolderSeminorm β (closure (W : Set (E n))) v ≤
      ENNReal.ofReal C *
        (eLpNorm u p (volume.restrict (W : Set (E n))) +
         eLpNorm g p (volume.restrict (W : Set (E n)))) := by
  intro hEvans n hn β hβ hβ1 W hb hW
  have hn0 : 0 < n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hβR : 0 < (β : ℝ) := by exact_mod_cast hβ
  have hβR1 : (β : ℝ) < 1 := by exact_mod_cast hβ1
  have hd : 0 < 1 - (β : ℝ) := sub_pos.mpr hβR1
  let p : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) / (1 - (β : ℝ)))
  have hpr : p.toReal = (n : ℝ) / (1 - (β : ℝ)) :=
    ENNReal.toReal_ofReal (by positivity)
  have hnpR : (n : ℝ) < p.toReal := by
    rw [hpr, lt_div_iff₀ hd]
    nlinarith
  have hnp : (n : ℝ≥0∞) < p := by
    change (n : ℝ≥0∞) < ENNReal.ofReal _
    rw [ENNReal.natCast_lt_ofReal]
    rwa [hpr] at hnpR
  have hp1 : 1 ≤ p.toReal := hnR.trans hnpR.le
  have hpT : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : Real.toNNReal (1 - (n : ℝ) / p.toReal) = β := by
    have halg : 1 - (n : ℝ) / p.toReal = (β : ℝ) := by
      rw [hpr]
      field_simp [ne_of_gt (show 0 < (n : ℝ) by positivity), hd.ne']
      <;> ring
    rw [halg, Real.toNNReal_coe]
  obtain ⟨C, hC, hEv⟩ := hEvans n hn0 p hnp W hb
    (section2_c1beta_boundary_bridges n hn β W hW).2
  refine ⟨C * n, mul_pos hC (by positivity), ?_⟩
  intro u g
  dsimp only
  intro hweak hu hg
  obtain ⟨v, hv, hbound⟩ := hEv u g hweak hu hg
  simp only [ite_eq_right hpT, he] at hbound
  have hnorm := section2_morrey_wpNorm_le W p hp1 u g hg
  have hmul : ENNReal.ofReal C *
      (eLpNorm u p (volume.restrict (W : Set (E n))) + (n : ℝ≥0∞) *
        eLpNorm g p (volume.restrict (W : Set (E n)))) ≤
      ENNReal.ofReal (C * n) *
        (eLpNorm u p (volume.restrict (W : Set (E n))) +
         eLpNorm g p (volume.restrict (W : Set (E n)))) := by
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_natCast]
    have hnE : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    calc
      _ ≤ ENNReal.ofReal C *
          ((n : ℝ≥0∞) * eLpNorm u p (volume.restrict (W : Set (E n))) +
           (n : ℝ≥0∞) * eLpNorm g p (volume.restrict (W : Set (E n)))) := by
        gcongr
        exact le_mul_of_one_le_left (by positivity) hnE
      _ = _ := by ring
  have hfin : Section3.section3HolderSeminorm β (W : Set (E n)) v < ⊤ := by
    have hright : ENNReal.ofReal (C * n) *
        (eLpNorm u p (volume.restrict (W : Set (E n))) +
         eLpNorm g p (volume.restrict (W : Set (E n)))) < ⊤ := by
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hu, hg⟩)
    have hHle : Section3.section3HolderSeminorm β (W : Set (E n)) v ≤
        (⨆ x : W, ENNReal.ofReal |v x|) +
          Section3.section3HolderSeminorm β (W : Set (E n)) v :=
      le_add_of_nonneg_left (by positivity)
    exact (hHle.trans (hbound.trans ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans hmul))).trans_lt hright
  obtain ⟨w, hwv, hwc, hwH, hwS⟩ := section2_morrey_closure_extension n β hβ
    (W : Set (E n)) v hfin
  refine ⟨w, hwc, ?_, ?_⟩
  · have hwv_ae : w =ᵐ[volume.restrict (W : Set (E n))] v := by
      filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
      exact hwv hx
    exact Filter.EventuallyEq.trans hwv_ae hv
  · rw [hwH, hwS]
    exact hbound.trans ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans hmul)

end PaperFormalization.Internal

end
