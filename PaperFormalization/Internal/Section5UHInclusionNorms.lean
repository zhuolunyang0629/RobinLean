module

public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperFormalization.Internal.NormCharacterization
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Lemma 5.5, inclusion gradient assembly: Hölder bounds for the flux datum and the oscillation of `vM`

Pointwise forms of the sup norm and Hölder seminorm, their extension to the closure by
continuity, the `C^β(∂Dᵢ)` bound of `c (vPlus − vM)`, and the oscillation bound `|vM x − vM p| ≤ M L^β`. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal
open PaperFormalization PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section5_incl_holderSeminorm_le_of_pairs {d : ℕ} (β : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ M * ‖x - y‖ ^ (β : ℝ)) :
    section3HolderSeminorm β S f ≤ ENNReal.ofReal M := by
  rw [section3HolderSeminorm_le_iff_all_pairs β S f M hM]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rw [Subtype.edist_eq, edist_dist, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg β), ← ENNReal.ofReal_mul hM]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq, dist_eq_norm]
  exact hf x hx y hy

theorem section5_incl_pairs_of_holderSeminorm_le {d : ℕ} (β : ℝ≥0)
    (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : section3HolderSeminorm β S f ≤ ENNReal.ofReal M) :
    ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ M * ‖x - y‖ ^ (β : ℝ) := by
  intro x hx y hy
  have hw := (section3HolderSeminorm_le_iff_holderWith β S f M hM).mp hf
  have hd := hw.dist_le (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
  rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at hd
  exact hd

theorem section5_incl_le_on_closure {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} (hg : ContinuousOn g (closure S))
    (h : ∀ x ∈ S, g x ≤ c) : ∀ x ∈ closure S, g x ≤ c := by
  intro x hx
  have hmem : g x ∈ closure (g '' S) := ((hg x hx).mono subset_closure).mem_closure_image hx
  have hsub : g '' S ⊆ Set.Iic c := by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  exact (isClosed_Iic.closure_subset_iff.mpr hsub) hmem

theorem section5_incl_pairs_closure {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (β : ℝ≥0) {M : ℝ} (hf : ContinuousOn f (closure S))
    (h : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ M * ‖x - y‖ ^ (β : ℝ)) :
    ∀ x ∈ closure S, ∀ y ∈ closure S, |f x - f y| ≤ M * ‖x - y‖ ^ (β : ℝ) := by
  have hcont : ∀ z : EuclideanSpace ℝ (Fin d), ContinuousOn
      (fun x => |f x - f z| - M * ‖x - z‖ ^ (β : ℝ)) (closure S) := by
    intro z
    have hr : Continuous fun x : EuclideanSpace ℝ (Fin d) => ‖x - z‖ ^ (β : ℝ) :=
      (Real.continuous_rpow_const (NNReal.coe_nonneg β)).comp
        (continuous_norm.comp (continuous_id.sub continuous_const))
    exact (hf.sub continuousOn_const).abs.sub (continuousOn_const.mul hr.continuousOn)
  have hcont' : ∀ z : EuclideanSpace ℝ (Fin d), ContinuousOn
      (fun y => |f z - f y| - M * ‖z - y‖ ^ (β : ℝ)) (closure S) := by
    intro z
    have hr : Continuous fun y : EuclideanSpace ℝ (Fin d) => ‖z - y‖ ^ (β : ℝ) :=
      (Real.continuous_rpow_const (NNReal.coe_nonneg β)).comp
        (continuous_norm.comp (continuous_const.sub continuous_id))
    exact (continuousOn_const.sub hf).abs.sub (continuousOn_const.mul hr.continuousOn)
  have step1 : ∀ y ∈ S, ∀ x ∈ closure S, |f x - f y| ≤ M * ‖x - y‖ ^ (β : ℝ) := by
    intro y hy x hx
    have := section5_incl_le_on_closure (c := 0) (hcont y)
      (fun x hx' => sub_nonpos.mpr (h x hx' y hy)) x hx
    exact sub_nonpos.mp this
  intro x hx y hy
  have := section5_incl_le_on_closure (c := 0) (hcont' x)
    (fun y hy' => sub_nonpos.mpr (step1 y hy' x hx)) y hy
  exact sub_nonpos.mp this

theorem section5_incl_abs_closure {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hf : ContinuousOn f (closure S))
    (h : ∀ x ∈ S, |f x| ≤ M) : ∀ x ∈ closure S, |f x| ≤ M :=
  section5_incl_le_on_closure hf.abs h

theorem section5_incl_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rcases abs_cases (a - b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;> linarith

theorem section5_incl_flux_holderNorm_le {d : ℕ} (β : ℝ≥0) {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hST : S ⊆ closure T) {vP vM : EuclideanSpace ℝ (Fin d) → ℝ} {K KM LM c : ℝ}
    (hK : 0 ≤ K) (hKM : 0 ≤ KM) (hLM : 0 ≤ LM) (hc : 0 ≤ c)
    (hP : section3HolderNorm β S vP ≤ ENNReal.ofReal K)
    (hMc : ContinuousOn vM (closure T))
    (hMsup : section3SupNorm T vM ≤ ENNReal.ofReal KM)
    (hMsemi : section3HolderSeminorm β T vM ≤ ENNReal.ofReal LM) :
    section3HolderNorm β S (fun x => c * (vP x - vM x)) ≤ ENNReal.ofReal (c * (K + KM + LM)) := by
  rw [section3HolderNorm_eq_sum] at hP ⊢
  have hs_ne : section3SupNorm S vP ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hP)
  have ht_ne : section3HolderSeminorm β S vP ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_add_self hP)
  set s := (section3SupNorm S vP).toReal with hs_def
  set t := (section3HolderSeminorm β S vP).toReal with ht_def
  have hs : section3SupNorm S vP = ENNReal.ofReal s := (ENNReal.ofReal_toReal hs_ne).symm
  have ht : section3HolderSeminorm β S vP = ENNReal.ofReal t := (ENNReal.ofReal_toReal ht_ne).symm
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hst : s + t ≤ K := by
    rw [hs, ht, ← ENNReal.ofReal_add hs0 ht0] at hP
    exact (ENNReal.ofReal_le_ofReal_iff hK).mp hP
  have hPs : ∀ x ∈ S, |vP x| ≤ s := by
    have := (section3SupNorm_le_iff S vP s hs0).mp hs.le
    intro x hx
    simpa only [Real.norm_eq_abs] using this x hx
  have hPt := section5_incl_pairs_of_holderSeminorm_le β S vP t ht0 ht.le
  have hMs : ∀ x ∈ closure T, |vM x| ≤ KM := by
    have := (section3SupNorm_le_iff T vM KM hKM).mp hMsup
    exact section5_incl_abs_closure hMc fun x hx => by simpa only [Real.norm_eq_abs] using this x hx
  have hMt := section5_incl_pairs_closure β hMc
    (section5_incl_pairs_of_holderSeminorm_le β T vM LM hLM hMsemi)
  have h1 : section3SupNorm S (fun x => c * (vP x - vM x)) ≤ ENNReal.ofReal (c * (s + KM)) := by
    rw [section3SupNorm_le_iff _ _ _ (by positivity)]
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
    gcongr
    exact (section5_incl_abs_sub_le _ _).trans (add_le_add (hPs x hx) (hMs x (hST hx)))
  have h2 : section3HolderSeminorm β S (fun x => c * (vP x - vM x)) ≤
      ENNReal.ofReal (c * (t + LM)) := by
    apply section5_incl_holderSeminorm_le_of_pairs β S _ _ (by positivity)
    intro x hx y hy
    have e : c * (vP x - vM x) - c * (vP y - vM y) = c * ((vP x - vP y) - (vM x - vM y)) := by ring
    rw [e, abs_mul, abs_of_nonneg hc, mul_assoc]
    gcongr
    calc |(vP x - vP y) - (vM x - vM y)| ≤ |vP x - vP y| + |vM x - vM y| :=
          section5_incl_abs_sub_le _ _
      _ ≤ t * ‖x - y‖ ^ (β : ℝ) + LM * ‖x - y‖ ^ (β : ℝ) :=
          add_le_add (hPt x hx y hy) (hMt x (hST hx) y (hST hy))
      _ = (t + LM) * ‖x - y‖ ^ (β : ℝ) := by ring
  calc _ ≤ ENNReal.ofReal (c * (s + KM)) + ENNReal.ofReal (c * (t + LM)) := add_le_add h1 h2
    _ = ENNReal.ofReal (c * (s + KM) + c * (t + LM)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (c * (K + KM + LM)) := by
        apply ENNReal.ofReal_le_ofReal
        have := mul_le_mul_of_nonneg_left (show s + t + KM + LM ≤ K + KM + LM by linarith) hc
        linarith

theorem section5_incl_osc_le {d : ℕ} (β : ℝ≥0) {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M L : ℝ} (hM : 0 ≤ M)
    (hf : section3HolderSeminorm β S f ≤ ENNReal.ofReal M)
    (hL : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ L) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ S) :
    ∀ x ∈ S, |f x - f p| ≤ M * L ^ (β : ℝ) := by
  intro x hx
  refine (section5_incl_pairs_of_holderSeminorm_le β S f M hM hf x hx p hp).trans
    (mul_le_mul_of_nonneg_left ?_ hM)
  exact Real.rpow_le_rpow (norm_nonneg _) (by rw [← dist_eq_norm]; exact hL x hx p hp)
    (NNReal.coe_nonneg β)

theorem section5_incl_supNorm_congr {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    {S : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → F}
    (hfg : ∀ x ∈ S, f x = g x) : section3SupNorm S f = section3SupNorm S g := by
  unfold section3SupNorm
  exact iSup_congr fun x => by rw [hfg x x.2]

theorem section5_incl_holderSeminorm_congr {d : ℕ} {F : Type*} [PseudoEMetricSpace F]
    (β : ℝ≥0) {S : Set (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → F}
    (hfg : ∀ x ∈ S, f x = g x) : section3HolderSeminorm β S f = section3HolderSeminorm β S g := by
  unfold section3HolderSeminorm
  congr 1
  funext x
  exact hfg x x.2

end PaperFormalization.Internal

end
