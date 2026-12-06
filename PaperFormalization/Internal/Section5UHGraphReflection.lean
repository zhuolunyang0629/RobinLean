module

public import PaperFormalization.Internal.Section5UHStatementsB6B12
public import PaperFormalization.Internal.Section5UHReflection
public import Mathlib.Analysis.Normed.Module.Convex

/-! # Section 5 (Lemma 5.5): graph reflection symmetry -/

set_option autoImplicit false

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3 PaperFormalization.Section4
theorem section5_interval_dichotomy {lq uq lq' uq' ε : ℝ} {D : Set ℝ} (hε : 0 < ε)
    (h1 : lq + ε ≤ uq) (h2 : lq' + ε ≤ uq')
    (hD : Set.Ioo lq uq ⊆ D) (hD' : Set.Ioo lq' uq' ⊆ D)
    (hu : uq ∉ D) (hl : lq ∉ D) (hu' : uq' ∉ D) (hl' : lq' ∉ D) :
    (uq' = uq ∨ ε ≤ |uq - uq'|) ∧ (uq' = uq → lq' = lq) := by
  constructor
  · by_contra hcon
    have hne : uq' ≠ uq := fun e => hcon (Or.inl e)
    have hlt : |uq - uq'| < ε := not_le.1 (fun e => hcon (Or.inr e))
    have habs := abs_lt.1 hlt
    rcases lt_or_gt_of_ne hne with h | h
    · exact hu' (hD ⟨by linarith [habs.2], h⟩)
    · exact hu (hD' ⟨by linarith [habs.1], h⟩)
  · intro he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hl (hD' ⟨h, by linarith⟩)
    · exact hl' (hD ⟨h, by linarith⟩)

theorem section5_ivt_zero (g : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (hc : ContinuousOn g (Set.Icc 0 1))
    (hd : ∀ l ∈ Set.Icc (0 : ℝ) 1, g l = 0 ∨ ε ≤ |g l|) (hmid : g (1 / 2) = 0) : g 0 = 0 := by
  by_contra h0
  have hc' : ContinuousOn g (Set.Icc 0 (1 / 2)) := hc.mono (Set.Icc_subset_Icc le_rfl (by norm_num))
  have h0' : ε ≤ |g 0| := (hd 0 ⟨le_rfl, by norm_num⟩).resolve_left h0
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hv : -ε / 2 ∈ Set.Icc (g 0) (g (1 / 2)) := by
      rw [hmid]; rw [abs_of_neg hneg] at h0'; constructor <;> linarith
    obtain ⟨l, hl, hgl⟩ := intermediate_value_Icc (by norm_num) hc' hv
    rcases hd l ⟨hl.1, by linarith [hl.2]⟩ with e | e
    · rw [hgl] at e; linarith
    · rw [hgl, abs_div, abs_neg, abs_of_pos hε] at e; norm_num at e; linarith
  · have hv : ε / 2 ∈ Set.Icc (g (1 / 2)) (g 0) := by
      rw [hmid]; rw [abs_of_pos hpos] at h0'; constructor <;> linarith
    obtain ⟨l, hl, hgl⟩ := intermediate_value_Icc' (by norm_num) hc' hv
    rcases hd l ⟨hl.1, by linarith [hl.2]⟩ with e | e
    · rw [hgl] at e; linarith
    · rw [hgl, abs_of_pos (by linarith)] at e; linarith

theorem section5_graph_reflection_symmetry : section5_graph_reflection_symmetry_statement := by
  intro n R ε a Q h U hR hε hcont hle hgap hgraph j refl hU i t ht
  classical
  let P : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun q s => a + Q.symm (WithLp.toLp 2 (q, s))
  let ρ := section5ReflE j
  have hρ : ∀ q, ρ q = q - (2 * q j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))) :=
    fun q => rfl
  have hQP : ∀ q s, Q (P q s - a) = WithLp.toLp 2 (q, s) := by
    intro q s; simp [P]
  have hinv : ∀ q s, P q s ∈ U ↔ P (ρ q) s ∈ U := by
    intro q s
    have := hU (P q s)
    have e : refl (P q s) = P (ρ q) s := by
      simp only [refl, hQP, hρ, P, WithLp.toLp_fst, WithLp.toLp_snd]
    rwa [e] at this
  have hball : ∀ q, ‖ρ q‖ = ‖q‖ := fun q => (section5ReflE j).norm_map q
  -- the vertical slices
  have hgapU : ∀ q, ‖q‖ < R → ∀ s, -ε / 2 + h 1 q < s → s < ε / 2 + h 0 q → P q s ∈ U := by
    intro q hq s h1 h2
    apply hgap
    simp only [Section3.section3GapSet, Set.mem_setOf_eq, Set.mem_univ, true_and, hQP, sub_zero]
    exact ⟨hq, h1, h2, hq⟩
  have hup : ∀ q, ‖q‖ < R → P q (ε / 2 + h 0 q) ∉ U := by
    intro q hq hmem
    have : P q (ε / 2 + h 0 q) ∈ Section3.section3Graph a Q ε R h 0 ∩ U := by
      refine ⟨?_, hmem⟩
      simp only [Section3.section3Graph, Set.mem_setOf_eq, hQP]
      exact ⟨hq, by simp⟩
    rw [hgraph 0] at this; exact this
  have hlow : ∀ q, ‖q‖ < R → P q (-ε / 2 + h 1 q) ∉ U := by
    intro q hq hmem
    have : P q (-ε / 2 + h 1 q) ∈ Section3.section3Graph a Q ε R h 1 ∩ U := by
      refine ⟨?_, hmem⟩
      simp only [Section3.section3Graph, Set.mem_setOf_eq, hQP]
      exact ⟨hq, by simp⟩
    rw [hgraph 1] at this; exact this
  -- dichotomy for q and ρ q
  have key : ∀ q, ‖q‖ < R →
      (h 0 (ρ q) = h 0 q ∨ ε ≤ |h 0 q - h 0 (ρ q)|) ∧ (h 0 (ρ q) = h 0 q → h 1 (ρ q) = h 1 q) := by
    intro q hq
    have hq' : ‖ρ q‖ < R := by rw [hball]; exact hq
    have hDeq : ∀ s, P (ρ q) s ∈ U ↔ P q s ∈ U := fun s => (hinv q s).symm
    have hle1 : h 1 q ≤ h 0 q := hle q (by simpa using hq)
    have hle2 : h 1 (ρ q) ≤ h 0 (ρ q) := hle _ (by simpa using hq')
    have := section5_interval_dichotomy hε (ε := ε) (D := {s | P q s ∈ U})
      (lq := -ε / 2 + h 1 q) (uq := ε / 2 + h 0 q)
      (lq' := -ε / 2 + h 1 (ρ q)) (uq' := ε / 2 + h 0 (ρ q))
      (by linarith) (by linarith)
      (fun s hs => hgapU q hq s hs.1 hs.2)
      (fun s hs => (hDeq s).1 (hgapU _ hq' s hs.1 hs.2))
      (hup q hq) (hlow q hq) (fun hm => hup _ hq' ((hDeq _).2 hm)) (fun hm => hlow _ hq' ((hDeq _).2 hm))
    obtain ⟨c1, c2⟩ := this
    refine ⟨?_, fun he => ?_⟩
    · rcases c1 with c1 | c1
      · exact Or.inl (by linarith)
      · refine Or.inr ?_
        have e : |ε / 2 + h 0 q - (ε / 2 + h 0 (ρ q))| = |h 0 q - h 0 (ρ q)| := by ring_nf
        rw [e] at c1; exact c1
    · have := c2 (by linarith); linarith
  -- the path from `t` to `ρ t`
  have ht' : ‖t‖ < R := by simpa using ht
  let φ : ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun l => t + l • (ρ t - t)
  have hφc : Continuous φ := by fun_prop
  have hρφ : ∀ l, ρ (φ l) = φ (1 - l) := by
    intro l
    ext k
    by_cases hk : k = j <;> simp [φ, hρ, PiLp.single_apply, hk] <;> ring
  have hφb : ∀ l ∈ Set.Icc (0 : ℝ) 1, ‖φ l‖ < R := by
    intro l hl
    have hc := (convex_ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)
      (x := t) (y := ρ t) (by simpa using ht') (by simpa [hball] using ht')
      (a := 1 - l) (b := l) (by linarith [hl.2]) hl.1 (by ring)
    have e : (1 - l) • t + l • ρ t = φ l := by simp only [φ]; module
    rw [e] at hc; simpa using hc
  let g : ℝ → ℝ := fun l => h 0 (φ l) - h 0 (φ (1 - l))
  have hgc : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    have hh : ∀ f : ℝ → ℝ, (∀ l ∈ Set.Icc (0 : ℝ) 1, ‖φ (f l)‖ < R) → Continuous f →
        ContinuousOn (fun l => h 0 (φ (f l))) (Set.Icc (0 : ℝ) 1) := by
      intro f hf hfc
      exact (hcont 0).comp (hφc.comp hfc).continuousOn (fun l hl => by simpa using hf l hl)
    refine (hh id (fun l hl => hφb l hl) continuous_id).sub
      (hh (fun l => 1 - l) (fun l hl => hφb _ ⟨by linarith [hl.2], by linarith [hl.1]⟩) (by fun_prop))
  have hdich : ∀ l ∈ Set.Icc (0 : ℝ) 1, g l = 0 ∨ ε ≤ |g l| := by
    intro l hl
    have := (key (φ l) (hφb l hl)).1
    rw [hρφ] at this
    rcases this with e | e
    · exact Or.inl (by simp only [g]; linarith)
    · exact Or.inr (by simpa [g] using e)
  have hmid : g (1 / 2) = 0 := by
    have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    simp only [g, e, sub_self]
  have g0 : g 0 = 0 := section5_ivt_zero g hε hgc hdich hmid
  have hφ0 : φ 0 = t := by simp [φ]
  have hφ1 : φ 1 = ρ t := by simp [φ]
  have h0eq : h 0 (ρ t) = h 0 t := by
    have : g 0 = h 0 t - h 0 (ρ t) := by simp [g, hφ0, hφ1]
    linarith
  have h1eq : h 1 (ρ t) = h 1 t := (key t ht').2 h0eq
  fin_cases i
  · exact h0eq
  · exact h1eq

end PaperFormalization.Internal
