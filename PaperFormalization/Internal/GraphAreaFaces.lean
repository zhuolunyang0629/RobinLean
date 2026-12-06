module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
/-!
# Exact graph faces of the full gap

Each graph face is exactly the image of the open horizontal ball. Strict vertical
separation places it in the frontier by approaching along a vertical interval.
In particular, no exceptional rim set is needed for the frozen face measures.
-/

set_option autoImplicit false

public section
open PaperFormalization.Section3
namespace PaperFormalization.Internal

theorem section3Graph_eq_image {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (i : Fin 2) :
    section3Graph a Q ε R h i =
      (fun t => a + Q.symm (WithLp.toLp 2
        (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) '' Metric.ball 0 R := by
  ext x
  constructor
  · intro hx
    refine ⟨(Q (x - a)).fst, ?_, ?_⟩
    · simpa only [Metric.mem_ball, dist_zero_right] using hx.1
    · dsimp only
      rw [← hx.2]
      change a + Q.symm (Q (x - a)) = x
      rw [Q.symm_apply_apply]
      abel
  · rintro ⟨t, ht, rfl⟩
    simpa [section3Graph, Metric.mem_ball, dist_zero_right] using ht

theorem section3Graph_subset_frontier_gap {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgap : ∀ t ∈ Metric.ball 0 R, -ε / 2 + h 1 t < ε / 2 + h 0 t)
    (i : Fin 2) :
    section3Graph a Q ε R h i ⊆
      frontier (section3GapSet Set.univ a Q ε R h 0 R) := by
  intro x hx
  let t := (Q (x - a)).fst
  let z := (Q (x - a)).snd
  have ht : t ∈ Metric.ball 0 R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx.1
  let F : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun v => a + Q.symm (WithLp.toLp 2 (t, v))
  have hF : Continuous F := continuous_const.add
    (Q.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_const.prodMk continuous_id)))
  have hz : z ∈ closure (Set.Ioo (-ε / 2 + h 1 t) (ε / 2 + h 0 t)) := by
    rw [closure_Ioo (ne_of_lt (hgap t ht))]
    have heq : z = (if i = 0 then ε / 2 else -ε / 2) + h i t := hx.2
    fin_cases i <;> simp_all [Set.mem_Icc, le_of_lt (hgap t ht)]
  have hxF : F z = x := by
    change a + Q.symm (Q (x - a)) = x
    rw [Q.symm_apply_apply]
    abel
  have hsub : F '' Set.Ioo (-ε / 2 + h 1 t) (ε / 2 + h 0 t) ⊆
      section3GapSet Set.univ a Q ε R h 0 R := by
    rintro y ⟨v, hv, rfl⟩
    have ht' : ‖t‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    simpa [section3GapSet, F] using And.intro ht' (And.intro hv.1 (And.intro hv.2 ht'))
  refine ⟨?_, ?_⟩
  · rw [← hxF]
    exact closure_mono hsub (mem_closure_image hF.continuousAt hz)
  · intro hxi
    have hxW := interior_subset hxi
    have heq := hx.2
    fin_cases i <;> simp_all [section3GapSet]

theorem section3Graph_inter_frontier_gap_eq_image {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h) (i : Fin 2) :
    section3Graph a Q ε R h i ∩
        frontier (section3GapSet Set.univ a Q ε R h 0 R) =
      (fun t => a + Q.symm (WithLp.toLp 2
        (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) '' Metric.ball 0 R := by
  have hgap : ∀ t ∈ Metric.ball 0 R, -ε / 2 + h 1 t < ε / 2 + h 0 t := by
    intro t ht
    have hsep := hgeom.2.1 t ht
    have hnonneg := mul_nonneg hc₁.le (sq_nonneg ‖t‖)
    linarith only [hε, hsep, hnonneg]
  rw [Set.inter_eq_left.mpr (section3Graph_subset_frontier_gap a Q ε R h hgap i)]
  exact section3Graph_eq_image a Q ε R h i


end PaperFormalization.Internal
