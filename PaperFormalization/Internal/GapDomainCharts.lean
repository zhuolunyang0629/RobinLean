module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.LipschitzBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Orthonormal charts at the two graph faces

At points strictly inside the horizontal ball, the lower face uses the given
coordinates and the upper face uses their vertical reflection. These general
lemmas are applied to Lipschitz extensions in `GapDomain`.
-/

set_option autoImplicit false

public section
open scoped NNReal
open PaperFormalization.Section3
namespace PaperFormalization.Internal

theorem section3_gap_lower_chart {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (K : ℝ≥0) (hh₀ : Continuous (h 0)) (hh₁ : LipschitzWith K (h 1))
    (x : EuclideanSpace ℝ (Fin n)) (hxR : ‖(Q (x - a)).fst‖ < R)
    (hxb : (Q (x - a)).snd = -ε / 2 + h 1 (Q (x - a)).fst)
    (hxt : (Q (x - a)).snd < ε / 2 + h 0 (Q (x - a)).fst) :
    ∃ r : ℝ, 0 < r ∧ ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      φ 0 = 0 ∧ LipschitzOnWith K φ (Metric.ball 0 r) ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
          ‖y‖ < r → |t| < r →
          (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ section3GapSet Set.univ a Q ε R h 0 R ↔
            φ y < t) := by
  let p := fun u : EuclideanSpace ℝ (Fin n) => (Q (u - a)).fst
  let v := fun u : EuclideanSpace ℝ (Fin n) => (Q (u - a)).snd
  have hp : Continuous p := (WithLp.continuous_fst 2 _ _).comp
    (Q.continuous.comp (continuous_id.sub continuous_const))
  have hv : Continuous v := (WithLp.continuous_snd 2 _ _).comp
    (Q.continuous.comp (continuous_id.sub continuous_const))
  let V := {u | ‖p u‖ < R ∧ v u < ε / 2 + h 0 (p u)}
  have hV : IsOpen V := (isOpen_lt hp.norm continuous_const).inter
    (isOpen_lt hv (continuous_const.add (hh₀.comp hp)))
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV x ⟨hxR, hxt⟩
  let φ := fun y => h 1 (p x + y) - h 1 (p x)
  have hφ : LipschitzWith K φ := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simpa only [φ, dist_sub_right, dist_add_left] using hh₁.dist_le_mul (p x + y) (p x + z)
  refine ⟨δ / 3, by positivity, φ, by simp only [φ, add_zero, sub_self],
    hφ.lipschitzOnWith, ?_⟩
  intro y t hy ht
  let u := x + Q.symm (WithLp.toLp 2 (y, t))
  have hcoord : Q (u - a) = Q (x - a) + WithLp.toLp 2 (y, t) := by
    dsimp [u]
    rw [show x + Q.symm (WithLp.toLp 2 (y, t)) - a =
      (x - a) + Q.symm (WithLp.toLp 2 (y, t)) by abel, map_add, Q.apply_symm_apply]
  have hpcoord : p u = p x + y := by
    simp only [p, hcoord, WithLp.add_fst, WithLp.toLp_fst]
  have hvcoord : v u = v x + t := by
    simp only [v, hcoord, WithLp.add_snd, WithLp.toLp_snd]
  have hnorm : ‖WithLp.toLp 2 (y, t)‖ ≤ ‖y‖ + |t| := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (y, t))
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs] at hsq
    nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 (y, t)), norm_nonneg y,
      abs_nonneg t, mul_nonneg (norm_nonneg y) (abs_nonneg t)]
  have hu : u ∈ V := by
    apply hδV
    rw [Metric.mem_ball, dist_eq_norm]
    have hud : u - x = Q.symm (WithLp.toLp 2 (y, t)) := by dsimp [u]; abel
    rw [hud, Q.symm.norm_map]
    linarith only [hnorm, hy, ht, hδ]
  have huR : ‖p u‖ < R := hu.1
  have hut : v u < ε / 2 + h 0 (p u) := hu.2
  change (u ∈ section3GapSet Set.univ a Q ε R h 0 R ↔ φ y < t)
  simp only [section3GapSet, Set.mem_ofPred_eq, Set.mem_univ, true_and, sub_zero]
  change (‖p u‖ < R ∧ -ε / 2 + h 1 (p u) < v u ∧
    v u < ε / 2 + h 0 (p u) ∧ ‖p u‖ < R) ↔ φ y < t
  rw [and_iff_right huR, and_iff_left (And.intro hut huR), hpcoord, hvcoord]
  change (-ε / 2 + h 1 (p x + y) < v x + t) ↔ h 1 (p x + y) - h 1 (p x) < t
  change v x = -ε / 2 + h 1 (p x) at hxb
  rw [hxb]
  constructor <;> intro hlt <;> linarith only [hlt]


/-- Reflection of the vertical coordinate gives a chart at an upper graph point. -/
theorem section3_gap_upper_chart {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (K : ℝ≥0) (hh₀ : LipschitzWith K (h 0)) (hh₁ : Continuous (h 1))
    (x : EuclideanSpace ℝ (Fin n)) (hxR : ‖(Q (x - a)).fst‖ < R)
    (hxb : -ε / 2 + h 1 (Q (x - a)).fst < (Q (x - a)).snd)
    (hxt : (Q (x - a)).snd = ε / 2 + h 0 (Q (x - a)).fst) :
    ∃ r : ℝ, 0 < r ∧
      ∃ Q' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        φ 0 = 0 ∧ LipschitzOnWith K φ (Metric.ball 0 r) ∧
          ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
            ‖y‖ < r → |t| < r →
            (x + Q'.symm (WithLp.toLp 2 (y, t)) ∈ section3GapSet Set.univ a Q ε R h 0 R ↔
              φ y < t) := by
  let J := LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n - 1))))
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
  let Q' := Q.trans J
  let g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := ![fun y => -h 1 y, fun y => -h 0 y]
  have hp (u : EuclideanSpace ℝ (Fin n)) : (Q' (u - a)).fst = (Q (u - a)).fst := rfl
  have hv (u : EuclideanSpace ℝ (Fin n)) : (Q' (u - a)).snd = -(Q (u - a)).snd := rfl
  have heq : section3GapSet Set.univ a Q' ε R g 0 R =
      section3GapSet Set.univ a Q ε R h 0 R := by
    ext u
    simp only [section3GapSet, Set.mem_ofPred_eq, Set.mem_univ, true_and, hp, hv, sub_zero]
    change (‖(Q (u - a)).fst‖ < R ∧
      -ε / 2 + -h 0 (Q (u - a)).fst < -(Q (u - a)).snd ∧
      -(Q (u - a)).snd < ε / 2 + -h 1 (Q (u - a)).fst ∧
      ‖(Q (u - a)).fst‖ < R) ↔ _
    constructor <;> rintro ⟨hr, hb, ht, hr'⟩
    · exact ⟨hr, by linarith only [ht], by linarith only [hb], hr'⟩
    · exact ⟨hr, by linarith only [ht], by linarith only [hb], hr'⟩
  have hg₀ : Continuous (g 0) := hh₁.neg
  have hg₁ : LipschitzWith K (g 1) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simpa only [g, Matrix.cons_val_one, Matrix.cons_val_zero, dist_neg_neg] using hh₀.dist_le_mul y z
  have hxb' : (Q' (x - a)).snd = -ε / 2 + g 1 (Q' (x - a)).fst := by
    rw [hv, hp]
    change -(Q (x - a)).snd = -ε / 2 + -h 0 (Q (x - a)).fst
    linarith only [hxt]
  have hxt' : (Q' (x - a)).snd < ε / 2 + g 0 (Q' (x - a)).fst := by
    rw [hv, hp]
    change -(Q (x - a)).snd < ε / 2 + -h 1 (Q (x - a)).fst
    linarith only [hxb]
  obtain ⟨r, hr, φ, hφ, hφL, hc⟩ :=
    section3_gap_lower_chart a Q' ε R g K hg₀ hg₁ x (by rw [hp]; exact hxR) hxb' hxt'
  exact ⟨r, hr, Q', φ, hφ, hφL, by simpa only [heq] using hc⟩

end PaperFormalization.Internal
