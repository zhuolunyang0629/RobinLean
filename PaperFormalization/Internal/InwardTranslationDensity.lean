module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A density passage for L² inequalities with controlled differences. -/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal


lemma inwardTranslation_density_passage
    {X α B C T : Type*} [NormedAddCommGroup X] [MeasurableSpace α]
    [NormedAddCommGroup B] [NormedAddCommGroup C]
    (μ : Measure α) (F : X → α → B) (G : X → α → C)
    (e : T → X) (hdense : DenseRange e) (L K c : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hFMem : ∀ w, MemLp (F w) 2 μ) (hGMem : ∀ w, MemLp (G w) 2 μ)
    (hFlipschitz : ∀ w v, lpNorm (F w - F v) 2 μ ≤ L * ‖w - v‖)
    (hGlipschitz : ∀ w v, lpNorm (G w - G v) 2 μ ≤ K * ‖w - v‖)
    (hsmooth : ∀ φ, lpNorm (F (e φ)) 2 μ ≤ c * lpNorm (G (e φ)) 2 μ)
    (u : X) : lpNorm (F u) 2 μ ≤ c * lpNorm (G u) 2 μ := by
  have htwo : (1 : ENNReal) ≤ 2 := by norm_num
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let Ktotal : ℝ := L + c * K
  have hKtotal : 0 ≤ Ktotal := by positivity
  let δ : ℝ := ε / (Ktotal + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨φ, hclose⟩ := (Metric.denseRange_iff.mp hdense) u δ hδ
  have hdist : ‖u - e φ‖ < δ := by simpa only [dist_eq_norm] using hclose
  have hFnear := lpNorm_le_lpNorm_add_lpNorm_sub' (hFMem (e φ)) htwo
    (f := F u) (g := F (e φ))
  have hGnear := lpNorm_le_lpNorm_add_lpNorm_sub' (hGMem u) htwo
    (f := G (e φ)) (g := G u)
  have hGnear' : lpNorm (G (e φ)) 2 μ ≤ lpNorm (G u) 2 μ +
      K * ‖u - e φ‖ := by
    calc
      lpNorm (G (e φ)) 2 μ ≤ lpNorm (G u) 2 μ + lpNorm (G (e φ) - G u) 2 μ := hGnear
      _ = lpNorm (G u - G (e φ)) 2 μ + lpNorm (G u) 2 μ := by
        rw [lpNorm_sub_comm, add_comm]
      _ ≤ K * ‖u - e φ‖ + lpNorm (G u) 2 μ := by
        exact add_le_add (hGlipschitz u (e φ)) le_rfl
      _ = lpNorm (G u) 2 μ + K * ‖u - e φ‖ := by ring
  have hFnear' : lpNorm (F u) 2 μ ≤ lpNorm (F (e φ)) 2 μ +
      (L) * ‖u - e φ‖ := by
    calc
      lpNorm (F u) 2 μ ≤ lpNorm (F (e φ)) 2 μ + lpNorm (F u - F (e φ)) 2 μ := hFnear
      _ ≤ lpNorm (F (e φ)) 2 μ + (L) * ‖u - e φ‖ :=
        add_le_add le_rfl (hFlipschitz u (e φ))
  have hεbound : Ktotal * δ ≤ ε := by
    have hfrac : Ktotal / (Ktotal + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < Ktotal + 1)]
      nlinarith
    calc
      Ktotal * δ = (Ktotal / (Ktotal + 1)) * ε := by dsimp [δ]; ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hfrac hε.le
      _ = ε := by ring
  calc
    lpNorm (F u) 2 μ ≤ lpNorm (F (e φ)) 2 μ +
        (L) * ‖u - e φ‖ := hFnear'
    _ ≤ c * lpNorm (G (e φ)) 2 μ + (L) * ‖u - e φ‖ :=
      add_le_add (hsmooth φ) le_rfl
    _ ≤ c * (lpNorm (G u) 2 μ + K * ‖u - e φ‖) +
        (L) * ‖u - e φ‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hGnear' hc) le_rfl
    _ = c * lpNorm (G u) 2 μ + Ktotal * ‖u - e φ‖ := by
      dsimp [Ktotal]
      ring
    _ ≤ c * lpNorm (G u) 2 μ + Ktotal * δ := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hdist.le hKtotal)
    _ ≤ c * lpNorm (G u) 2 μ + ε := add_le_add le_rfl hεbound

end PaperFormalization.Internal

end
