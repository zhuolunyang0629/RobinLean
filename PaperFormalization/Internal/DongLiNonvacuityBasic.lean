module

public import PaperFormalization.Frozen.DongLiWeakIdentity
public import PaperFormalization.Frozen.DongLiDualNorm
public import PaperFormalization.Frozen.DongLiW1pNorm
public import PaperFormalization.Frozen.DongLiW1p
public import PaperFormalization.Frozen.DongLiIdentityOscillation
public import Mathlib.Analysis.Normed.Module.Connected

/-! Zero data and the identity-coefficient oscillation for the Dong–Li witness. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators

namespace PaperFormalization.Internal

def dongli_zero_boundary_datum (d : ℕ) (p : ℝ) (Ω : dongli_O d) :
    dongli_boundary_datum d p Ω :=
  ⟨0, (fun _ _ _ => rfl), ⟨0, fun _ => by simp⟩⟩

theorem dongli_identity_oscillation_nonneg (d : ℕ) (r θ : ℝ)
    (hr : 0 < r) (hθ : 0 ≤ θ) : dongli_identity_oscillation d r θ := by
  intro i j
  have hvol : (volume (Metric.ball (0 : dongli_E (d - 1)) r)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2
      ⟨(Metric.measure_ball_pos _ _ hr).ne', measure_ball_lt_top.ne⟩
  have havg : (∫ _z in Metric.ball (0 : dongli_E (d - 1)) r,
      (if i = j then (1 : ℝ) else 0)) /
      (volume (Metric.ball (0 : dongli_E (d - 1)) r)).toReal =
        if i = j then 1 else 0 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    split_ifs <;> simp [hvol]
  rw [havg]
  simpa using hθ

end PaperFormalization.Internal

end
