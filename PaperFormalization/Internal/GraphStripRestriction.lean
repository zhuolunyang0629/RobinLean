module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperFormalization.Internal.GraphStripVolume
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Restricting physical graph-strip volume to the domain

The bottom face of a graph strip has zero physical volume. Transporting the
almost-everywhere equality of the parameter intervals therefore identifies
the closed-strip and open-bottom-strip restrictions of volume. An actual
inclusion of the open-bottom strip then gives measure domination by the domain.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure

namespace PaperFormalization.Internal

/-- If the positive-height graph strip lies in a set, volume restricted to the
closed graph strip is dominated by volume restricted to that set. -/
theorem volume_restrict_orthonormal_graph_strip_le
    {d n : ℕ}
    (x : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) (hφ : ContinuousOn φ s) (a : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hstrip :
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))) ''
          (s ×ˢ Set.Ioc (0 : ℝ) a) ⊆ Ω) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))) ''
          (s ×ˢ Set.Icc (0 : ℝ) a)) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω := by
  classical
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := s.piecewise φ 0
  let Ψ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))
  let Ψ₀ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ₀ p.1 + p.2))
  let ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)
  let Cc := s ×ˢ Set.Icc (0 : ℝ) a
  let Co := s ×ˢ Set.Ioc (0 : ℝ) a
  have hφ₀ : Measurable φ₀ :=
    hφ.measurable_piecewise continuous_zero.continuousOn hs
  obtain ⟨hpres, hemb⟩ := measurePreserving_orthonormal_graph_shear x Q hφ₀
  have hCo : MeasurableSet Co := hs.prod measurableSet_Ioc
  have heq : Set.EqOn Ψ Ψ₀ Co := by
    intro p hp
    dsimp only [Ψ, Ψ₀, φ₀]
    rw [Set.piecewise_eq_of_mem s φ 0 hp.1]
  have hopen : Measure.map Ψ (ν.restrict Co) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ψ '' Co) := by
    rw [Measure.map_congr (heq.aeEq_restrict hCo),
      Set.image_congr (fun p hp ↦ heq hp)]
    exact (hpres.restrict_image_emb hemb Co).map_eq
  have hsets : Co =ᵐ[ν] Cc :=
    Measure.set_prod_ae_eq Filter.EventuallyEq.rfl
      (Ioc_ae_eq_Icc : Set.Ioc (0 : ℝ) a =ᵐ[volume] Set.Icc (0 : ℝ) a)
  have hsource : ν.restrict Cc = ν.restrict Co :=
    Measure.restrict_congr_set hsets.symm
  change (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ψ '' Cc) ≤
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω
  calc
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ψ '' Cc) =
        Measure.map Ψ (ν.restrict Cc) :=
      (map_orthonormal_graph_strip_volume x Q hs hφ a).symm
    _ = Measure.map Ψ (ν.restrict Co) := congrArg (Measure.map Ψ) hsource
    _ = (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ψ '' Co) := hopen
    _ ≤ (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω :=
      Measure.restrict_mono_set _ hstrip

end PaperFormalization.Internal

end
