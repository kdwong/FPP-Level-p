import ClassicalFPP.SpinHighestPlaneBound
import ClassicalFPP.SpinPlaneReversal
import ClassicalFPP.EigenvalueAbsoluteOccurrence

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Module Representation RealCoveringGroup
open Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.SpinClifford

attribute [local instance] LieRing.ofAssociativeRing
  canonicalComplexRealModule canonicalComplexScalarTower

variable {n : ℕ} {L V : Type*} [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L] [ConnectedSpace L]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  [AddCommGroup V] [Module ℂ V]
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V) [IsIrreducible ρ]
  (hρ : IsCompactSpinSmooth C hp hV ρ)
  (Ξ : TypeBRightCompactRowCoordinates C hp) (weight : Fin ((n + 1) / 2) → ℂ)
  (H : HasCompactSpinHighestWeight C hp hV ρ hρ Ξ weight)

include H

theorem compact_first_plane_abs_re_upper (hn : 2 ≤ n) (hr : 1 ≤ (n + 1) / 2) (u : ℂ)
    (hu : (compactPlaneWeightOperator C hp hV ρ hρ (Ξ.e ⟨0, hr⟩)).HasEigenvalue u) :
    |u.re| ≤ (weight ⟨0, hr⟩).re := by
  refine abs_le.mpr ⟨?_, compact_first_plane_weight_upper C hp hV ρ hρ Ξ weight H hr u hu⟩
  have h := compact_first_plane_weight_upper C hp hV ρ hρ Ξ weight H hr (-u)
    (compact_plane_hasEigenvalue_neg C hp hV ρ hρ hn (Ξ.e ⟨0, hr⟩) u hu)
  simp only [Complex.neg_re] at h
  linarith

/-- The inducing spectrum may contain both signs; no orientation summand is discarded. -/
theorem compact_circle_abs_weight_inequality_of_intertwiner
    (hn : 2 ≤ n) (hr : 1 ≤ (n + 1) / 2) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : Module.End ℂ W) (φ : V →ₗ[ℂ] W) (hφ : φ ≠ 0) (t k : ℝ)
    (he : ∀ v, D (φ v) = φ (compactPlaneWeightOperator C hp hV ρ hρ (Ξ.e ⟨0, hr⟩) v) +
      (t : ℂ) • φ v)
    (hlower : ∀ u, D.HasEigenvalue u → k ≤ |u.re|) :
    k ≤ |t| + (weight ⟨0, hr⟩).re :=
  ClassicalFPP.circle_abs_weight_inequality_of_intertwining _ D φ
    (compact_plane_eigenspaces_span C hp hV ρ hρ (Ξ.e ⟨0, hr⟩)) hφ t k (weight ⟨0, hr⟩).re he
    (compact_first_plane_abs_re_upper C hp hV ρ hρ Ξ weight H hn hr) hlower

end ClassicalFPP.SpinClifford
