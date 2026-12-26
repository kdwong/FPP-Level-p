import ClassicalFPP.SpinHighestDominance
import ClassicalFPP.EigenvalueOccurrence
import ClassicalFPP.OrthogonalHighestFirstWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactHighestWeight

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Module Representation RealCoveringGroup
open Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace ClassicalFPP.SpinClifford

attribute [local instance] LieRing.ofAssociativeRing
  canonicalComplexRealModule canonicalComplexScalarTower

variable {n : ℕ} {L V : Type*} [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  [AddCommGroup V] [Module ℂ V]
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V)
  (hρ : IsCompactSpinSmooth C hp hV ρ)
  (Ξ : TypeBRightCompactRowCoordinates C hp) (weight : Fin ((n + 1) / 2) → ℂ)
  (H : HasCompactSpinHighestWeight C hp hV ρ hρ Ξ weight)

/-- The actual lifted plane generator is spanned by its eigenspaces. -/
theorem compact_plane_eigenspaces_span
    (e : (Fin 2 ⊕ Fin (Fintype.card (Fin (n + 1)) - 2)) ≃ Fin (n + 1)) :
    (⨆ z : ℂ, (compactPlaneWeightOperator C hp hV ρ hρ e).eigenspace z) = ⊤ := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  let D := finiteRepresentationDifferential hV ρ hρ
    (rootCompactGenerator (typeACoveredCompactPlaneRotation C hp e)
      (typeACoveredCompactPlaneRotation_zero C hp e))
  have hs : (⨆ z : ℂ, D.eigenspace z) = ⊤ :=
    iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period hV ρ hρ
      (typeACoveredCompactPlaneRotation C hp e) (contMDiff_typeACoveredCompactPlaneRotation C hp e)
      (typeACoveredCompactPlaneRotation_zero C hp e) (typeACoveredCompactPlaneRotation_add C hp e)
      (4 * Real.pi) (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (typeACoveredCompactPlaneRotation_four_pi C hp e)
  apply top_unique
  rw [← hs]
  apply iSup_le
  intro z v hv
  apply Submodule.mem_iSup_of_mem (Complex.I * z)
  apply Module.End.mem_eigenspace_iff.mpr
  change Complex.I • D v = (Complex.I * z) • v
  rw [Module.End.mem_eigenspace_iff.mp hv, smul_smul]

variable [ConnectedSpace L] [IsIrreducible ρ]

include H

/-- Every eigenvalue of the actual first lifted plane rotation is bounded above by the original highest weight. -/
theorem compact_first_plane_weight_upper (hr : 1 ≤ (n + 1) / 2) (u : ℂ)
    (hu : (compactPlaneWeightOperator C hp hV ρ hρ (Ξ.e ⟨0, hr⟩)).HasEigenvalue u) :
    u.re ≤ (weight ⟨0, hr⟩).re := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  let 𝔤 := skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix Ξ.opp)
  let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp Ξ.d.symm.toLieHom
  letI : Module.Finite ℂ V := hV
  letI : LieRingModule 𝔤 V := LieRingModule.compLieHom V d
  letI : LieModule ℂ 𝔤 V := LieModule.compLieHom V d
  letI : LieModule.IsIrreducible ℂ 𝔤 V := isIrreducible_orthogonal_differential hV ρ hρ Ξ.d
  obtain ⟨v, hv, hw, hk⟩ := H
  obtain ⟨w, hw'⟩ := hu.exists_hasEigenvector
  have hD : d (orthogonalPairingRootVector Ξ.opp Ξ.ho (Ξ.p ⟨0, hr⟩) (Ξ.p ⟨0, hr⟩)) =
      compactPlaneWeightOperator C hp hV ρ hρ (Ξ.e ⟨0, hr⟩) := by
    change complexifiedFiniteRepresentationLieHom hV ρ hρ
      (Ξ.d.symm (orthogonalPairingRootVector Ξ.opp Ξ.ho (Ξ.p ⟨0, hr⟩) (Ξ.p ⟨0, hr⟩))) = _
    rw [← Ξ.hd ⟨0, hr⟩, Ξ.d.symm_apply_apply]
    rfl
  apply ClassicalFPP.paired_highestWeight_first_upper Ξ.opp Ξ.ho Ξ.p Ξ.h Ξ.hneg Ξ.hinj
    Ξ.hpos Ξ.hsurj Ξ.hanti hr weight v hv (fun i ↦ hw i) (fun i j hij ↦ hk i j hij) u w hw'.2
  change d (orthogonalPairingRootVector Ξ.opp Ξ.ho (Ξ.p ⟨0, hr⟩) (Ξ.p ⟨0, hr⟩)) w = u • w
  rw [hD]
  exact hw'.apply_eq_smul

/-- A nonzero inducing-fibre map and the inducing circle spectrum give the actual circle-weight inequality. -/
theorem compact_circle_weight_inequality_of_intertwiner
    (hr : 1 ≤ (n + 1) / 2) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : Module.End ℂ W) (φ : V →ₗ[ℂ] W) (hφ : φ ≠ 0) (t k : ℝ)
    (he : ∀ v, D (φ v) = φ (compactPlaneWeightOperator C hp hV ρ hρ (Ξ.e ⟨0, hr⟩) v) +
      (t : ℂ) • φ v)
    (hlower : ∀ u, D.HasEigenvalue u → k ≤ u.re) :
    k ≤ |t| + (weight ⟨0, hr⟩).re :=
  ClassicalFPP.circle_weight_inequality_of_intertwining _ D φ
    (compact_plane_eigenspaces_span C hp hV ρ hρ (Ξ.e ⟨0, hr⟩)) hφ t k (weight ⟨0, hr⟩).re he
    (compact_first_plane_weight_upper C hp hV ρ hρ Ξ weight H hr) hlower

end ClassicalFPP.SpinClifford
