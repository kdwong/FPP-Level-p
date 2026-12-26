import ClassicalFPP.SpinHighestWeights
import ClassicalFPP.SpinResidualAxisSurjectivity
import ClassicalFPP.SpinOrderedRealCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CliffordAlgebra Module Representation RealCoveringGroup
open Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups

namespace ClassicalFPP.SpinClifford

attribute [local instance] canonicalComplexRealModule canonicalComplexScalarTower

variable {I : Type} [Fintype I] [LinearOrder I]
  {X : Type*} [AddCommGroup X] [Module ℂ X] [Nontrivial X]
  (F : CliffordAlgebra (form I) →ₐ[ℂ] Module.End ℂ X)
  (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form I)).val))
  (ho : Odd (Fintype.card I)) (i₀ : I) {n : ℕ}
  (e : Fin (n + 1) ≃o ↥(({i₀} : Finset I)ᶜ))

/-- Increasing coordinates for the even Clifford action on the original axis eigenspace. -/
def orderedResidualAxisEvenAction (ε : ℂ) :
    CliffordAlgebra.even (form (Fin (n + 1))) →ₐ[ℂ]
      Module.End ℂ (axisSubrepresentation F i₀ ε).toSubmodule :=
  (residualAxisEvenAction F hF ho i₀ ε).comp (coordinateEvenCliffordEquiv e.toEquiv).toAlgHom

theorem orderedResidualAxisEvenAction_surjective (ε : ℂ) (hε : ε * ε = 1) :
    Function.Surjective (orderedResidualAxisEvenAction F hF ho i₀ e ε) :=
  (residualAxisEvenAction_surjective F hF ho i₀ ε hε).comp
    (coordinateEvenCliffordEquiv e.toEquiv).surjective

theorem orderedResidualAxisEvenAction_volume (ε : ℂ)
    (he : Even (Fintype.card (Fin (n + 1)))) :
    orderedResidualAxisEvenAction F hF ho i₀ e ε (typeBEvenNormalizedVolume form_ortho he) =
      (residualVolumeScalar F hF i₀ * ε) • 1 := by
  change residualAxisEvenAction F hF ho i₀ ε
    (coordinateEvenCliffordEquiv e.toEquiv (typeBEvenNormalizedVolume form_ortho he)) = _
  rw [coordinateEvenCliffordEquiv_volume]
  exact residualAxisEvenAction_volume F hF ho i₀ ε

/-- Increasing relabelling retains the actual residual Spin action on the original fibre. -/
theorem orderedResidualAxisEvenAction_representation (ε : ℂ) (g : compactSpin (Fin (n + 1))) :
    realSpinRepresentationOfClifford (fun _ : Fin (n + 1) ↦ (-1 : ℝ))
        (orderedResidualAxisEvenAction F hF ho i₀ e ε) g =
      (axisSubrepresentation F i₀ ε).toRepresentation
        (residualCoordinateSpinEquiv i₀ (coordinateRealSpinEquiv e.toEquiv g)) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change residualCoordinateAction F i₀
    (CliffordAlgebra.map (coordinateIsometryEquiv e.toEquiv).toIsometry
      (complexifyCoordinateClifford (fun _ : Fin (n + 1) ↦ (-1 : ℝ)) g.val)) x.val = _
  rw [coordinateComplexification]
  exact LinearMap.congr_fun (fullRepresentation_residualCoordinateAction F i₀
    (coordinateRealSpinEquiv e.toEquiv g)) x.val

variable [Nontrivial I] [FiniteDimensional ℂ X]
  {L : Type*} [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L] [ConnectedSpace L]
  [TopologicalSpace (CliffordAlgebra (realForm (Fin (n + 1))))]
  [IsModuleTopology ℝ (CliffordAlgebra (realForm (Fin (n + 1))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (E : L ≃ₜ* compactSpin (Fin (n + 1)))
  (hz : (E C.z : CliffordAlgebra (realForm (Fin (n + 1)))) = -1)
  (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (realForm (Fin (n + 1))) (E g) : Module.End ℝ (Fin (n + 1) → ℝ)))

include hz hx

/-- The original residual fibre has the highest-weight sign determined by its actual normalized volume. -/
theorem residualAxis_signedHighestWeight (ε : ℂ) (hε : ε * ε = 1)
    (hn : 1 ≤ n) (he : Even (Fintype.card (Fin (n + 1))))
    (Ξ : TypeBRightCompactRowCoordinates C hp) (b : TypeASpinLabel n)
    (hlabel : residualVolumeScalar F hF i₀ * ε = typeBSpinLabelSign b) :
    HasTypeBRightCompactRowHighestWeight C hp Ξ b 0
      ((orderedResidualAxisEvenAction F hF ho i₀ e ε).toMonoidHom.comp
        (typeBRightComplexCliffordHom E.toMulEquiv)) := by
  letI := axisSubrepresentation_nontrivial F i₀ ε hε
  apply evenAction_signedHighestWeight C hp E hz hx _
    (orderedResidualAxisEvenAction_surjective F hF ho i₀ e ε hε) hn he Ξ b
  rw [orderedResidualAxisEvenAction_volume, hlabel]

/-- Every original axis sign has its intrinsic signed highest-weight label. -/
theorem exists_residualAxis_signedHighestWeight (ε : ℂ) (hε : ε * ε = 1)
    (hn : 1 ≤ n) (he : Even (Fintype.card (Fin (n + 1))))
    (Ξ : TypeBRightCompactRowCoordinates C hp) :
    ∃ b : TypeASpinLabel n, typeBSpinLabelSign b = residualVolumeScalar F hF i₀ * ε ∧
      HasTypeBRightCompactRowHighestWeight C hp Ξ b 0
        ((orderedResidualAxisEvenAction F hF ho i₀ e ε).toMonoidHom.comp
          (typeBRightComplexCliffordHom E.toMulEquiv)) := by
  have hs : (residualVolumeScalar F hF i₀ * ε) * (residualVolumeScalar F hF i₀ * ε) = 1 := by
    rw [mul_mul_mul_comm, residualVolumeScalar_sq, hε, one_mul]
  have hsign : residualVolumeScalar F hF i₀ * ε = 1 ∨ residualVolumeScalar F hF i₀ * ε = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simpa only [pow_two, one_mul] using hs
  have hlabel : ∃ b : TypeASpinLabel n, residualVolumeScalar F hF i₀ * ε = typeBSpinLabelSign b := by
    rcases hsign with h | h
    · exact ⟨⟨false, by simp⟩, by simpa [typeBSpinLabelSign] using h⟩
    · exact ⟨⟨true, fun _ ↦ by simpa using he⟩, by simpa [typeBSpinLabelSign] using h⟩
  obtain ⟨b, hb⟩ := hlabel
  exact ⟨b, hb.symm, residualAxis_signedHighestWeight F hF ho i₀ e C hp E hz hx ε hε hn he Ξ b hb⟩

end ClassicalFPP.SpinClifford
