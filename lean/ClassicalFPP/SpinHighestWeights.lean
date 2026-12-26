import ClassicalFPP.SpinRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASpinLabels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalEvenSpinVolumeComparisons

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CliffordAlgebra Module Representation RealCoveringGroup
open Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.SpinClifford

attribute [local instance] canonicalComplexRealModule canonicalComplexScalarTower

private local instance exteriorFinite (k : ℕ) :
    Module.Finite ℂ (ExteriorAlgebra ℂ (Fin k → ℂ)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin k)).ExteriorAlgebra

/-- In the chosen positive-root order the half-spin weight is positive except possibly at the last coordinate. -/
theorem halfSpinWeight_coordinate {n : ℕ} (he : Even (Fintype.card (Fin (n + 1))))
    (b : TypeASpinLabel n) (i : Fin ((n + 1) / 2)) :
    (typeAGenuinePetiteDoubledWeight ((n + 1) / 2) 0 (typeAPetiteLastNegative b 0) i : ℂ) / 2 =
      if i.val + 1 = (n + 1) / 2 then typeBSpinLabelSign b / 2 else 1 / 2 := by
  have he' : Even (n + 1) := by simpa using he
  by_cases hi : i.val + 1 = (n + 1) / 2 <;> cases hb : b.val <;>
    simp [typeAGenuinePetiteDoubledWeight, typeAPetiteLastNegative, typeBSpinLabelSign, he', hi, hb]

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L] [ConnectedSpace L]
  [TopologicalSpace (CliffordAlgebra (realForm (Fin (n + 1))))]
  [IsModuleTopology ℝ (CliffordAlgebra (realForm (Fin (n + 1))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (E : L ≃ₜ* compactSpin (Fin (n + 1)))
  (hz : (E C.z : CliffordAlgebra (realForm (Fin (n + 1)))) = -1)
  (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (realForm (Fin (n + 1))) (E g) : Module.End ℝ (Fin (n + 1) → ℝ)))
  {X : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

include hz hx

/-- The intrinsic normalized-volume sign is the signed last highest-weight coordinate. -/
theorem evenAction_signedHighestWeight [Nontrivial X]
    (A : CliffordAlgebra.even (form (Fin (n + 1))) →ₐ[ℂ] Module.End ℂ X)
    (hA : Function.Surjective A) (hn : 1 ≤ n) (he : Even (Fintype.card (Fin (n + 1))))
    (Ξ : TypeBRightCompactRowCoordinates C hp) (b : TypeASpinLabel n)
    (hvol : A (typeBEvenNormalizedVolume (form_ortho (I := Fin (n + 1))) he) =
      typeBSpinLabelSign b • 1) :
    HasTypeBRightCompactRowHighestWeight C hp Ξ b 0
      (A.toMonoidHom.comp (typeBRightComplexCliffordHom E.toMulEquiv)) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  let ρ := A.toMonoidHom.comp (typeBRightComplexCliffordHom E.toMulEquiv)
  let Γ := C.preimage (diagonalSignsToSpecialOrthogonal (ι := Fin (n + 1))).range
  obtain ⟨hi, hgΓ⟩ := typeBRightCartan_irreducible_genuine_of_clifford
    C E.toMulEquiv hx form_ortho hz A hA
  letI : IsIrreducible (ρ.comp Γ.subtype) := hi
  letI : IsIrreducible ρ := isIrreducible_of_restriction ρ Γ.subtype
  have hg : C.IsGenuine ρ := fun v ↦ hgΓ v
  have hhalf := typeBRight_complexEvenAction_halfLevel C hp E hx A
  have hχ := typeBRight_halfTurns_character_of_normalizedVolume C hp E hx Ξ
    (by simpa using he) A (typeBSpinLabelSign b) hvol
  obtain ⟨e⟩ := typeBRight_halfLevel_equiv_labelled_halfSpin C hp E hz hx Ξ he ρ hg hhalf
    (typeBSpinLabelSign b) hχ
  have hw₀ := typeBRightEvenCompactHalfSpin_highestWeight
    (CR := C) (hpR := hp) (ER := E) (hzER := hz) (hxER := hx)
    (hn := hn) (Ξ := Ξ) (he := he) (b₀ := b)
  obtain ⟨hs, hw⟩ := hw₀
  exact ⟨hhalf.1, HasPairedCompactHighestWeight.of_equiv Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d
    inferInstance _ hs inferInstance ρ hhalf.1 _ e.symm hw⟩

/-- The original volume eigenspace, with its original Clifford action, has this signed highest weight. -/
theorem halfRepresentation_signedHighestWeight
    (F : CliffordAlgebra (form (Fin (n + 1))) ≃ₐ[ℂ] Module.End ℂ X)
    (hn : 1 ≤ n) (he : Even (Fintype.card (Fin (n + 1))))
    (Ξ : TypeBRightCompactRowCoordinates C hp) (b : TypeASpinLabel n) :
    HasTypeBRightCompactRowHighestWeight C hp Ξ b 0
      ((halfRepresentation F (typeBSpinLabelSign b)).comp E.toMulEquiv.toMonoidHom) := by
  let ε := typeBSpinLabelSign b
  have hε : ε * ε = 1 := typeBSpinLabelSign_sq b
  have hΩ := normalizedCoordinateCliffordVolume_sq (form (Fin (n + 1)))
    (Pi.basisFun ℂ (Fin (n + 1))) form_ortho form_coordinate
  let A := evenCliffordVolumeAction (form (Fin (n + 1)))
    (Pi.basisFun ℂ (Fin (n + 1))) form_ortho F ε
  letI : Nontrivial ((F (normalizedCoordinateCliffordVolume (form (Fin (n + 1)))
      (Pi.basisFun ℂ (Fin (n + 1))))).eigenspace ε) :=
    nontrivial_evenCliffordVolumeEigenspace _ _ form_ortho F he hΩ ε hε
  have hA : Function.Surjective A :=
    evenCliffordVolumeAction_surjective _ _ form_ortho F he hΩ ε hε
  have hvol : A (typeBEvenNormalizedVolume (form_ortho (I := Fin (n + 1))) he) = ε • 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [evenCliffordVolumeAction_apply_val, typeBEvenNormalizedVolume_val]
    exact Module.End.mem_eigenspace_iff.mp v.property
  exact evenAction_signedHighestWeight C hp E hz hx A hA hn he Ξ b hvol

end ClassicalFPP.SpinClifford
