import ClassicalFPP.SpinCompactRealization
import ClassicalFPP.SpinOddAction
import ClassicalFPP.SpinFullTransition
import ClassicalFPP.SpinAxisMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordCompactRepresentation

noncomputable section

open CliffordAlgebra Representation Langlands.RealCoveringGroups
open Langlands.ClassicalAndExceptionalGroups
open scoped Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

namespace ClassicalFPP.SpinClifford

attribute [local instance] LieRing.ofAssociativeRing

private local instance realModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance realScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

private local instance realEndAlgebra (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Algebra ℝ (Module.End ℂ V) := Algebra.compHom _ Complex.ofRealHom

private local instance realEvenAlgebra {I : Type} [Fintype I] :
    Algebra ℝ (CliffordAlgebra.even (form I)) := Algebra.compHom _ Complex.ofRealHom

private local instance realEvenScalarTower {I : Type} [Fintype I] :
    IsScalarTower ℝ ℂ (CliffordAlgebra.even (form I)) := IsScalarTower.of_algebraMap_eq' rfl

private local instance finiteStandardSpace (I : Type) [Fintype I] :
    Module.Finite ℂ (standardSpace I) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card I / 2))).ExteriorAlgebra

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

local notation "J" => Fin (n + 1)
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

private local instance spinTopologicalGroup {k : ℕ}
    [TopologicalSpace (CliffordAlgebra (realForm (Fin (k + 1))))]
    [IsModuleTopology ℝ (CliffordAlgebra (realForm (Fin (k + 1))))] :
    IsTopologicalGroup (compactSpin (Fin (k + 1))) := isTopologicalGroup_spinGroup _

variable [TopologicalSpace (CliffordAlgebra (realForm (Fin (n + 1))))]
  [IsModuleTopology ℝ (CliffordAlgebra (realForm (Fin (n + 1))))]
  [T2Space (compactSpin (Fin (n + 1)))]
  (C : RealCoveringGroup.AlgebraicDoubleCover
    (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) (compactSpin (Fin (n + 1))))
  (hp : IsCoveringMap (C.proj : compactSpin (Fin (n + 1)) → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

/-- Every finite-dimensional complex even Clifford action is smooth for the actual covered atlas. -/
theorem isSmoothFiniteRepresentation_clifford
    (A : CliffordAlgebra.even (form J) →ₐ[ℂ] Module.End ℂ X) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    IsSmoothFiniteRepresentation (I := Iₒ) inferInstance
      (realSpinRepresentationOfClifford (fun _ : J ↦ (-1 : ℝ)) A) := by
  let := typeACoveredCompactChartedSpace C hp
  let := typeACoveredCompactLieGroup C hp
  exact isSmoothFiniteRepresentation_evenCliffordCompact (-1) C hp
    (ContinuousMulEquiv.refl _) ((A.restrictScalars ℝ).comp
      (complexifyCoordinateEvenClifford (fun _ : J ↦ (-1 : ℝ))))

/-- A full Clifford action gives the same smooth compact action after restriction to the even algebra. -/
theorem isSmoothFiniteRepresentation_full
    (F : CliffordAlgebra (form J) →ₐ[ℂ] Module.End ℂ X) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    IsSmoothFiniteRepresentation (I := Iₒ) inferInstance (fullRepresentation F) :=
  isSmoothFiniteRepresentation_clifford C hp (F.comp (CliffordAlgebra.even (form J)).val)

/-- The prescribed odd spin action is smooth on its actual exterior space. -/
theorem isSmoothFiniteRepresentation_odd (ho : Odd (Fintype.card J)) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    IsSmoothFiniteRepresentation (I := Iₒ) inferInstance (oddRepresentation (I := J) ho) := by
  simpa only [oddCliffordAction_representation] using
    isSmoothFiniteRepresentation_full C hp (oddCliffordAction ho)

include C hp in
/-- A full-spin transition with a fibre projection belongs to smooth compact induction. -/
theorem fullEndSectionMap_mem_smooth
    (F : CliffordAlgebra (form (Fin (n + 1))) →ₐ[ℂ] Module.End ℂ X) (i₀ : Fin (n + 1))
    (σ : Representation ℂ (spinGroup (residualForm i₀)) Y)
    (φ : IntertwiningMap ((fullRepresentation F).comp (residualInclusion i₀)) σ)
    (x : ℂ) (v : X) :
    letI := typeACoveredCompactChartedSpace C hp
    fullEndSectionMap F i₀ σ φ x v ∈ smoothLocallyFinitePart Iₒ (coind (residualInclusion i₀) σ) := by
  let := typeACoveredCompactChartedSpace C hp
  exact ((smoothLocallyFinitePartIntertwiningEquiv
    (coind (residualInclusion i₀) σ) inferInstance
      (isSmoothFiniteRepresentation_full C hp F)).symm (fullEndSectionMap F i₀ σ φ x) v).property

include C hp in
/-- Each axis inducing fibre has multiplicity one in smooth compact induction. -/
theorem smoothAxisCompactMultiplicity_finrank [Nontrivial (Fin (n + 1))] [Nontrivial X]
    (F : CliffordAlgebra (form (Fin (n + 1))) →ₐ[ℂ] Module.End ℂ X)
    (hF : Function.Surjective (F.comp (CliffordAlgebra.even (form (Fin (n + 1)))).val))
    (i₀ : Fin (n + 1)) (ε : ℂ) (hε : ε * ε = 1) :
    letI := typeACoveredCompactChartedSpace C hp
    Module.finrank ℂ (IntertwiningMap (fullRepresentation F)
      (smoothLocallyFinitePart Iₒ
        (coind (residualInclusion i₀) (axisSubrepresentation F i₀ ε).toRepresentation)).toRepresentation) = 1 := by
  let := typeACoveredCompactChartedSpace C hp
  rw [(smoothLocallyFinitePartIntertwiningEquiv (ρ := fullRepresentation F)
    (coind (residualInclusion i₀) (axisSubrepresentation F i₀ ε).toRepresentation) inferInstance
      (isSmoothFiniteRepresentation_full C hp F)).finrank_eq]
  exact axisCompactMultiplicity_finrank F i₀ hF ε hε

set_option backward.isDefEq.respectTransparency.types false in
/-- Multiplicity one for the prescribed odd spin action and its actual residual axis fibres. -/
theorem smoothOddAxisCompactMultiplicity_finrank [Nontrivial (Fin (n + 1))]
    (ho : Odd (Fintype.card (Fin (n + 1)))) (i₀ : Fin (n + 1)) (ε : ℂ) (hε : ε * ε = 1) :
    letI := typeACoveredCompactChartedSpace C hp
    Module.finrank ℂ (IntertwiningMap (fullRepresentation (oddCliffordAction (I := Fin (n + 1)) ho))
      (smoothLocallyFinitePart (V := coindV (residualInclusion i₀)
        (axisSubrepresentation (oddCliffordAction ho) i₀ ε).toRepresentation) Iₒ (coind (residualInclusion i₀)
        (axisSubrepresentation (oddCliffordAction ho) i₀ ε).toRepresentation)).toRepresentation) = 1 := by
  exact smoothAxisCompactMultiplicity_finrank C hp (oddCliffordAction ho)
    (oddCliffordAction_even_surjective ho) i₀ ε hε

/-- The given half-spin action is the smooth action, with its volume eigenspace unchanged. -/
theorem isSmoothFiniteRepresentation_half
    (F : CliffordAlgebra (form J) ≃ₐ[ℂ] Module.End ℂ X) (ε : ℂ) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    IsSmoothFiniteRepresentation (I := Iₒ) inferInstance (halfRepresentation F ε) :=
  isSmoothFiniteRepresentation_clifford C hp
    (evenCliffordVolumeAction (form J) (Pi.basisFun ℂ J) form_ortho F ε)

variable (F : CliffordAlgebra (form (Fin (n + 1))) ≃ₐ[ℂ] Module.End ℂ X)
  (he : Even (Fintype.card (Fin (n + 1)))) (ε : ℂ) (i₀ : Fin (n + 1))
  (σ : Representation ℂ (spinGroup (residualForm i₀)) Y)
  (φ : Representation.Equiv ((halfRepresentation F (-ε)).comp (residualInclusion i₀)) σ)

include C hp in
/-- The calculated end sections lie in the actual smooth locally finite compact induction. -/
theorem endSectionMap_mem_smooth (x : ℂ) (v : chirality F.toAlgHom ε) :
    letI := typeACoveredCompactChartedSpace C hp
    endSectionMap F he ε i₀ σ φ x v ∈ smoothLocallyFinitePart Iₒ (coind (residualInclusion i₀) σ) := by
  let := typeACoveredCompactChartedSpace C hp
  let hμ := isSmoothFiniteRepresentation_half C hp F ε
  exact ((smoothLocallyFinitePartIntertwiningEquiv
    (coind (residualInclusion i₀) σ) inferInstance hμ).symm
      (endSectionMap F he ε i₀ σ φ x) v).property

include C hp he φ in
/-- Smooth compact induction retains the complete multiplicity-one space of the chosen half-spin. -/
theorem smoothEndMultiplicity_finrank (hε : ε * ε = 1) :
    letI := typeACoveredCompactChartedSpace C hp
    Module.finrank ℂ (IntertwiningMap (halfRepresentation F ε)
      (smoothLocallyFinitePart Iₒ (coind (residualInclusion i₀) σ)).toRepresentation) = 1 := by
  let := typeACoveredCompactChartedSpace C hp
  rw [(smoothLocallyFinitePartIntertwiningEquiv
    (coind (residualInclusion i₀) σ) inferInstance
      (isSmoothFiniteRepresentation_half C hp F ε)).finrank_eq]
  exact endMultiplicity_finrank F he ε i₀ σ φ hε

end ClassicalFPP.SpinClifford
