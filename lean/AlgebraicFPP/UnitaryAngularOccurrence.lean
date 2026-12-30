import AlgebraicFPP.UnitaryAngularCochain
import AlgebraicFPP.InductionStageIsolatedMultiplicity
import AlgebraicFPP.UnitaryBlockOccurrence

/-! Occurrence of the prescribed type in the induced representation. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
variable [FiniteDimensional ℂ g]

open TauCeti.Comodule

/-- The compact character on the maximal exterior line tensored with
the highest weight line gives a nonzero class in the induction degree. -/
theorem normalized_occurrence (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (Z : Representations.{0} Q.leviPair) (U : Representations.{0} Q.parabolicPair)
    (hZ : Q.HasHeightScalar Z) (hU : Q.IsNormalizedInflation Z U)
    {z : Z.V} (hz : z ≠ 0)
    (hχ : Z.CompactEigen (fun x ↦ d.angularTrace 0 (C.lie x.val)) z) :
    (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs
      (Q.stage.induced d.inductionDegree U).coaction := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  obtain ⟨a,ha,hs⟩ := Q.inflated_height Z U hZ hU
  refine Q.stage.isolated_occurrence (Q.stage.coinduction.obj U) d.inductionDegree τ ?_
    (Q.angular_cochain hc hd Z U hZ hU hz hχ a.tangent ha)
  intro i hi
  let E := ⋀[ℂ]^i Q.stage.compactDirections
  letI := Q.stage.exteriorCompact i
  letI := corestrictRationalComodule Q.restriction.toCoalgHom τ.action
  obtain ⟨u,hu,h₀,_⟩ := Q.exterior_grade i a.tangent ha
  obtain ⟨v,hv,_⟩ := Q.restricted_grade hc hd a.tangent ha
  have hu' : HighestGrade (RationalComodule.lieAction (B := B) E a.tangent)
      (d.compactSum (fun i ↦ (blockHeight d i : ℂ))) u := by
    rw [Q.stage.exteriorCompact_action]
    exact hu
  exact a.zero_of_absent_grade U _ hs hu' hv
    (d.lowest_diagonal_identity hd (fun i ↦ (blockHeight d i : ℂ))) (h₀ hi)

/-- For a module on which the height acts by the specified scalar,
the angular character is necessary and sufficient for occurrence. -/
theorem induced_occurrence_iff (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.HasHeightScalar Z) :
    (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs (Q.induceBlock Z).coaction ↔
    ∃ v : Z.V, v ≠ 0 ∧ Z.CompactEigen (fun x ↦ d.angularTrace 0 (C.lie x.val)) v := by
  constructor
  · let X := Q.induceBlock Z
    exact Q.block_occurrence_angular hc hd hZ (X := X)
      ⟨X,𝟙 X,𝟙 X,fun _ _ h ↦ h,fun x ↦ ⟨x,rfl⟩⟩
  rintro ⟨v,hv,he⟩
  exact Q.normalized_occurrence hc hd Z _ hZ (Q.inflateBlock_spec Z) hv he

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
