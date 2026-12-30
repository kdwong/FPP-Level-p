import AlgebraicFPP.UnitaryAngularOccurrence
import AlgebraicFPP.UnitaryInducedMultiplicity
import AlgebraicFPP.UnitaryPrincipalAngular
import AlgebraicFPP.UnitaryPrincipalExistence

/-! The prescribed compact type in induction of a whole Levi principal series. -/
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


/-- The prescribed compact type occurs with multiplicity one, without
any assumption concerning a selected constituent. -/
theorem principal_lowest_once (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z) :
    (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce (Q.induceBlock Z).coaction := by
  letI := R.pair.finite
  have h : Representations.IsSubquotient Z Z :=
    ⟨Z,𝟙 Z,𝟙 Z,fun _ _ e ↦ e,fun x ↦ ⟨x,rfl⟩⟩
  apply Q.induced_lowest_once hc hd hZ h
  apply (Q.induced_occurrence_iff hc hd Z (Q.principal_height hd Z hZ)).mpr
  obtain ⟨v,hv,he⟩ := Q.principal_angular_line hd Z hZ
  refine ⟨v,hv,fun x hx ↦ ?_⟩
  obtain ⟨a,b,hx'⟩ := (UnitarySection.compact_iff _).mp ((Q.compact_levi x).mp hx)
  exact he x a b hx'

theorem exists_principal_with_type (hc : C.HasStandardCompactTypes) (hd : d.IsValid) :
    ∃ Z : Representations.{0} Q.leviPair, Q.IsPrincipalSeries Z ∧
      (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce (Q.induceBlock Z).coaction := by
  obtain ⟨Z,hZ⟩ := Q.exists_principal_series hd
  exact ⟨Z,hZ,Q.principal_lowest_once hc hd hZ⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
