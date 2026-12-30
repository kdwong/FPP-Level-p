import AlgebraicFPP.UnitaryInducedMultiplicity
import ClassicalFPP.CompactMultiplicityOneSubquotients

/-! Uniqueness of the selected simple constituent of a fixed block induction. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q


/-- Any two simple subquotients of the same induced representation
containing the prescribed compact type are isomorphic. -/
theorem induced_lowest_unique (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    {J : Representations.{0} Q.leviPair} (hJ : Representations.IsSubquotient J Z)
    {X Y : Representations.{0} P} (hx : X.IsIrreducible) (hy : Y.IsIrreducible)
    (hX : Representations.IsSubquotient X (Q.induceBlock J))
    (hY : Representations.IsSubquotient Y (Q.induceBlock J))
    (ho : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs X.coaction)
    (ho' : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs Y.coaction) :
    Nonempty (X ≅ Y) := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  have h : Langlands.HarishChandra.GK.IsSubquotient X (Q.induceBlock J) := by
    obtain ⟨N,i,q,hi,hq⟩ := hX
    exact ⟨N,i,q,mono_of_injective i hi,epi_of_surjective q hq⟩
  have hm := Q.induced_lowest_once hc hd hZ hJ
    (ABPTV.occurs_of_gk_subquotient R R.linearReductivity h τ ho)
  exact nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    R.separates R.linearReductivity hx hy hX hY τ.action τ.simple.2 ho ho' hm

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
