import AlgebraicFPP.UnitarySimpleInducingMember
import AlgebraicFPP.UnitaryIdentifiedInduction
import AlgebraicFPP.UnitaryInducedUnique
import ClassicalFPP.SectionFourActualUnitaryWitness

/-! Uniqueness in the unitary block series independently of all realizations. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}

/-- Two simple constituents attached to the same block datum and
containing the prescribed compact type are isomorphic. The two sets of
coordinates, split frames and realizations of induction may differ. -/
theorem InInducedSeries.unique_of_occurs (hX : C.InInducedSeries d X)
    {Y : Representations.{0} P} (hY : C.InInducedSeries d Y)
    (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (hx : X.IsIrreducible) (hy : Y.IsIrreducible)
    (ho : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs X.coaction)
    (ho' : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs Y.coaction) :
    Nonempty (X ≅ Y) := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := hX
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  obtain ⟨B',D',hB',hD',hBH',hDH',Q',hQ'⟩ := hY
  letI := hB'
  letI := hD'
  letI := hBH'
  letI := hDH'
  obtain ⟨J,hJ,ha,hχ,hs,Z,hZ,hj⟩ := Q.simple_inducing_member hc hd hx hQ ho
  obtain ⟨W,hW,hb,hψ,ht,_⟩ := Q'.simple_inducing_member hc hd hy hQ' ho'
  have ht' := Q'.identified_induction Q hW hJ hb ha hψ hχ ht
  exact Q.induced_lowest_unique hc hd hZ hj hx hy hs ht' ho ho'

/-- Selection by the lowest compact type under the standard block
realization, with no hypothesis on the tempered commutant. -/
theorem selected_of_standard (std : C.IsStandard) (hd : d.IsValid)
    (hx : X.IsIrreducible) (hX : C.InInducedSeries d X)
    (hl : F.IsLowestOnModule X d.lowestWeight) :
    Nonempty (F.representation d ≅ X) := by
  have hs : C.InInducedSeries d (F.representation d) := (std.2.2 d hd).2.2
  obtain ⟨_,ho,_⟩ := (std.2.2 d hd).1
  obtain ⟨_,ho',_⟩ := hl
  exact hs.unique_of_occurs hX std.1 hd (F.irreducible d hd) hx ho ho'

end UnitaryMatrixCoordinates

end ClassicalFPP
