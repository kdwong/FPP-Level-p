import AlgebraicFPP.UnitaryHeightScalar

/-! Inheritance of the central block scalar by subquotients. -/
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


variable {Q} {Y Z : Representations.{0} Q.leviPair}

/-- The central scalar passes to all submodules. -/
theorem HasHeightScalar.submodule (h : Q.HasHeightScalar Z)
    (i : Y ⟶ Z) (hi : Function.Injective (linearMap i)) : Q.HasHeightScalar Y := by
  intro T ht v
  apply hi
  have e : linearMap i (Y.action (Q.leviPair.inclusion T) v) =
      Z.action (Q.leviPair.inclusion T) (linearMap i v) :=
    (morphism_intertwines i).1 (Q.leviPair.inclusion T) v
  rw [e,h T ht,map_smul]

/-- The central scalar passes to all quotients. -/
theorem HasHeightScalar.quotient (h : Q.HasHeightScalar Z)
    (q : Z ⟶ Y) (hq : Function.Surjective (linearMap q)) : Q.HasHeightScalar Y := by
  intro T ht v
  obtain ⟨w,rfl⟩ := hq v
  have e : linearMap q (Z.action (Q.leviPair.inclusion T) w) =
      Y.action (Q.leviPair.inclusion T) (linearMap q w) :=
    (morphism_intertwines q).1 (Q.leviPair.inclusion T) w
  rw [← e,h T ht,map_smul]

theorem HasHeightScalar.subquotient (h : Q.HasHeightScalar Z)
    (hs : Representations.IsSubquotient Y Z) : Q.HasHeightScalar Y := by
  obtain ⟨_,i,q,hi,hq⟩ := hs
  exact (h.submodule i hi).quotient q hq

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
