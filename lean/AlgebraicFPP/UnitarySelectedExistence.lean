import AlgebraicFPP.UnitaryInducedSelection
import AlgebraicFPP.UnitaryPrincipalOccurrence
import AlgebraicFPP.UnitaryInducedAdmissible
import AlgebraicFPP.UnitarySelectionUnique
import AlgebraicFPP.CompactSubquotientMultiplicity
import AlgebraicFPP.CompactMultiplicityOccurrence
import AlgebraicFPP.Symplectic.CompactSubquotient
import AlgebraicFPP.HCObject

/-! Existence and uniqueness of the simple constituent carrying the prescribed compact type. -/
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

open Langlands.HarishChandra

/-- Selection from a fixed principal series, with admissibility
inherited from the induced representation. -/
theorem principal_selected (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z) :
    ∃ X : HC.{0} R.pair, Simple X ∧
      Representations.IsSubquotient (ABPTV.inCoordinates R X) (Q.induceBlock Z) ∧
      (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce
        (ABPTV.inCoordinates R X).coaction := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  have hm := Q.principal_lowest_once hc hd hZ
  obtain ⟨Y,hy,hs,ho⟩ := Representations.simple_subquotient_of_occurs
    (Q.induceBlock Z) R.separates τ hm.occurs
  have ha := Representations.harishChandra_of_simple_subquotient hy hs
    (Q.principal_induced_admissible hd Z hZ)
  let X : HC.{0} R.pair := ⟨Y,Y.isHC_iff.mpr ha⟩
  refine ⟨X,(ABPTV.inCoordinates_simple R X).mpr hy,hs,?_⟩
  have hs' : GK.IsSubquotient Y (Q.induceBlock Z) := by
    obtain ⟨S,i,q,hi,hq⟩ := hs
    exact ⟨S,i,q,mono_of_injective i hi,epi_of_surjective q hq⟩
  exact hm.of_subquotient R.linearReductivity hs' ho

include Q in
/-- Among all the block inductions for the datum, there is a unique
simple constituent up to isomorphism containing the prescribed type.
The compact type occurs once in this constituent. -/
theorem exists_selected_once (hc : C.HasStandardCompactTypes) (hd : d.IsValid) :
    ∃ X : HC.{0} R.pair, Simple X ∧
      C.InInducedSeries d (ABPTV.inCoordinates R X) ∧
      (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce
        (ABPTV.inCoordinates R X).coaction ∧
      ∀ Y : Representations.{0} P, Y.IsIrreducible → C.InInducedSeries d Y →
        (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs Y.coaction →
          Nonempty (ABPTV.inCoordinates R X ≅ Y) := by
  obtain ⟨Z,hZ⟩ := Q.exists_principal_series hd
  obtain ⟨X,hx,hs,hm⟩ := Q.principal_selected hc hd Z hZ
  have hX : C.InInducedSeries d (ABPTV.inCoordinates R X) :=
    ⟨B,D,_,_,_,_,Q,Q.selects_iff_induced.mpr ⟨Z,hZ,hs⟩⟩
  refine ⟨X,hx,hX,hm,?_⟩
  intro Y hy hY ho
  exact hX.unique_of_occurs hY hc hd ((ABPTV.inCoordinates_simple R X).mp hx) hy hm.occurs ho

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
