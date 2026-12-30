import AlgebraicFPP.UnitaryBlockOccurrence
import AlgebraicFPP.UnitaryPrincipalEigenMultiplicity
import AlgebraicFPP.UnitaryHeightSubquotient
import AlgebraicFPP.SimpleCompactNormalization

/-! Multiplicity one for the lowest type in a unitary block series. -/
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


/-- Inducing from any subquotient of the Levi principal series,
occurrence of the prescribed type implies multiplicity one. -/
theorem induced_lowest_once (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    {J : Representations.{0} Q.leviPair} (hJ : Representations.IsSubquotient J Z)
    (ho : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).Occurs (Q.induceBlock J).coaction) :
    (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce (Q.induceBlock J).coaction := by
  letI := R.pair.finite
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  let Y := Q.induceBlock J
  letI := τ.action
  letI := Y.coaction
  let L := TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) Y.V
  letI : AddCommGroup L := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨a,ha⟩ := ho
  have ha' : a ≠ 0 := by
    intro e
    subst a
    exact ha rfl
  obtain ⟨f,hf,_,hw⟩ := Q.angular_embedding hc hd J _
    ((Q.principal_height hd Z hZ).subquotient hJ) (Q.inflateBlock_spec J) d.inductionDegree
  have hn : f a ≠ 0 := fun h ↦ ha' (hf (h.trans (map_zero _).symm))
  apply (finrank_eq_one_iff_of_nonzero' a ha').mpr
  intro b
  obtain ⟨z,hz⟩ := hJ.eigen_proportional Q.leviPairPresentation.linearReductivity
    (fun x ↦ d.angularTrace 0 (C.lie x.val)) (Q.principal_eigen_proportional hd hZ)
    (f a) (f b) hn (hw a) (hw b)
  exact ⟨z,hf ((map_smul f z a).trans hz.symm)⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
