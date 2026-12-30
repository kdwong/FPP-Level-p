import AlgebraicFPP.UnitaryExteriorGrade
import AlgebraicFPP.UnitaryRestrictedGrade
import AlgebraicFPP.HighestGradeLine

/-! Nonvanishing of the two maximal lines in the prescribed degree. -/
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

open UnitarySection

/-- The identity with the maximal exterior weight forces the chosen
line to be nonzero in the middle compact degree. -/
theorem exterior_top_ne_zero (H : AlgebraicGroupLieAlgebra ℂ B)
    (hH : C.lie (Q.ambientPair.inclusion H) = heightMatrix d)
    {u : ⋀[ℂ]^d.inductionDegree Q.stage.compactDirections}
    (hu : HighestGrade
      (LieCochain.exteriorAction (Q.stage.compactGrade H) d.inductionDegree)
      (d.compactSum (fun i ↦ (blockHeight d i : ℂ))) u) : u ≠ 0 := by
  let e := (Fintype.equivFin d.CompactSlot).symm
  let c := Q.compactSlotBasis e
  let S := d.positiveSlots e
  let a := fun i ↦ (blockHeight d i : ℂ)
  let w := fun j ↦ a (e j).val.1 - a (e j).val.2
  have he := HighestGrade.wedge_eigen (Q.stage.compactGrade H) c w
    (Q.compactSlotBasis_eigen e H a hH) S d.inductionDegree
  rw [← d.positiveSlots_trace e a] at hu
  obtain ⟨z,hz⟩ := hu.proportional he
  intro h
  have hcard : S.card = d.inductionDegree := d.positiveSlots_card e
  rw [h,smul_zero,HighestGrade.wedge,dif_pos hcard] at hz
  exact (c.exteriorPower d.inductionDegree).ne_zero ⟨S,hcard⟩ hz.symm

/-- The restricted grade contains the original highest weight
vector and hence cannot have a zero maximal generator. -/
theorem compact_top_ne_zero (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (H : AlgebraicGroupLieAlgebra ℂ B)
    (hH : C.lie (Q.ambientPair.inclusion H) = heightMatrix d) :
    let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
    letI := corestrictRationalComodule Q.restriction.toCoalgHom τ.action
    ∀ v, HighestGrade (RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ) H)
      (∑ i, d.lowestWeight.matrixEntry i * (blockHeight d i : ℂ)) v → v ≠ 0 := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  letI := τ.action
  let r := Q.compactRestriction
  letI := corestrictRationalComodule r.coordinate.toCoalgHom τ.action
  have hm : C.compactMatrixMap (r.tangent H) = C.lie (Q.ambientPair.inclusion H) :=
    congrArg C.lie (DFunLike.congr_fun r.inclusion_eq H).symm
  obtain ⟨w,hw,he,_⟩ := C.lowest_grade hc d hd (r.tangent H) (hm.trans hH)
  intro _ v hv h
  have he' : RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ) H w =
      (∑ i, d.lowestWeight.matrixEntry i * (blockHeight d i : ℂ)) • w := by
    rw [r.restricted_action τ.action H]
    exact he.1
  obtain ⟨z,hz⟩ := hv.proportional he'
  exact hw (hz.symm.trans (by rw [h,smul_zero]))

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
