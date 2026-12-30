import AlgebraicFPP.UnitaryLowestGrade
import AlgebraicFPP.CompactRestrictionAction
import AlgebraicFPP.UnitaryInductionStage

/-! The compact highest line restricted to the unitary Levi. -/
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


/-- The highest vector of the prescribed compact type, viewed
under the compact restriction to the inducing Levi. -/
theorem restricted_grade (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (H : AlgebraicGroupLieAlgebra ℂ B)
    (hH : C.lie (Q.ambientPair.inclusion H) = heightMatrix d) :
    let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
    letI := corestrictRationalComodule Q.restriction.toCoalgHom τ.action
    let ρ := RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ)
    ∃ v, HighestGrade (ρ H)
      (∑ i, d.lowestWeight.matrixEntry i * (blockHeight d i : ℂ)) v ∧
      ∀ T (b : (I) → ℂ), C.lie (Q.ambientPair.inclusion T) = diagonal b →
        ρ T v = (∑ i, d.lowestWeight.matrixEntry i * b i) • v := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  letI := τ.action
  let R₀ := Q.compactRestriction
  letI := corestrictRationalComodule R₀.coordinate.toCoalgHom τ.action
  have hm (T : AlgebraicGroupLieAlgebra ℂ B) :
      C.compactMatrixMap (R₀.tangent T) = C.lie (Q.ambientPair.inclusion T) :=
    congrArg C.lie (DFunLike.congr_fun R₀.inclusion_eq T).symm
  obtain ⟨v,_,hv,hw⟩ := C.lowest_grade hc d hd (R₀.tangent H) ((hm H).trans hH)
  refine ⟨v,?_,?_⟩
  · rw [R₀.restricted_action τ.action H]
    exact hv
  intro T b ht
  rw [R₀.restricted_action τ.action T]
  exact hw _ _ ((hm T).trans ht)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
