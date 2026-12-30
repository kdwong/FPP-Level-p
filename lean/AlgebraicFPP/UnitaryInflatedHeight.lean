import AlgebraicFPP.UnitaryHeightScalar
import AlgebraicFPP.UnitaryRelativeData
import AlgebraicFPP.UnitaryShiftIdentity
import AlgebraicFPP.UnitaryRadicalDiagonal

/-! The height of the normalized parabolic coefficient. -/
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


/-- The parabolic projection commutes with the compact inclusion. -/
theorem projection_tangent (T : AlgebraicGroupLieAlgebra ℂ B) :
    Q.projection (Q.parabolicPair.inclusion T) = Q.leviPair.inclusion T :=
  DFunLike.congr_fun Q.projection_compact T

theorem tangent_radical_trace (T : AlgebraicGroupLieAlgebra ℂ B)
    (b : (I) → ℂ) (h : C.lie (Q.ambientPair.inclusion T) = diagonal b) :
    LinearMap.trace ℂ Q.radical (Q.radicalAction (Q.parabolicPair.inclusion T)) =
      d.radicalSum b :=
  Q.radical_diagonal_trace _ b
    ((congrArg C.lie (DFunLike.congr_fun Q.parabolic_inclusion.1 T)).trans h)

/-- The scalar of the normalized inflation is the angular
weight plus the trace on the full nilradical. -/
theorem inflated_height (Z : Representations.{0} Q.leviPair)
    (U : Representations.{0} Q.parabolicPair) (hz : Q.HasHeightScalar Z)
    (hu : Q.IsNormalizedInflation Z U) :
    ∃ a : Q.stage.NegativeGrading,
      C.lie (Q.ambientPair.inclusion a.tangent) = heightMatrix d ∧
      ∀ v, U.action a.grading v = (d.angularTrace 0 (heightMatrix d) +
        d.radicalSum (fun i ↦ (blockHeight d i : ℂ))) • v := by
  let b := fun i ↦ (blockHeight d i : ℂ)
  obtain ⟨H,hH⟩ := Q.block_diagonal b
  let z := Q.parabolicPair.inclusion H
  have he : Q.ambientPair.inclusion H = z.val :=
    (DFunLike.congr_fun Q.parabolic_inclusion.1 H).symm
  have hp (x : g) :
      x ∈ Q.stage.parabolic ↔ ∀ i j, blockHeight d i < blockHeight d j → C.lie x i j = 0 := by
    simp only [height_le]
    exact Q.parabolic_entries x
  let a := Q.stage.matrixGrading C.lie (blockHeight d) hp z
    ((congrArg C.lie he.symm).trans hH) H he
  refine ⟨a,hH,?_⟩
  obtain ⟨e,h,_⟩ := hu
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  change U.action (Q.parabolicPair.inclusion H) (e w) = _
  rw [h,Q.projection_tangent,Q.tangent_radical_trace H b hH,hz H hH,
    map_add,map_smul,map_smul,add_smul]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
