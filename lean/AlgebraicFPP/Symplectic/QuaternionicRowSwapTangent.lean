import AlgebraicFPP.Symplectic.QuaternionicRowSwapLie
import AlgebraicFPP.Symplectic.CompactSwapCoordinates
import ClassicalFPP.SectionFiveQuaternionicCompactInclusion

/-! The compact block inclusions in the transposed signature. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour ClassicalFPP.SectionTen
open scoped TensorProduct Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.RowSwap

attribute [local instance 100] LieRing.ofAssociativeRing
variable (p q : ℕ)
local notation "I[" p "," q "]" => Fin p ⊕ Fin q
local notation "Idx[" p "," q "]" => (I[p,q]) ⊕ (I[p,q])
local notation "ε[" p "," q "]" => signaturePlaneSign (Fin p) (Fin q)
local notation "E[" p "," q "]" => quaternionicSymplecticComplexification (ε[p,q])
  (signaturePlaneSign_square _ _)
local notation "g[" p "," q "]" => quaternionicSymplecticRealLie (ε[p,q])
local notation "G[" p "," q "]" => ℂ ⊗[ℝ] g[p,q]
local notation "e" => Equiv.sumComm (Fin q) (Fin p)
local notation "σ" => symplecticCoordinateReindex (S := ℂ) (e)

open WithConv RationalComodule
local notation "B[" p "]" => quaternionicCompactCoordinateAlgebra p
local notation "A[" p "," q "]" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "C[" p "," q "]" => quaternionicCompactBlockCoordinates (Fin p) (Fin q)
local notation "Φ" => coordinateSwap (B[p]) (B[q])


theorem blocks (X : Matrix (I[p,p]) (I[p,p]) ℂ) (Y : Matrix (I[q,q]) (I[q,q]) ℂ) :
    (σ) ((C[q,p]).symm (Matrix.fromBlocks Y 0 0 X)) =
      (C[p,q]).symm (Matrix.fromBlocks X 0 0 Y) := by
  ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

theorem tangent (D : AlgebraicGroupLieAlgebra ℂ (A[q,p])) :
    lie p q (quaternionicCompactOriginalTangentInclusion q p D) =
      quaternionicCompactOriginalTangentInclusion p q (coordinateTangentMap (Φ).toBialgHom D) := by
  let T := coordinateTangentMap (Φ).toBialgHom D
  have hl : (quaternionicCompactProductDefiningLieEquiv p q T).1 =
      (quaternionicCompactProductDefiningLieEquiv q p D).2 :=
    congrArg (quaternionicCompactDefiningLieEquiv p)
      (coordinateSwap_tangent_left (B[p]) (B[q]) D)
  have hr : (quaternionicCompactProductDefiningLieEquiv p q T).2 =
      (quaternionicCompactProductDefiningLieEquiv q p D).1 :=
    congrArg (quaternionicCompactDefiningLieEquiv q)
      (coordinateSwap_tangent_right (B[p]) (B[q]) D)
  apply (E[p,q]).injective
  apply Subtype.ext
  change ((E[p,q]) (lie p q (quaternionicCompactOriginalTangentInclusion q p D))).val =
    ((E[p,q]) (quaternionicCompactOriginalTangentInclusion p q T)).val
  refine (matrix p q _).trans ?_
  refine (congrArg (σ) (quaternionicCompactOriginalTangentInclusion_matrix q p D)).trans ?_
  refine (blocks p q (quaternionicCompactProductDefiningLieEquiv q p D).2.val
    (quaternionicCompactProductDefiningLieEquiv q p D).1.val).trans ?_
  refine Eq.trans ?_ (quaternionicCompactOriginalTangentInclusion_matrix p q T).symm
  have h₁ := congrArg Subtype.val hl
  have h₂ := congrArg Subtype.val hr
  exact (congrArg₂ (fun (X : Matrix (I[p,p]) (I[p,p]) ℂ)
    (Y : Matrix (I[q,q]) (I[q,q]) ℂ) ↦
      (C[p,q]).symm (Matrix.fromBlocks X 0 0 Y)) h₁ h₂).symm

end ClassicalFPP.SectionFive.RowSwap
