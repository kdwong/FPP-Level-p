import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignatureAction
import AlgebraicFPP.CartanInclusionReal

/-! Conjugation in the defining real coordinates of an orthogonal signature. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSix OrthogonalReflection
open scoped ComplexConjugate
variable {E I F H : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    [Fintype F] [DecidableEq F] [Fintype H] [DecidableEq H]
local notation "d" => signatureMatrices E I F H
local notation "g" => SignatureRealLieAlgebra E I F H
local notation "Idx" => OrthogonalCompactIndex E I F H

theorem signature_real_lie (X : ℂ ⊗[ℝ] g) (i j : Idx) :
    (d) (realLieConjugation (g) X) i j = conj ((d) X i j) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Matrix.add_apply,hx,hy]
  | tmul z x =>
    change (d) (conj z ⊗ₜ[ℝ] x) i j = _
    simp [signatureMatrices_tmul]

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F H)]
    [IsSemisimple ℝ (SignatureRealLieAlgebra E I F H)]
    [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F H)]
    (P : CartanPair A (SignatureRealLieAlgebra E I F H))

theorem signature_real_tangent (hP : P.AdjointDefinedOverReal)
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (i j : Idx) :
    (d) (P.inclusion ((CoordinateConjugation.complexification A).tangent D)) i j =
      conj ((d) (P.inclusion D) i j) := by
  rw [←ABPTV.InvariantDifferentials.inclusion_real P hP,signature_real_lie]

#print axioms signature_real_tangent
end ClassicalFPP.OrdinaryGrading
