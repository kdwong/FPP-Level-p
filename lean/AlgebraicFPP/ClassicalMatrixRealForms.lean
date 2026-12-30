import SharedGK.Modules.Basic
import AlgebraicFPP.RealFormAlternatives
import AlgebraicFPP.RealTracelessCoordinates
import AlgebraicFPP.RealSkewCoordinates
import AlgebraicFPP.MatrixInvolutions
import AlgebraicFPP.HermitianConjugationMatrix
import AlgebraicFPP.SkewConjugationMatrix

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Complexification

open SectionSix SectionNine

/-- The matrix alternatives in the classification of simple real
Lie algebras with simple classical complexification. The compact
case is expressed by negative definiteness of the Killing form.
For the other forms, the data describe isomorphisms over the real numbers
or the defining real equations in a faithful matrix representation. There is no compact group
or choice of Cartan involution in these data. -/
inductive RealMatrixForm (g : Type) [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] [IsSemisimple ℝ g] : Prop where
  | compact (h : IsCartanInvolution (LieEquiv.refl : g ≃ₗ⁅ℝ⁆ g))
  | symplectic {m : ℕ} (e : g ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin (m+1)) ℝ)
  | symplecticSignature {p q : ℕ} (hn : 0 < p+q)
      (e : g ≃ₗ⁅ℝ⁆ SectionFive.quaternionicSymplecticRealLie
        (signaturePlaneSign (Fin p) (Fin q)))
  | orthogonal {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
      (order : ε ≤ δ) (hδ : δ ≤ 1)
      (e : g ≃ₗ⁅ℝ⁆ SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))
  | orthogonalStar {n : ℕ} [Nontrivial (Fin n)]
      (f : g →ₗ⁅ℝ⁆ Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
      (hf : IsFixedMatrixLie (skewAdjointMatricesLieSubalgebra
        (orthogonalPairingMatrix SectionEight.opposite)) (skewConj SectionEight.side) f)
  | unitarySignature {p q : ℕ} [NeZero (p+q)]
      (f : g →ₗ⁅ℝ⁆ UnitaryMatrixLie p q)
      (hf : IsFixedSpecialLinear (hermitianConj (unitarySignatureMatrix p q)) f)
  | realLinear {m : ℕ} {odd : Bool} (hn : 2 ≤ m+1 ∨ odd = true)
      (f : g →ₗ⁅ℝ⁆ Matrix (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1))
        (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)) ℂ)
      (hf : IsFixedSpecialLinear (pairedConj TypeBD.opposite (fun _ ↦ 1)) f)
  | quaternionicLinear {n : ℕ} [NeZero n]
      (f : g →ₗ⁅ℝ⁆ Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
      (hf : IsFixedSpecialLinear (pairedConj SectionEight.opposite TypeC.sign) f)

/-- The external classification is needed only for the underlying
real Lie algebra with simple complexification. -/
def ClassicalLieClassification : Prop :=
  ∀ {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSimple ℝ g],
    IsSimple ℂ (ℂ ⊗[ℝ] g) →
    ∀ (l : Type) [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l] [IsSimple ℂ l],
      ClassicalRootSystem l → ((ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ l) → RealMatrixForm g

end Complexification
end ClassicalFPP.ABPTV
