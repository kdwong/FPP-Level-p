import SharedGK.Modules.Basic
import AlgebraicFPP.TypeACartan
import ClassicalFPP.SectionNineMatrices
import ClassicalFPP.SectionNineRealMatrices
import ClassicalFPP.SectionSixSignatureMatrices
import ClassicalFPP.SectionSixSignatureLevels
import ClassicalFPP.SectionFiveQuaternionicRealForm
import ClassicalFPP.UnitaryMatrixCoordinates
import ClassicalFPP.SectionEightRealMatrixCoordinates

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSix SectionNine
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- Matrix descriptions of the real forms with simple complexification.
The two linear cases use a basis of paired axes. In the real linear
case of degree two one uses the split symplectic description. -/
inductive MatrixAlternatives (P : CartanPair A g) : Prop where
  | compact (h : P.theta = LieEquiv.refl)
  | symplectic {m : ℕ} (e : g ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin (m+1)) ℝ)
  | symplecticSignature {p q : ℕ} (hn : 0 < p+q)
      (e : g ≃ₗ⁅ℝ⁆ SectionFive.quaternionicSymplecticRealLie
        (signaturePlaneSign (Fin p) (Fin q)))
  | orthogonal {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
      (order : ε ≤ δ) (hδ : δ ≤ 1)
      (e : g ≃ₗ⁅ℝ⁆ SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))
  | orthogonalStar {n : ℕ} [Nontrivial (Fin n)] (M : SectionEight.RealMatrixCoordinates P n)
  | unitarySignature {p q : ℕ} [NeZero (p+q)]
      (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin (p+q)))
      (ht : ∀ X, M.φ (complexificationLieEquiv P.theta X) =
        unitarySignatureMatrix p q * M.φ X * unitarySignatureMatrix p q)
      (hr : ∀ X, M.φ (complexificationConjugation g X) =
        -(unitarySignatureMatrix p q * (M.φ X)ᴴ * unitarySignatureMatrix p q))
  | realLinear {m : ℕ} {odd : Bool} (hn : 2 ≤ m+1 ∨ odd = true)
      (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)))
      (ht : ∀ X i j, M.φ (complexificationLieEquiv P.theta X) i j =
        -M.φ X (TypeBD.opposite j) (TypeBD.opposite i))
      (hr : ∀ X, complexificationLieEquiv P.theta X = X →
        M.φ (complexificationConjugation g X) = -(M.φ X)ᴴ)
  | quaternionicLinear {n : ℕ} [NeZero n]
      (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin n ⊕ Fin n))
      (ht : ∀ X i j, M.φ (complexificationLieEquiv P.theta X) i j =
        -(TypeC.sign i * TypeC.sign j * M.φ X (SectionEight.opposite j) (SectionEight.opposite i)))
      (hr : ∀ X, complexificationLieEquiv P.theta X = X →
        M.φ (complexificationConjugation g X) = -(M.φ X)ᴴ)

end ClassicalFPP.ABPTV
