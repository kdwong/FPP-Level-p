import ClassicalFPP.SectionSixOriginalLeviComplexification
import ClassicalFPP.ProductLieComparison
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Product coordinates on the entire original complex Levi algebra. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable (I K : Type u) [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

abbrev SignaturePositiveMatrixLie (a : I → ℝ) (b : K → ℝ) :=
  ∀ v : RotationPositiveLevel (Sum.elim a b),
    Matrix (RotationLevelIndex (Sum.elim a b) v) (RotationLevelIndex (Sum.elim a b) v) ℂ

private def signatureUnitaryProductComplexificationLinear (a : I → ℝ) (b : K → ℝ) :
    (ℂ ⊗[ℝ] SignaturePositiveUnitaryLie I K a b) ≃ₗ[ℂ] SignaturePositiveMatrixLie I K a b :=
  (TensorProduct.piRight ℝ ℂ ℂ
    (fun v : RotationPositiveLevel (Sum.elim a b) ↦
      unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v))).trans
    (LinearEquiv.piCongrRight (fun v ↦ (signatureUnitaryLevelComplexificationEquiv I K a b v).toLinearEquiv))

private theorem signatureUnitaryProductComplexificationLinear_tmul
    (a : I → ℝ) (b : K → ℝ) (c : ℂ) (X : SignaturePositiveUnitaryLie I K a b) :
    signatureUnitaryProductComplexificationLinear I K a b (c ⊗ₜ[ℝ] X) =
      fun v ↦ c • (X v).val := by
  funext v
  exact signatureUnitaryLevelComplexificationEquiv_tmul I K a b v c (X v)

def signatureUnitaryProductComplexificationEquiv (a : I → ℝ) (b : K → ℝ) :
    (ℂ ⊗[ℝ] SignaturePositiveUnitaryLie I K a b) ≃ₗ⁅ℂ⁆ SignaturePositiveMatrixLie I K a b where
  __ := signatureUnitaryProductComplexificationLinear I K a b
  map_lie' {z w} := by
    let e := signatureUnitaryProductComplexificationLinear I K a b
    have ht := signatureUnitaryProductComplexificationLinear_tmul I K a b
    change e ⁅z, w⁆ = ⁅e z, e w⁆
    induction z using TensorProduct.induction_on with
    | zero => simp only [lie_zero, zero_lie, map_zero]
    | add z s hz hs => simp only [add_lie, map_add, hz, hs]
    | tmul c X =>
      induction w using TensorProduct.induction_on with
      | zero => rw [lie_zero (c ⊗ₜ[ℝ] X), map_zero, lie_zero]
      | add w t hw ht' =>
        rw [lie_add (c ⊗ₜ[ℝ] X) w t, map_add, map_add, lie_add, hw, ht']
      | tmul d Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul]
        change signatureUnitaryProductComplexificationLinear I K a b
          ((c * d) ⊗ₜ[ℝ] ⁅X, Y⁆) = ⁅e (c ⊗ₜ[ℝ] X), e (d ⊗ₜ[ℝ] Y)⁆
        rw [ht, show e = signatureUnitaryProductComplexificationLinear I K a b from rfl, ht, ht]
        funext v
        change (c * d) • ⁅(X v).val, (Y v).val⁆ = ⁅c • (X v).val, d • (Y v).val⁆
        rw [smul_lie, lie_smul, smul_smul]

theorem signatureUnitaryProductComplexificationEquiv_tmul
    (a : I → ℝ) (b : K → ℝ) (c : ℂ) (X : SignaturePositiveUnitaryLie I K a b) :
    signatureUnitaryProductComplexificationEquiv I K a b (c ⊗ₜ[ℝ] X) = fun v ↦ c • (X v).val :=
  signatureUnitaryProductComplexificationLinear_tmul I K a b c X

variable (E F : Type u) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

abbrev SignatureResidualRealLie (a : I → ℝ) (b : K → ℝ) :=
  skewAdjointMatricesLieSubalgebra
    (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I K))

private def signatureLeviFactorComplexification (a : I → ℝ) (b : K → ℝ) :
    ((ℂ ⊗[ℝ] SignatureResidualRealLie I K E F a b) ×
      (ℂ ⊗[ℝ] SignaturePositiveUnitaryLie I K a b)) ≃ₗ⁅ℂ⁆
    ((ℂ ⊗[ℝ] SignatureResidualRealLie I K E F a b) × SignaturePositiveMatrixLie I K a b) where
  __ := (LinearEquiv.refl ℂ (ℂ ⊗[ℝ] SignatureResidualRealLie I K E F a b)).prodCongr
    (signatureUnitaryProductComplexificationEquiv I K a b).toLinearEquiv
  map_lie' {x y} := Prod.ext rfl ((signatureUnitaryProductComplexificationEquiv I K a b).map_lie x.2 y.2)

variable {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} (Q : ProperThetaStableParabolic P B)

/-- The complete original Levi has the residual orthogonal factor and
exactly one full matrix factor for each actual positive grading level. -/
def signatureOriginalLeviProductEquiv (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b) :
    ((ℂ ⊗[ℝ] SignatureResidualRealLie I K E F a b) × SignaturePositiveMatrixLie I K a b) ≃ₗ⁅ℂ⁆ Q.l :=
  ((signatureLeviFactorComplexification I K E F a b).symm.trans
    (productComplexificationLieEquiv (SignatureResidualRealLie I K E F a b)
      (SignaturePositiveUnitaryLie I K a b)).symm).trans
    ((complexificationLieEquiv (signatureCentralizerLieEquiv E I F K a b ha hb)).trans
      (signatureOriginalLeviComplexificationEquiv E I F K Q a b hgrading))

end ClassicalFPP.SectionSix
