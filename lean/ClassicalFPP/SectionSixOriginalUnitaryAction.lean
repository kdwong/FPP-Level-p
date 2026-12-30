import ClassicalFPP.SectionSixUnitaryComplexification
import ClassicalFPP.SectionSixOriginalUnitarySplitLevi

/-! The actual original Levi action restricted to each full complex unitary factor. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

def complexScalarExtensionLieHom {U W : Type u} [LieRing U] [LieAlgebra ℝ U]
    [LieRing W] [LieAlgebra ℂ W] [LieAlgebra ℝ W] [IsScalarTower ℝ ℂ W]
    (f : U →ₗ⁅ℝ⁆ W) : (ℂ ⊗[ℝ] U) →ₗ⁅ℂ⁆ W where
  toLinearMap := TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (U →ₗ[ℝ] W)).flip f.toLinearMap)
  map_lie' {x y} := by
    let F : (ℂ ⊗[ℝ] U) →ₗ[ℂ] W := TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.lsmul ℂ (U →ₗ[ℝ] W)).flip f.toLinearMap)
    have hF (c : ℂ) (X : U) : F (c ⊗ₜ[ℝ] X) = c • f X := by simp [F]
    change F ⁅x, y⁆ = ⁅F x, F y⁆
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a X =>
      induction y using TensorProduct.induction_on with
      | zero => rw [lie_zero (a ⊗ₜ[ℝ] X), map_zero, lie_zero]
      | tmul b Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, hF, hF, hF,
          f.map_lie, smul_lie, lie_smul, smul_smul]
      | add y z hy hz => rw [lie_add (a ⊗ₜ[ℝ] X) y z, map_add, map_add, lie_add, hy, hz]
    | add x z hx hz => rw [add_lie, map_add, map_add, add_lie, hx, hz]

theorem complexScalarExtensionLieHom_tmul {U W : Type u} [LieRing U] [LieAlgebra ℝ U]
    [LieRing W] [LieAlgebra ℂ W] [LieAlgebra ℝ W] [IsScalarTower ℝ ℂ W]
    (f : U →ₗ⁅ℝ⁆ W) (c : ℂ) (X : U) :
    complexScalarExtensionLieHom f (c ⊗ₜ[ℝ] X) = c • f X := by
  change TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (U →ₗ[ℝ] W)).flip f.toLinearMap) (c ⊗ₜ[ℝ] X) = c • f X
  simp

variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

abbrev SignaturePositiveUnitaryLie (a : I → ℝ) (b : K → ℝ) :=
  ∀ v : RotationPositiveLevel (Sum.elim a b),
    unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)

def signatureUnitaryCentralizerLieHom (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) :
    SignaturePositiveUnitaryLie I K a b →ₗ⁅ℝ⁆
      orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
        (signatureRotationMatrix E I F K a b) := by
  letI : DecidableEq (RotationNormalIndex (E ⊕ F) (Sum.elim a b)) := instDecidableEqSum
  let e := signatureLevelIndexEquiv E I F K a b ha hb
  let f := orthogonalAllBlocksLieEquiv
    (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I K))
    (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K))
    (fun v : RotationPositiveLevel (Sum.elim a b) ↦ v.val) Subtype.val_injective
    (rotationPositiveLevel_pos (Sum.elim a b))
  let j := LieHom.inr ℝ
    (skewAdjointMatricesLieSubalgebra
      (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I K)))
    (SignaturePositiveUnitaryLie I K a b)
  let raw := (Matrix.reindexAlgEquiv ℝ ℝ e).toLieEquiv.toLieHom.comp
    ((orthogonalMatrixCentralizer _ _).incl.comp (f.toLieHom.comp j))
  refine {
    toLinearMap := raw.toLinearMap.codRestrict
      (orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
        (signatureRotationMatrix E I F K a b)).toSubmodule (fun X ↦ ?_)
    map_lie' := ?_ }
  · exact (signatureUnitaryCentralizerElement E I F K a b ha hb X).property
  · intro X Y
    apply Subtype.ext
    exact raw.map_lie X Y

theorem signatureUnitaryCentralizerLieHom_apply (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) (X : SignaturePositiveUnitaryLie I K a b) :
    signatureUnitaryCentralizerLieHom E I F K a b ha hb X =
      signatureUnitaryCentralizerElement E I F K a b ha hb X := rfl

def signatureUnitaryFactorSingle (a : I → ℝ) (b : K → ℝ)
    (v : RotationPositiveLevel (Sum.elim a b)) :
    unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v) →ₗ⁅ℝ⁆
      SignaturePositiveUnitaryLie I K a b where
  toFun X := Pi.single (M := fun w : RotationPositiveLevel (Sum.elim a b) ↦
    unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) w)) v X
  map_add' X Y := by
    funext w
    by_cases h : v = w
    · subst w; simp
    · simp [Pi.single_apply, h]
  map_smul' c X := by
    funext w
    by_cases h : v = w
    · subst w; simp
    · simp [Pi.single_apply, h]
  map_lie' {X Y} := by
    funext w
    change _ = ⁅(Pi.single v X : SignaturePositiveUnitaryLie I K a b) w,
      (Pi.single v Y : SignaturePositiveUnitaryLie I K a b) w⁆
    by_cases h : v = w
    · subst w; simp
    · simp [Pi.single_apply, h]

variable {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local instance originalLeviRealLieAlgebra : LieAlgebra ℝ Q.l where
  lie_smul c X Y := by
    apply Subtype.ext
    exact lie_smul c (X : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)
      (Y : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)

def signatureCentralizerOriginalLeviRealHom (a : I → ℝ) (b : K → ℝ)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b) :
    orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
      (signatureRotationMatrix E I F K a b) →ₗ⁅ℝ⁆ Q.l where
  toFun := signatureCentralizerOriginalLeviElement E I F K Q a b hgrading
  map_add' X Y := by
    apply Subtype.ext
    change (1 : ℂ) ⊗ₜ[ℝ] (signatureCentralizerRealElement E I F K a b X +
      signatureCentralizerRealElement E I F K a b Y) = _
    rw [TensorProduct.tmul_add]
    rfl
  map_smul' c X := by
    apply Subtype.ext
    change (1 : ℂ) ⊗ₜ[ℝ] (c • signatureCentralizerRealElement E I F K a b X) =
      c • ((1 : ℂ) ⊗ₜ[ℝ] signatureCentralizerRealElement E I F K a b X)
    simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  map_lie' {X Y} := by
    apply Subtype.ext
    change (1 : ℂ) ⊗ₜ[ℝ] ⁅signatureCentralizerRealElement E I F K a b X,
      signatureCentralizerRealElement E I F K a b Y⁆ =
      ⁅(1 : ℂ) ⊗ₜ[ℝ] signatureCentralizerRealElement E I F K a b X,
        (1 : ℂ) ⊗ₜ[ℝ] signatureCentralizerRealElement E I F K a b Y⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

def signatureUnitaryFactorRealLeviHom (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (v : RotationPositiveLevel (Sum.elim a b)) :
    unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v) →ₗ⁅ℝ⁆ Q.l :=
  (signatureCentralizerOriginalLeviRealHom E I F K Q a b hgrading).comp
    ((signatureUnitaryCentralizerLieHom E I F K a b ha hb).comp
      (signatureUnitaryFactorSingle I K a b v))

def signatureUnitaryFactorOriginalLeviHom (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (v : RotationPositiveLevel (Sum.elim a b)) :
    Matrix (RotationLevelIndex (Sum.elim a b) v) (RotationLevelIndex (Sum.elim a b) v) ℂ →ₗ⁅ℂ⁆ Q.l :=
  (complexScalarExtensionLieHom
    (signatureUnitaryFactorRealLeviHom E I F K Q a b ha hb hgrading v)).comp
      (signatureUnitaryLevelComplexificationEquiv I K a b v).symm.toLieHom

theorem signatureUnitaryFactorOriginalLeviHom_real (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (v : RotationPositiveLevel (Sum.elim a b))
    (X : unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) :
    signatureUnitaryFactorOriginalLeviHom E I F K Q a b ha hb hgrading v X.val =
      signatureUnitaryOriginalLeviElement E I F K Q a b ha hb hgrading (Pi.single v X) := by
  have hinv : (signatureUnitaryLevelComplexificationEquiv I K a b v).symm X.val =
      (1 : ℂ) ⊗ₜ[ℝ] X := by
    have he : signatureUnitaryLevelComplexificationEquiv I K a b v ((1 : ℂ) ⊗ₜ[ℝ] X) = X.val := by
      rw [signatureUnitaryLevelComplexificationEquiv_tmul, one_smul]
    rw [← he]
    exact (signatureUnitaryLevelComplexificationEquiv I K a b v).symm_apply_apply _
  change complexScalarExtensionLieHom _
    ((signatureUnitaryLevelComplexificationEquiv I K a b v).symm X.val) = _
  rw [hinv, complexScalarExtensionLieHom_tmul, one_smul]
  change signatureCentralizerOriginalLeviElement E I F K Q a b hgrading
    (signatureUnitaryCentralizerLieHom E I F K a b ha hb (Pi.single v X)) = _
  rw [signatureUnitaryCentralizerLieHom_apply]
  rfl

def signatureOriginalUnitaryFactorAction (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (v : RotationPositiveLevel (Sum.elim a b)) (Z : Representations Q.leviPair) :
    Matrix (RotationLevelIndex (Sum.elim a b) v) (RotationLevelIndex (Sum.elim a b) v) ℂ →ₗ⁅ℂ⁆
      Module.End ℂ Z.V :=
  Z.action.comp (signatureUnitaryFactorOriginalLeviHom E I F K Q a b ha hb hgrading v)

theorem signatureOriginalUnitaryFactorAction_real (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (v : RotationPositiveLevel (Sum.elim a b)) (Z : Representations Q.leviPair)
    (X : unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) :
    signatureOriginalUnitaryFactorAction E I F K Q a b ha hb hgrading v Z X.val =
      Z.action (signatureUnitaryOriginalLeviElement E I F K Q a b ha hb hgrading (Pi.single v X)) := by
  change Z.action (signatureUnitaryFactorOriginalLeviHom E I F K Q a b ha hb hgrading v X.val) = _
  rw [signatureUnitaryFactorOriginalLeviHom_real]

end ClassicalFPP.SectionSix
