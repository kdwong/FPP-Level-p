import ClassicalFPP.SectionSixOriginalLeviRepresentation

/-! Agreement of the full original Levi product coordinates with its prescribed unitary embeddings. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem centralizerReindexEquiv_symm_val
    {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (e : J ≃ L) (D T : Matrix J J ℝ)
    (Y : orthogonalMatrixCentralizer (Matrix.reindexAlgEquiv ℝ ℝ e D)
      (Matrix.reindexAlgEquiv ℝ ℝ e T)) :
    ((orthogonalCentralizerReindexEquiv e D T).symm Y).val =
      (Matrix.reindexAlgEquiv ℝ ℝ e).symm Y.val := by
  apply (Matrix.reindexAlgEquiv ℝ ℝ e).injective
  change ((orthogonalCentralizerReindexEquiv e D T)
    ((orthogonalCentralizerReindexEquiv e D T).symm Y)).val = _
  rw [LieEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

private def reindexedCentralizerEquivAtForms
    {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (e : J ≃ L) (D T : Matrix J J ℝ) (D' T' : Matrix L L ℝ)
    (hD : Matrix.reindexAlgEquiv ℝ ℝ e D = D') (hT : Matrix.reindexAlgEquiv ℝ ℝ e T = T') :
    orthogonalMatrixCentralizer D T ≃ₗ⁅ℝ⁆ orthogonalMatrixCentralizer D' T' := by
  have r := orthogonalCentralizerReindexEquiv e D T
  rw [hD, hT] at r
  exact r

private theorem reindexedCentralizerEquivAtForms_symm_val
    {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (e : J ≃ L) (D T : Matrix J J ℝ) (D' T' : Matrix L L ℝ)
    (hD : Matrix.reindexAlgEquiv ℝ ℝ e D = D') (hT : Matrix.reindexAlgEquiv ℝ ℝ e T = T')
    (Y : orthogonalMatrixCentralizer D' T') :
    ((reindexedCentralizerEquivAtForms e D T D' T' hD hT).symm Y).val =
      (Matrix.reindexAlgEquiv ℝ ℝ e).symm Y.val := by
  subst D'
  subst T'
  exact centralizerReindexEquiv_symm_val e D T Y

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

theorem signatureCentralizerLieEquiv_positive (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (X : SignaturePositiveUnitaryLie I K a b) :
    signatureCentralizerLieEquiv E I F K a b ha hb (0, X) =
      signatureUnitaryCentralizerElement E I F K a b ha hb X := by
  let : DecidableEq (RotationNormalIndex (E ⊕ F) (Sum.elim a b)) := instDecidableEqSum
  let e := signatureLevelIndexEquiv E I F K a b ha hb
  have hd : Matrix.reindexAlgEquiv ℝ ℝ e.symm (realOrthogonalSignatureMatrix E I F K) =
      fullRotationForm
        (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I K))
        (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K)) :=
    signature_form_level_coordinates E I F K a b ha hb
  have ht : Matrix.reindexAlgEquiv ℝ ℝ e.symm (signatureRotationMatrix E I F K a b) =
      fullRotationOperator (Z := RotationZeroSpaceIndex (E ⊕ F) (Sum.elim a b))
        (I := RotationLevelIndex (Sum.elim a b))
        (fun v : RotationPositiveLevel (Sum.elim a b) ↦ v.val) :=
    signature_rotation_level_coordinates E I F K a b ha hb
  have h := reindexedCentralizerEquivAtForms_symm_val e.symm
    (realOrthogonalSignatureMatrix E I F K) (signatureRotationMatrix E I F K a b) _ _ hd ht
  apply Subtype.ext
  rw [signatureUnitaryCentralizerElement_matrix]
  have hx := h (orthogonalAllBlocksLieEquiv _ _
    (fun v : RotationPositiveLevel (Sum.elim a b) ↦ v.val)
    Subtype.val_injective (rotationPositiveLevel_pos (Sum.elim a b)) (0, X))
  exact hx

variable {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (a : I → ℝ) (b : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
  (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
    Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)

local notation "L" => (ℂ ⊗[ℝ] SignatureResidualRealLie I K E F a b) × SignaturePositiveMatrixLie I K a b
local notation "e" => signatureOriginalLeviProductEquiv I K E F Q a b ha hb hgrading

local instance originalLeviFactorCoordinatesRealLieAlgebra : LieAlgebra ℝ Q.l :=
  originalLeviRealLieAlgebra E I F K Q

theorem signatureOriginalLeviProductEquiv_real
    (R : SignatureResidualRealLie I K E F a b) (X : SignaturePositiveUnitaryLie I K a b) :
    e ((1 : ℂ) ⊗ₜ[ℝ] R, fun v ↦ (X v).val) =
      signatureCentralizerOriginalLeviRealHom E I F K Q a b hgrading
        (signatureCentralizerLieEquiv E I F K a b ha hb (R, X)) := by
  have hp : (signatureUnitaryProductComplexificationEquiv I K a b).symm (fun v ↦ (X v).val) =
      (1 : ℂ) ⊗ₜ[ℝ] X := by
    apply (LieEquiv.symm_apply_eq (signatureUnitaryProductComplexificationEquiv I K a b)).mpr
    simpa only [one_smul] using
      (signatureUnitaryProductComplexificationEquiv_tmul I K a b 1 X).symm
  change signatureOriginalLeviComplexificationEquiv E I F K Q a b hgrading
    (complexificationLieEquiv (signatureCentralizerLieEquiv E I F K a b ha hb)
      ((productComplexificationLieEquiv (SignatureResidualRealLie I K E F a b)
        (SignaturePositiveUnitaryLie I K a b)).symm
          ((1 : ℂ) ⊗ₜ[ℝ] R,
            (signatureUnitaryProductComplexificationEquiv I K a b).symm (fun v ↦ (X v).val)))) = _
  rw [hp]
  have hprod : (productComplexificationLieEquiv (SignatureResidualRealLie I K E F a b)
      (SignaturePositiveUnitaryLie I K a b)).symm ((1 : ℂ) ⊗ₜ[ℝ] R, (1 : ℂ) ⊗ₜ[ℝ] X) =
        (1 : ℂ) ⊗ₜ[ℝ] (R, X) := by
    exact (LieEquiv.symm_apply_eq (productComplexificationLieEquiv (SignatureResidualRealLie I K E F a b)
      (SignaturePositiveUnitaryLie I K a b))).mpr rfl
  rw [hprod, complexificationLieEquiv_tmul]
  change complexScalarExtensionLieHom
    (signatureCentralizerOriginalLeviRealHom E I F K Q a b hgrading)
      ((1 : ℂ) ⊗ₜ[ℝ] signatureCentralizerLieEquiv E I F K a b ha hb (R, X)) = _
  rw [complexScalarExtensionLieHom_tmul, one_smul]

theorem signatureOriginalLeviProductEquiv_positive_real (X : SignaturePositiveUnitaryLie I K a b) :
    e (0, fun v ↦ (X v).val) = signatureUnitaryOriginalLeviElement E I F K Q a b ha hb hgrading X := by
  have h := signatureOriginalLeviProductEquiv_real E I F K Q a b ha hb hgrading 0 X
  rw [TensorProduct.tmul_zero, signatureCentralizerLieEquiv_positive] at h
  exact h

theorem signatureOriginalLeviProductEquiv_unitary
    (v : RotationPositiveLevel (Sum.elim a b))
    (T : Matrix (RotationLevelIndex (Sum.elim a b) v) (RotationLevelIndex (Sum.elim a b) v) ℂ) :
    e (0, Pi.single v T) = signatureUnitaryFactorOriginalLeviHom E I F K Q a b ha hb hgrading v T := by
  have hr (X : unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) :
      e (0, Pi.single v X.val) = signatureUnitaryFactorOriginalLeviHom E I F K Q a b ha hb hgrading v X.val := by
    have h := signatureOriginalLeviProductEquiv_positive_real E I F K Q a b ha hb hgrading
      (Pi.single v X)
    have hs : (fun w ↦ ((Pi.single v X : SignaturePositiveUnitaryLie I K a b) w).val) =
        (Pi.single v X.val : SignaturePositiveMatrixLie I K a b) := by
      funext w
      by_cases hw : v = w
      · subst w; simp
      · simp [hw]
    rw [hs] at h
    exact h.trans (signatureUnitaryFactorOriginalLeviHom_real E I F K Q a b ha hb hgrading v X).symm
  obtain ⟨z, rfl⟩ := (signatureUnitaryLevelComplexificationEquiv I K a b v).surjective T
  simp only [LieEquiv.coe_toLieHom]
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, Pi.single_zero]
    exact (e).map_zero
  | add z w hz hw =>
    have hs : ((0, Pi.single v (signatureUnitaryLevelComplexificationEquiv I K a b v (z + w))) : L) =
        (0, Pi.single v (signatureUnitaryLevelComplexificationEquiv I K a b v z)) +
          (0, Pi.single v (signatureUnitaryLevelComplexificationEquiv I K a b v w)) := by
      simp only [map_add, Pi.single_add]; rfl
    rw [hs, map_add, map_add, map_add, hz, hw]
  | tmul c X =>
    rw [signatureUnitaryLevelComplexificationEquiv_tmul]
    have hs : ((0, Pi.single v (c • X.val)) : L) = c • ((0, Pi.single v X.val) : L) := by
      rw [Pi.single_smul]; rfl
    rw [hs, map_smul, map_smul, hr]

theorem signatureUnitaryFactorOriginalLeviHom_injective (v : RotationPositiveLevel (Sum.elim a b)) :
    Function.Injective (signatureUnitaryFactorOriginalLeviHom E I F K Q a b ha hb hgrading v) := by
  intro T S h
  have hp : e (0, Pi.single v T) = e (0, Pi.single v S) := by
    rw [signatureOriginalLeviProductEquiv_unitary, signatureOriginalLeviProductEquiv_unitary, h]
  have hv := congrArg (fun x : L ↦ x.2 v) ((e).injective hp)
  simpa only [Pi.single_eq_same] using hv

theorem signatureOriginalLeviProductModule_unitary_action (Z : Representations.{u} Q.leviPair)
    (v : RotationPositiveLevel (Sum.elim a b))
    (T : Matrix (RotationLevelIndex (Sum.elim a b) v) (RotationLevelIndex (Sum.elim a b) v) ℂ)
    (z : Z.V) :
    (signatureOriginalLeviProductModule E I F K Q a b ha hb hgrading Z).action (0, Pi.single v T) z =
      signatureOriginalUnitaryFactorAction E I F K Q a b ha hb hgrading v Z T z := by
  rw [signatureOriginalLeviProductModule_action, signatureOriginalLeviProductEquiv_unitary]
  rfl

theorem signatureUnitaryFactorOriginalLeviHom_commute
    (v w : RotationPositiveLevel (Sum.elim a b)) (hvw : v ≠ w)
    (T : Matrix (RotationLevelIndex (Sum.elim a b) v) (RotationLevelIndex (Sum.elim a b) v) ℂ)
    (S : Matrix (RotationLevelIndex (Sum.elim a b) w) (RotationLevelIndex (Sum.elim a b) w) ℂ) :
    ⁅signatureUnitaryFactorOriginalLeviHom E I F K Q a b ha hb hgrading v T,
      signatureUnitaryFactorOriginalLeviHom E I F K Q a b ha hb hgrading w S⁆ = 0 := by
  have hL : ⁅((0, Pi.single v T) : L), ((0, Pi.single w S) : L)⁆ = 0 := by
    apply Prod.ext
    · exact lie_self _
    · funext u
      change ⁅(Pi.single v T : SignaturePositiveMatrixLie I K a b) u,
        (Pi.single w S : SignaturePositiveMatrixLie I K a b) u⁆ = 0
      by_cases hvu : v = u
      · subst u
        simp [Ne.symm hvw]
      · simp [hvu]
  calc
    _ = ⁅e (0, Pi.single v T), e (0, Pi.single w S)⁆ := by
      rw [signatureOriginalLeviProductEquiv_unitary, signatureOriginalLeviProductEquiv_unitary]
    _ = e ⁅((0, Pi.single v T) : L), ((0, Pi.single w S) : L)⁆ := ((e).map_lie _ _).symm
    _ = 0 := by rw [hL, map_zero]

end ClassicalFPP.SectionSix
