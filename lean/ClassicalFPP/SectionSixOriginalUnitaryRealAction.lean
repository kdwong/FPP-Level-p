import ClassicalFPP.SectionSixOriginalUnitaryAction

/-! Real conjugation, Hermitian invariance and normalization for the original unitary action. -/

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
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (a : I → ℝ) (b : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
  (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
    Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
  (v : RotationPositiveLevel (Sum.elim a b))

local instance : LieAlgebra ℝ Q.l := originalLeviRealLieAlgebra E I F K Q

local notation "Dᵥ" => rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v
local notation "𝔲" => unitarySignatureLie Dᵥ
local notation "M" => Matrix (RotationLevelIndex (Sum.elim a b) v) (RotationLevelIndex (Sum.elim a b) v) ℂ
local notation "f" => signatureUnitaryFactorRealLeviHom E I F K Q a b ha hb hgrading v
local notation "j" => signatureUnitaryFactorOriginalLeviHom E I F K Q a b ha hb hgrading v

theorem signatureUnitaryScalarExtension_conjugation (z : ℂ ⊗[ℝ] 𝔲) :
    Q.leviConjugation (complexScalarExtensionLieHom f z) =
      complexScalarExtensionLieHom f (complexificationConjugation 𝔲 z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul c X =>
    have hreal : Q.leviConjugation (f X) = f X := by
      apply Subtype.ext
      let Y := signatureCentralizerRealElement E I F K a b
        (signatureUnitaryCentralizerElement E I F K a b ha hb (Pi.single v X))
      change complexificationConjugation (SignatureRealLieAlgebra E I F K)
        ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y
      rw [complexificationConjugation_tmul, map_one]
    simpa only [complexScalarExtensionLieHom_tmul, complexificationConjugation_tmul,
      Q.leviConjugation.map_smulₛₗ, hreal]

theorem signatureUnitaryFactorOriginalLeviHom_conjugation (T : M) :
    Q.leviConjugation (j T) = j (unitarySignatureConjugation Dᵥ T) := by
  let e := signatureUnitaryLevelComplexificationEquiv I K a b v
  let z := e.symm T
  have hEz : unitaryComplexificationMap Dᵥ z = T := by
    change e (e.symm T) = T
    exact e.apply_symm_apply T
  have hz : unitaryComplexificationMap Dᵥ (complexificationConjugation 𝔲 z) =
      unitarySignatureConjugation Dᵥ T := by
    rw [unitaryComplexificationMap_conjugation Dᵥ
      (rotationLevelForm_complex_square _ _ (signaturePlaneSign_square I K) _), hEz]
  have hinv : e.symm (unitarySignatureConjugation Dᵥ T) = complexificationConjugation 𝔲 z := by
    calc
      e.symm (unitarySignatureConjugation Dᵥ T) =
          e.symm (unitaryComplexificationMap Dᵥ (complexificationConjugation 𝔲 z)) :=
        congrArg e.symm hz.symm
      _ = _ := e.symm_apply_apply _
  change Q.leviConjugation (complexScalarExtensionLieHom f z) =
    complexScalarExtensionLieHom f (e.symm (unitarySignatureConjugation Dᵥ T))
  rw [signatureUnitaryScalarExtension_conjugation, hinv]

theorem signatureOriginalUnitaryFactorAction_hermitian
    (hP : P.AdjointDefinedOverReal) (Z : Representations Q.leviPair)
    (H : Z.InvariantHermitianForm (Q.leviPairConjugation hP)) (T : M) (x y : Z.V) :
    H.toForm (signatureOriginalUnitaryFactorAction E I F K Q a b ha hb hgrading v Z T x) y =
      H.toForm x (-signatureOriginalUnitaryFactorAction E I F K Q a b ha hb hgrading v Z
        (unitarySignatureConjugation Dᵥ T) y) := by
  have hc : (Q.leviPairConjugation hP).lie (j T) = j (unitarySignatureConjugation Dᵥ T) :=
    signatureUnitaryFactorOriginalLeviHom_conjugation E I F K Q a b ha hb hgrading v T
  simpa only [signatureOriginalUnitaryFactorAction, LieHom.comp_apply, hc] using
    H.lieInvariant (j T) x y

theorem signatureUnitaryFactorOriginalLeviHom_split_halfTrace
    (hθ : P.theta = signatureRealCartan E I F K) (X : 𝔲) (hX : star X.val = X.val) :
    Q.leviRhoUCharacter (j X.val) = 0 := by
  rw [signatureUnitaryFactorOriginalLeviHom_real]
  apply signature_original_halfTrace_zero_on_unitary_split E I F K Q hθ a b ha hb hgrading
  intro w
  by_cases h : v = w
  · subst w
    simpa only [Pi.single_eq_same] using hX
  · simp [Pi.single_apply, h]

end ClassicalFPP.SectionSix
