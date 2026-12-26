import ClassicalFPP.SectionSixOriginalUnitaryAction
import ClassicalFPP.ParabolicLeviReductive
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanPullback

/-! The original Levi is the complexification of the actual real rotation centralizer. -/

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

local notation "g₀" => SignatureRealLieAlgebra E I F K
abbrev SignatureRotationCentralizer (a : I → ℝ) (b : K → ℝ) :=
  orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
    (signatureRotationMatrix E I F K a b)
local notation "H" => SignatureRotationCentralizer E I F K

def signatureCentralizerRealInclusion (a : I → ℝ) (b : K → ℝ) : H a b →ₗ⁅ℝ⁆ g₀ where
  toFun := signatureCentralizerRealElement E I F K a b
  map_add' X Y := Subtype.ext rfl
  map_smul' c X := Subtype.ext rfl
  map_lie' := by intro X Y; exact Subtype.ext rfl

theorem signatureCentralizerRealInclusion_injective (a : I → ℝ) (b : K → ℝ) :
    Function.Injective (signatureCentralizerRealInclusion E I F K a b) := by
  intro X Y h
  apply Subtype.ext
  exact congrArg (fun x : g₀ ↦ x.val) h

variable {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} (Q : ProperThetaStableParabolic P B)
  (a : I → ℝ) (b : K → ℝ)
  (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
    Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)

local instance originalLeviComplexificationRealLieAlgebra : LieAlgebra ℝ Q.l :=
  originalLeviRealLieAlgebra E I F K Q

def signatureCentralizerOriginalLeviComplexification : (ℂ ⊗[ℝ] H a b) →ₗ⁅ℂ⁆ Q.l :=
  complexScalarExtensionLieHom (signatureCentralizerOriginalLeviRealHom E I F K Q a b hgrading)

theorem signatureCentralizerOriginalLeviComplexification_ambient (z : ℂ ⊗[ℝ] H a b) :
    (signatureCentralizerOriginalLeviComplexification E I F K Q a b hgrading z : ℂ ⊗[ℝ] g₀) =
      complexificationLieHom (signatureCentralizerRealInclusion E I F K a b) z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | add z w hz hw =>
    rw [map_add, map_add]
    change (signatureCentralizerOriginalLeviComplexification E I F K Q a b hgrading z : ℂ ⊗[ℝ] g₀) +
      (signatureCentralizerOriginalLeviComplexification E I F K Q a b hgrading w : ℂ ⊗[ℝ] g₀) = _
    rw [hz, hw]
  | tmul c X =>
    change (complexScalarExtensionLieHom
      (signatureCentralizerOriginalLeviRealHom E I F K Q a b hgrading) (c ⊗ₜ[ℝ] X) : ℂ ⊗[ℝ] g₀) = _
    rw [complexScalarExtensionLieHom_tmul]
    change c • ((1 : ℂ) ⊗ₜ[ℝ] signatureCentralizerRealElement E I F K a b X) =
      c ⊗ₜ[ℝ] signatureCentralizerRealElement E I F K a b X
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

include hgrading in
private theorem signatureOriginalLevi_part_commutes (p : ℂ →ₗ[ℝ] ℝ) (x : Q.l) :
    ⁅signatureRotation E I F K a b, complexificationPart p (x : ℂ ⊗[ℝ] g₀)⁆ = 0 := by
  have hx := Q.mem_levi_iff_grading_lie_eq_zero.mp x.property
  rw [hgrading] at hx
  have hscale (z : ℂ ⊗[ℝ] g₀) :
      ⁅Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b, z⁆ =
        Complex.I • ⁅(1 : ℂ) ⊗ₜ[ℝ] signatureRotation E I F K a b, z⁆ := by
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      (smul_lie Complex.I ((1 : ℂ) ⊗ₜ[ℝ] signatureRotation E I F K a b) z)
  rw [hscale] at hx
  have hz : ⁅(1 : ℂ) ⊗ₜ[ℝ] signatureRotation E I F K a b, (x : ℂ ⊗[ℝ] g₀)⁆ = 0 :=
    (smul_eq_zero.mp hx).resolve_left Complex.I_ne_zero
  have hz' : ⁅(x : ℂ ⊗[ℝ] g₀), (1 : ℂ) ⊗ₜ[ℝ] signatureRotation E I F K a b⁆ = 0 := by
    rw [← lie_skew, hz, neg_zero]
  have hp : ⁅complexificationPart p (x : ℂ ⊗[ℝ] g₀), signatureRotation E I F K a b⁆ = 0 := by
    simpa only [complexificationPart_lie_one_tmul, map_zero] using congrArg (complexificationPart p) hz'
  rw [← lie_skew, hp, neg_zero]

def signatureOriginalLeviCentralizerPart (p : ℂ →ₗ[ℝ] ℝ) (x : Q.l) : H a b :=
  ⟨(complexificationPart p (x : ℂ ⊗[ℝ] g₀)).val,
    (complexificationPart p (x : ℂ ⊗[ℝ] g₀)).property,
    congrArg Subtype.val (signatureOriginalLevi_part_commutes E I F K Q a b hgrading p x)⟩

theorem signatureCentralizerOriginalLeviComplexification_bijective :
    Function.Bijective (signatureCentralizerOriginalLeviComplexification E I F K Q a b hgrading) := by
  constructor
  · intro z w h
    apply injective_complexification_of_injective
      (signatureCentralizerRealInclusion E I F K a b).toLinearMap
      (signatureCentralizerRealInclusion_injective E I F K a b)
    change complexificationLieHom (signatureCentralizerRealInclusion E I F K a b) z =
      complexificationLieHom (signatureCentralizerRealInclusion E I F K a b) w
    rw [← signatureCentralizerOriginalLeviComplexification_ambient E I F K Q a b hgrading,
      ← signatureCentralizerOriginalLeviComplexification_ambient E I F K Q a b hgrading, h]
  · intro x
    let r := signatureOriginalLeviCentralizerPart E I F K Q a b hgrading Complex.reLm x
    let s := signatureOriginalLeviCentralizerPart E I F K Q a b hgrading Complex.imLm x
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] r + Complex.I ⊗ₜ[ℝ] s, ?_⟩
    apply Subtype.ext
    rw [signatureCentralizerOriginalLeviComplexification_ambient]
    change (signatureCentralizerRealInclusion E I F K a b).toLinearMap.baseChange ℂ
      ((1 : ℂ) ⊗ₜ[ℝ] r + Complex.I ⊗ₜ[ℝ] s) = (x : ℂ ⊗[ℝ] g₀)
    rw [map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    change (1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm (x : ℂ ⊗[ℝ] g₀) +
      Complex.I ⊗ₜ[ℝ] complexificationPart Complex.imLm (x : ℂ ⊗[ℝ] g₀) = (x : ℂ ⊗[ℝ] g₀)
    exact (complexification_eq_parts (x : ℂ ⊗[ℝ] g₀)).symm

def signatureOriginalLeviComplexificationEquiv : (ℂ ⊗[ℝ] H a b) ≃ₗ⁅ℂ⁆ Q.l :=
  LieEquiv.ofBijective (signatureCentralizerOriginalLeviComplexification E I F K Q a b hgrading)
    (signatureCentralizerOriginalLeviComplexification_bijective E I F K Q a b hgrading)

end ClassicalFPP.SectionSix
