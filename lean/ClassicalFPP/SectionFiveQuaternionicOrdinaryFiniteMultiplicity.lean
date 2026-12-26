import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule
import ClassicalFPP.OrdinaryCompactMultiplicityFinite
import ClassicalFPP.RationalComoduleHomModule

/-! Finite compact multiplicities in the actual normalized quaternionic standard module. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option cleanup.letToHave false
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
  quaternionicResidualOrdinarySymmetricCoefficient
  OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  OrdinaryInduction.NormalizedData.parameterEvaluationCompactHom
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- Every finite rational compact coefficient has finite multiplicity
in the actual normalized standard module, for every parameter and every rank. -/
theorem quaternionicResidualOrdinaryStandardModule_compactHom_finite
    (lam : Fin s → ℕ) (x : Fin s → ℝ)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (c : TauCeti.Comodule ℂ A V) :
    let S := quaternionicResidualOrdinaryStandardModule s m lam x
    Module.Finite ℂ (RationalComodule.homModule («A» := A) (V := V) (W := S.V) c S.coaction) := by
  intro S
  let Z := quaternionicResidualOrdinarySymmetricCoefficient s m lam
  let χ := quaternionicResidualOrdinaryStandardParameters s m lam x
  letI : Module.Finite ℂ Z.V :=
    quaternionicResidualOrdinarySymmetricCoefficient_finite s m lam
  have hinj := (quaternionicResidualOrdinaryParameterEvaluation_bijective s m d χ Z c).1
  letI := c
  letI := S.coaction
  change Module.Finite ℂ (TauCeti.Comodule.Hom ℂ A V S.V)
  exact (N).parameterEvaluation_compactHom_finite (P).preservesBracket χ Z c hinj

end ClassicalFPP.SectionFive
