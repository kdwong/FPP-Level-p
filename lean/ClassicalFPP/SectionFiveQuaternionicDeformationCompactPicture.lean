import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule
import ClassicalFPP.OrdinaryCompactFixedFibre

/-! The fixed compact representation of the original quaternionic standard family. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 75000
set_option maxRecDepth 768
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinaryNormalizedData quaternionicResidualOrdinarySymmetricCoefficient
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d

private local instance : AddCommMonoid (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommMonoid
private local instance : AddCommGroup (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommGroup
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification (L := quaternionicSymplecticRealLie ε)
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance sourceCoordinateCommRing : CommRing A := inferInstance
private local instance sourceCoordinateAlgebra : Algebra ℂ A := inferInstance
private local instance sourceCoordinateModule : Module ℂ A := Algebra.toModule
private local instance sourceCoordinateHopf : HopfAlgebra ℂ A := inferInstance

/-- The Section 4 fixed-fibre argument identifies the original compact
representations at every two real parameter vectors and preserves their
actual evaluations in the inducing coefficient. -/
theorem quaternionicResidualOrdinaryStandardModule_exists_compactEquiv
    (lam : Fin s → ℕ) (x y : Fin s → ℝ) :
    let S := ((N).parameterFunctor
      (quaternionicResidualOrdinaryStandardParameters s m lam x) (P).preservesBracket).obj
        (quaternionicResidualOrdinarySymmetricCoefficient s m lam)
    let T := ((N).parameterFunctor
      (quaternionicResidualOrdinaryStandardParameters s m lam y) (P).preservesBracket).obj
        (quaternionicResidualOrdinarySymmetricCoefficient s m lam)
    let Z := quaternionicResidualOrdinarySymmetricCoefficient s m lam
    letI := S.coaction
    letI := T.coaction
    ∃ j : Hom ℂ A S.V T.V, Function.Bijective j ∧
      ∀ u, (N).parameterEvaluation (P).preservesBracket
        (quaternionicResidualOrdinaryStandardParameters s m lam y) Z (j u) =
        (N).parameterEvaluation (P).preservesBracket
          (quaternionicResidualOrdinaryStandardParameters s m lam x) Z u := by
  exact (N).exists_parameterCompactEquiv_of_fixed_fibre (P).preservesBracket
    (quaternionicResidualOrdinaryStandardParameters s m lam x)
    (quaternionicResidualOrdinarySymmetricCoefficient s m lam)
    (quaternionicResidualOrdinaryStandardParameters s m lam y)
    (quaternionicResidualOrdinaryStandardParameters_value s m lam x)
    (quaternionicResidualOrdinaryStandardParameters_value s m lam y)
    (fun _ _ _ c ↦ quaternionicResidualOrdinaryParameterEvaluation_bijective s m d
      (quaternionicResidualOrdinaryStandardParameters s m lam x)
      (quaternionicResidualOrdinarySymmetricCoefficient s m lam) c)
    (fun _ _ _ c ↦ quaternionicResidualOrdinaryParameterEvaluation_bijective s m d
      (quaternionicResidualOrdinaryStandardParameters s m lam y)
      (quaternionicResidualOrdinarySymmetricCoefficient s m lam) c)

end ClassicalFPP.SectionFive
