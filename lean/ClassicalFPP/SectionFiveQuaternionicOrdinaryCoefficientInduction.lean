import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFullCoefficientCoordinates
import ClassicalFPP.OrdinaryInductionCoefficientTwist

/-! The actual standard module is normalized induction of the full Levi coefficient. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

private theorem pairCharacter_eq {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates B g} (χ ψ : PairCharacter P)
    (hv : χ.value = ψ.value) (hd : χ.differential = ψ.differential) : χ = ψ := by
  cases χ
  cases ψ
  cases hv
  cases hd
  rfl

private theorem finiteSum_pullback
    {B g l J : Type*} [CommRing B] [HopfAlgebra ℂ B] [Fintype J]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : PairCoordinates B g} {Q : PairCoordinates B l}
    (χ : J → PairCharacter Q) (hχ : ∀ j, ((χ j).value : B) = 1)
    (p : g →ₗ⁅ℂ⁆ l) (hp : p.comp P.inclusion = Q.inclusion)
    (ha : (p.toLinearMap.rTensor B).comp P.adjoint.coact = Q.adjoint.coact.comp p.toLinearMap) :
    PairCharacter.finiteTrivialSum (fun j ↦ (χ j).pullbackAlong p hp ha) hχ =
      (PairCharacter.finiteTrivialSum χ hχ).pullbackAlong p hp ha := by
  apply pairCharacter_eq
  · rfl
  · apply LieHom.ext
    intro Y
    change (∑ j, (χ j).differential.toLinearMap.comp p.toLinearMap) Y =
      (∑ j, (χ j).differential.toLinearMap) (p Y)
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro j _
    rfl

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The prescribed parabolic parameter is exactly the pullback of the
full actual Levi character, with the compensating degree in every line. -/
theorem quaternionicResidualOrdinaryStandardParameters_eq_levi_pullback
    (lam : Weight s) (x : Fin s → ℝ) :
    quaternionicResidualOrdinaryStandardParameters s m lam x =
      (quaternionicResidualOrdinaryLeviParameters s m lam x).pullbackAlong
        (N).parabolicData.projection (N).parabolicData.projection_inclusion
          (N).parabolicData.projection_adjoint := by
  exact finiteSum_pullback
    (fun i ↦ quaternionicResidualOrdinaryLineParameter s m i (x i - (lam i : ℝ) / 2))
    (fun _ ↦ rfl) (N).parabolicData.projection (N).parabolicData.projection_inclusion
      (N).parabolicData.projection_adjoint

/-- The previously constructed actual standard module is normalized
ordinary induction of the full actual Levi coefficient. The isomorphism
quotes the character-twist identity for the existing induction functor. -/
def quaternionicResidualOrdinaryStandardModule_coefficientIso
    (lam : Weight s) (x : Fin s → ℝ) :
    quaternionicResidualOrdinaryStandardModule s m lam x ≅
      ((N).functor (P).preservesBracket).obj
        (quaternionicResidualOrdinaryNormalizedCoefficient s m lam x) := by
  change (((N).parameterFunctor (quaternionicResidualOrdinaryStandardParameters s m lam x)
    (P).preservesBracket).obj (Z lam)) ≅ _
  rw [quaternionicResidualOrdinaryStandardParameters_eq_levi_pullback s m lam x]
  exact (N).parameterInductionTwistIso (P).preservesBracket
    (quaternionicResidualOrdinaryLeviParameters s m lam x) (Z lam)

end ClassicalFPP.SectionFive
