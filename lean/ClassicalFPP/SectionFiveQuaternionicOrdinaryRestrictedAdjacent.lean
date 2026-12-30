import ClassicalFPP.SectionFiveQuaternionicOrdinarySplitFibre

/-! The split scalar after restriction to a parabolic subalgebra. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 370000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "χ" lam:max x:max => quaternionicResidualOrdinaryStandardParameters s m lam x

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ g := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- Restrict the normalized action along any parabolic homomorphism
which identifies the real split element with the difference of two
successive diagonal elements. -/
theorem quaternionicResidualOrdinaryNormalizedFibre_restricted_adjacent
    {u : Type} [LieRing u] [LieAlgebra ℂ u]
    (ι : u →ₗ⁅ℂ⁆ (N).parabolicData.parabolic) (Y : u)
    (lam : Weight s) (x : Fin s → ℝ) (i j : Fin s) (hij : j.val = i.val + 1)
    (z : (Z lam).V)
    (h : ι Y = quaternionicResidualOrdinarySplitParabolicElement s m
      (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))) :
    ((pairCharacterTwist (χ lam x) ((N).inflationFunctor.obj (Z lam))).action.comp ι)
      Y z = (2 * ((x j : ℂ) - (x i : ℂ) + 2)) • z := by
  let π := (pairCharacterTwist (χ lam x) ((N).inflationFunctor.obj (Z lam))).action
  exact (congrArg (fun X ↦ π X z) h).trans
    (quaternionicResidualOrdinaryNormalizedFibre_adjacent_split s m lam x i j hij z)

end ClassicalFPP.SectionFive
