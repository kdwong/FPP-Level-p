import ClassicalFPP.SectionFiveQuaternionicOrdinaryFactorDifferential

/-! The entire original coefficient carries the previously proved independent tensor action. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

private theorem characterTwist_coordinates
    {B g W₀ : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W₀] [Module ℂ W₀]
    {P : PairCoordinates B g} (Z : GKModule P) (C : Z.V →ₗ[ℂ] W₀)
    (χ : PairCharacter P) (X : g) (v : Z.V) :
    C ((pairCharacterTwist χ Z).action X v) = C (Z.action X v) + χ.differential X • C v := by
  rw [pairCharacterTwist_action, map_add, map_smul]

namespace SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (lam : Weight s)
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "C" => quaternionicResidualOrdinaryFullCoefficientCoordinates s m lam
local notation "a" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "W" => ⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)

/-- On the entire actual coefficient, a lifted line operator is the
corresponding factor of the old independent tensor representation. -/
theorem quaternionicOrdinaryCoefficientCoordinates_lineLift
    (i : Fin s) (X : a) (v : (Z).V) :
    (C) ((Z).action
      (quaternionicOrdinaryLineLift s m i (quaternionicCompactLineDefiningMatrix X)) v) =
        quaternionicSymmetricTensorFactorLieAction lam i X ((C) v) := by
  classical
  rw [quaternionicResidualOrdinarySymmetricCoefficientCoordinates_action]
  have he : piTensorProductDifferential
      (fun j ↦ quaternionicResidualOrdinaryRawLineDifferential s m j (lam j))
      (quaternionicOrdinaryLineLift s m i (quaternionicCompactLineDefiningMatrix X)) =
        quaternionicSymmetricTensorFactorLieAction lam i X := by
    apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ)
      (s := fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)))
    intro z
    rw [piTensorProductDifferential_tprod, quaternionicSymmetricTensorFactorLieAction_tprod]
    rw [Finset.sum_eq_single i]
    · rw [quaternionicOrdinaryLineLift_rawLineDifferential, if_pos rfl]
    · intro j _ hji
      rw [quaternionicOrdinaryLineLift_rawLineDifferential, if_neg hji]
      exact (PiTensorProduct.tprod ℂ).map_update_zero z j
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  exact LinearMap.congr_fun he ((C) v)

attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficient
  quaternionicResidualOrdinaryFullCoefficientCoordinates

/-- For the normalized coefficient the same independent factor action
differs only by its prescribed scalar character. -/
theorem quaternionicOrdinaryNormalizedCoefficientCoordinates_lineLift
    (x : Fin s → ℝ) (i : Fin s) (X : a) (v : (Z).V) :
    let Y := quaternionicOrdinaryLineLift s m i (quaternionicCompactLineDefiningMatrix X)
    (C) ((quaternionicResidualOrdinaryNormalizedCoefficient s m lam x).action Y v) =
      quaternionicSymmetricTensorFactorLieAction lam i X ((C) v) +
        (quaternionicResidualOrdinaryLeviParameters s m lam x).differential Y • (C) v := by
  intro Y
  have he : (C) ((quaternionicResidualOrdinaryNormalizedCoefficient s m lam x).action Y v) =
      (C) ((Z).action Y v) +
        (quaternionicResidualOrdinaryLeviParameters s m lam x).differential Y • (C) v :=
    characterTwist_coordinates (W₀ := W) Z (C).toLinearMap
      (quaternionicResidualOrdinaryLeviParameters s m lam x) Y v
  exact he.trans
      (congrArg (fun w : W ↦ w +
        (quaternionicResidualOrdinaryLeviParameters s m lam x).differential Y • (C) v)
          (quaternionicOrdinaryCoefficientCoordinates_lineLift s m lam i X v))

end SectionFive
end ClassicalFPP
