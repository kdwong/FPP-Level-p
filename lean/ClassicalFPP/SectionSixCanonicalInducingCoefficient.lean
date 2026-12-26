import ClassicalFPP.SectionSixBorelCharacterCovariance
import ClassicalFPP.PairTrivialCoefficients

/-! Construction of the complete normalized unitary inducing
coefficient from the actual block and algebraic-pair coordinates. -/

noncomputable section
open Matrix Module ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionFour
universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : PairCoordinates (ℂ ⊗[ℝ] A₀) g} {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- The original unitary induction coordinates and valid block datum
construct the actual one-dimensional normalized coefficient. Its Lie
action and full rational compact character are conclusions. -/
theorem exists_unitary_full_inducing_coefficient (hD : AlgebraicPointsSeparate D)
    (hd : d.IsValid) : ∃ W : GKModule.{u} Q.borelPair, Q.HasInducingCharacter W := by
  obtain ⟨a, ha⟩ := exists_unitary_inducing_compact_exponents d hd Q.order
  let χ := unitaryBorelInducingPairCharacter Q hD hd a ha
  let T : GKModule.{u} Q.borelPair := GKModule.trivialCoefficients Q.borelPair
    (ModuleCat.of ℂ (ULift.{u} ℂ))
  let W := pairCharacterTwist χ T
  refine ⟨W, ?_, ?_, ⟨a, ha, ?_⟩⟩
  · change Module.finrank ℂ (ULift.{u} ℂ) = 1
    rw [finrank_ulift]
    simp
  · intro X v
    change (pairCharacterTwist χ T).action X v = _
    rw [pairCharacterTwist_action]
    change 0 + unitaryNormalizedBorelDifferential Q X • v = _
    rw [zero_add, unitaryNormalizedBorelDifferential_apply]
  · intro k v
    change atPoint k (pairCharacterTwist χ T).coaction v = _
    rw [pairCharacterTwist_atPoint]
    change k (unitaryBorelCompactCharacter Q hD a : D) • atPoint k T.coaction v = _
    rw [unitaryBorelCompactCharacter_point]
    change (∏ i, unitaryInducingCartanCoordinate Q k i ^ a i) •
      LinearMap.tensorComponent k.toLinearMap (v ⊗ₜ[ℂ] (1 : D)) = _
    rw [LinearMap.tensorComponent_tmul]
    simp only [AlgHom.toLinearMap_apply, map_one, one_smul]
    rfl

end ClassicalFPP.SectionSix
