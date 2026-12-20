import ClassicalFPP.SectionFourPairDeterminantCharacter
import ClassicalFPP.PairTrivialCoefficients

/-! Characters of order two have zero infinitesimal differential. -/

noncomputable section
open HopfAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]

theorem tangentFunctional_square_one (c : GroupLike ℂ B) (hc : (c : B) ^ 2 = 1)
    (D : AlgebraicGroupLieAlgebra ℂ B) : tangentFunctional B D (c : B) = 0 := by
  have h := tangentFunctional_groupLike_pow c D 2
  have hzero := tangentFunctional_groupLike_pow c D 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at hzero
  rw [hc, hzero] at h
  norm_num at h
  exact h

/-- A compact character of order two extends to the pair with zero Lie action. -/
def squareOnePairCharacter (P : AlgebraicPair B g) (c : GroupLike ℂ B)
    (hc : (c : B) ^ 2 = 1) : PairCharacter P where
  value := c
  differential := 0
  adjoint := by
    intro x
    change (0 : g →ₗ[ℂ] ℂ).rTensor B (P.adjoint.coact x) = (0 : ℂ) ⊗ₜ[ℂ] (1 : B)
    rw [LinearMap.rTensor_zero, LinearMap.zero_apply, TensorProduct.zero_tmul]
  tangent := by intro D; exact (tangentFunctional_square_one c hc D).symm

/-- The actual one-dimensional representation of the algebraic pair. -/
abbrev squareOnePairModule (P : AlgebraicPair B g) (c : GroupLike ℂ B)
    (hc : (c : B) ^ 2 = 1) : PairModule.{0} P :=
  pairCharacterTwist (squareOnePairCharacter P c hc)
    (PairModule.trivialCoefficients P (ModuleCat.of ℂ ℂ))

theorem squareOnePairModule_coact (P : AlgebraicPair B g) (c : GroupLike ℂ B)
    (hc : (c : B) ^ 2 = 1) (z : ℂ) :
    (squareOnePairModule P c hc).coact z = z ⊗ₜ[ℂ] (c : B) := by
  change z ⊗ₜ[ℂ] ((1 : B) * (c : B)) = _
  rw [one_mul]

theorem squareOnePairModule_action (P : AlgebraicPair B g) (c : GroupLike ℂ B)
    (hc : (c : B) ^ 2 = 1) (x : g) (z : ℂ) :
    (squareOnePairModule P c hc).action x z = 0 := by
  change (pairCharacterTwist (squareOnePairCharacter P c hc)
    (PairModule.trivialCoefficients P (ModuleCat.of ℂ ℂ))).action x z = 0
  rw [pairCharacterTwist_action]
  change (0 : ℂ) + (0 : ℂ) • z = 0
  simp

theorem squareOnePairModule_irreducible (P : AlgebraicPair B g) (c : GroupLike ℂ B)
    (hc : (c : B) ^ 2 = 1) : (squareOnePairModule P c hc).IsIrreducible := by
  letI := (squareOnePairModule P c hc).coaction
  letI : Nontrivial (squareOnePairModule P c hc).V := by change Nontrivial ℂ; infer_instance
  letI : IsSimpleModule ℂ (squareOnePairModule P c hc).V := by
    change IsSimpleModule ℂ ℂ
    infer_instance
  refine ⟨inferInstance, ?_⟩
  intro S _
  rcases eq_bot_or_eq_top S.toSubmodule with h | h
  · left
    ext z
    change z ∈ S.toSubmodule ↔ z = 0
    rw [h]
    rfl
  · right
    ext z
    change z ∈ S.toSubmodule ↔ True
    rw [h]
    rfl

end ClassicalFPP.SectionFour
