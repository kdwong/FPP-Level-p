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
def squareOnePairCharacter (P : GKCoordinates B g) [P.Presentation] (c : GroupLike ℂ B)
    (hc : (c : B) ^ 2 = 1) : PairCharacter P where
  value := c
  differential := 0
  adjoint := by
    intro x
    change (0 : g →ₗ[ℂ] ℂ).rTensor B (P.adjoint.coact x) = (0 : ℂ) ⊗ₜ[ℂ] (1 : B)
    rw [LinearMap.rTensor_zero, LinearMap.zero_apply, TensorProduct.zero_tmul]
  tangent := by intro D; exact (tangentFunctional_square_one c hc D).symm

/-- The actual one-dimensional representation of the algebraic pair. -/
abbrev squareOneGKModule (P : GKCoordinates B g) [P.Presentation] (c : GroupLike ℂ B)
    (hc : (c : B) ^ 2 = 1) : Representations.{0} P :=
  pairCharacterTwist (squareOnePairCharacter P c hc)
    (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))

theorem squareOneGKModule_coact (P : GKCoordinates B g) [P.Presentation] (c : GroupLike ℂ B)
    (hc : (c : B) ^ 2 = 1) (z : ℂ) :
    (squareOneGKModule P c hc).coact z = z ⊗ₜ[ℂ] (c : B) := by
  let U := Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ)
  have hz : U.coact z = z ⊗ₜ[ℂ] (1 : B) := by
    unfold U Representations.trivialCoefficients Representations.coact
    rw [Representations.coaction_ofCoefficients]
    rfl
  refine (LinearMap.congr_fun (pairCharacterTwist_coact (squareOnePairCharacter P c hc) U) z).trans ?_
  change shift ℂ (c : B) (U.coact z) = _
  refine (congrArg (shift ℂ (c : B)) hz).trans ?_
  rw [shift, LinearMap.lTensor_tmul]
  exact congrArg (fun b : B ↦ z ⊗ₜ[ℂ] b) (one_mul (c : B))

theorem squareOneGKModule_action (P : GKCoordinates B g) [P.Presentation] (c : GroupLike ℂ B)
    (hc : (c : B) ^ 2 = 1) (x : g) (z : ℂ) :
    (squareOneGKModule P c hc).action x z = 0 := by
  change (pairCharacterTwist (squareOnePairCharacter P c hc)
    (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))).action x z = 0
  refine (pairCharacterTwist_action (squareOnePairCharacter P c hc)
    (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ)) x z).trans ?_
  change (0 : ℂ) + (0 : ℂ) • z = 0
  simp

theorem squareOneGKModule_irreducible (P : GKCoordinates B g) [P.Presentation] (c : GroupLike ℂ B)
    (hc : (c : B) ^ 2 = 1) : (squareOneGKModule P c hc).IsIrreducible := by
  letI := (squareOneGKModule P c hc).coaction
  letI : Nontrivial (squareOneGKModule P c hc).V := by change Nontrivial ℂ; infer_instance
  letI : IsSimpleModule ℂ (squareOneGKModule P c hc).V := by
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
