import ClassicalFPP.SectionFourPairDeterminantCharacter

noncomputable section

set_option backward.isDefEq.respectTransparency false

open HopfAlgebra TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : AlgebraicPair B g}

private theorem tangentFunctional_groupLike_inverse (c : GroupLike ℂ B)
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    tangentFunctional B D (c⁻¹ : GroupLike ℂ B) = -tangentFunctional B D (c : B) := by
  have hzero : tangentFunctional B D 1 = 0 := by
    simpa only [pow_zero, Nat.cast_zero, zero_mul] using tangentFunctional_groupLike_pow c D 0
  have h := tangentFunctional_mul (B := B) D (c : B) (c⁻¹ : GroupLike ℂ B)
  rw [show (c : B) * (c⁻¹ : GroupLike ℂ B) = 1 from c.isGroupLikeElem_val.mul_antipode_cancel,
    hzero, c.isGroupLikeElem_val.counit_eq_one,
    (c⁻¹).isGroupLikeElem_val.counit_eq_one, one_mul, mul_one] at h
  have e := congrArg (fun z : ℂ ↦ z - tangentFunctional B D (c : B)) h
  have he : -tangentFunctional B D (c : B) =
      tangentFunctional B D (c⁻¹ : GroupLike ℂ B) := by
    simpa only [zero_sub, add_sub_cancel_left] using e
  exact he.symm

/-- The inverse algebraic pair character has the negative differential. -/
def inversePairCharacter (χ : PairCharacter P) : PairCharacter P where
  value := χ.value⁻¹
  differential :=
    { toLinearMap := -χ.differential.toLinearMap
      map_lie' := by
        intro x y
        change -χ.differential ⁅x, y⁆ = ⁅-χ.differential x, -χ.differential y⁆
        rw [χ.differential.map_lie]
        simp only [Ring.lie_def, mul_comm, sub_self, neg_zero] }
  adjoint := by
    intro x
    change (-χ.differential.toLinearMap).rTensor B (P.adjoint.coact x) =
      (-χ.differential x) ⊗ₜ[ℂ] (1 : B)
    rw [LinearMap.rTensor_neg, LinearMap.neg_apply, χ.adjoint, TensorProduct.neg_tmul]
  tangent := by
    intro D
    change -χ.differential (P.inclusion D) = tangentFunctional B D (χ.value⁻¹ : GroupLike ℂ B)
    rw [χ.tangent, tangentFunctional_groupLike_inverse]

theorem inversePairCharacter_differential (χ : PairCharacter P) (x : g) :
    (inversePairCharacter χ).differential x = -χ.differential x := rfl

private theorem pairCharacterTwist_cancel_coact (χ ψ : PairCharacter P)
    (hc : (χ.value : B) * (ψ.value : B) = 1) (X : PairModule.{u} P) :
    (pairCharacterTwist ψ (pairCharacterTwist χ X)).coact = X.coact := by
  apply LinearMap.ext
  intro v
  change RationalComodule.shift X.V (ψ.value : B)
    (RationalComodule.shift X.V (χ.value : B) (X.coact v)) = X.coact v
  generalize X.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul v b =>
    change v ⊗ₜ[ℂ] ((b * (χ.value : B)) * (ψ.value : B)) = v ⊗ₜ[ℂ] b
    rw [mul_assoc, hc, mul_one]

/-- The identity maps identify a double twist with the original pair module. -/
theorem pairCharacterTwist_cancel_intertwines (χ ψ : PairCharacter P)
    (hc : (χ.value : B) * (ψ.value : B) = 1)
    (hd : ∀ x, χ.differential x + ψ.differential x = 0) (X : PairModule.{u} P) :
    (pairCharacterTwist ψ (pairCharacterTwist χ X)).Intertwines X LinearMap.id ∧
      X.Intertwines (pairCharacterTwist ψ (pairCharacterTwist χ X)) LinearMap.id := by
  have ha (x : g) (v : X.V) :
      (pairCharacterTwist ψ (pairCharacterTwist χ X)).action x v = X.action x v := by
    rw [pairCharacterTwist_action, pairCharacterTwist_action, add_assoc, ← add_smul,
      hd, zero_smul, add_zero]
  have hco := pairCharacterTwist_cancel_coact χ ψ hc X
  constructor
  · refine ⟨?_, ?_⟩
    · intro x v
      exact ha x v
    · change X.coact.comp LinearMap.id = (LinearMap.id.rTensor B).comp
        (pairCharacterTwist ψ (pairCharacterTwist χ X)).coact
      rw [hco, LinearMap.comp_id, LinearMap.rTensor_id, LinearMap.id_comp]
  · refine ⟨?_, ?_⟩
    · intro x v
      exact (ha x v).symm
    · change (pairCharacterTwist ψ (pairCharacterTwist χ X)).coact.comp LinearMap.id =
        (LinearMap.id.rTensor B).comp X.coact
      rw [hco, LinearMap.comp_id, LinearMap.rTensor_id, LinearMap.id_comp]

/-- Twisting and then untwisting retains the original vector space and both actions. -/
theorem pairCharacterTwist_inverse_intertwines (χ : PairCharacter P) (X : PairModule.{u} P) :
    (pairCharacterTwist (inversePairCharacter χ) (pairCharacterTwist χ X)).Intertwines X LinearMap.id ∧
      X.Intertwines (pairCharacterTwist (inversePairCharacter χ) (pairCharacterTwist χ X)) LinearMap.id :=
  pairCharacterTwist_cancel_intertwines χ (inversePairCharacter χ)
    χ.value.isGroupLikeElem_val.mul_antipode_cancel (fun _ ↦ add_neg_cancel _) X

/-- Untwisting and then twisting gives the same identity correspondence. -/
theorem pairCharacterTwist_reverse_inverse_intertwines (χ : PairCharacter P) (X : PairModule.{u} P) :
    (pairCharacterTwist χ (pairCharacterTwist (inversePairCharacter χ) X)).Intertwines X LinearMap.id ∧
      X.Intertwines (pairCharacterTwist χ (pairCharacterTwist (inversePairCharacter χ) X)) LinearMap.id :=
  pairCharacterTwist_cancel_intertwines (inversePairCharacter χ) χ
    χ.value.isGroupLikeElem_val.antipode_mul_cancel (fun _ ↦ neg_add_cancel _) X

end ClassicalFPP.SectionFour
