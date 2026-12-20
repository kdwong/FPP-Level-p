import ClassicalFPP.SectionFourCharacterTwistTransport
import ClassicalFPP.GoodRangeUnitaryReflection

noncomputable section

set_option backward.isDefEq.respectTransparency false

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : AlgebraicPair B g}

/-- A pair character is unitary when its differential and its algebraic
point values satisfy the two Hermitian invariance identities. -/
def PairCharacter.IsUnitary (χ : PairCharacter P) (γ : PairConjugation P) : Prop :=
  (∀ x, χ.differential (γ.lie x) = -conj (χ.differential x)) ∧
    ∀ p : WithConv (B →ₐ[ℂ] ℂ),
      conj (((γ.coordinate.point p).ofConv) (χ.value : B)) * p.ofConv (χ.value : B) = 1

/-- A character twist multiplies the actual point action by its scalar value. -/
theorem pairCharacterTwist_atPoint (χ : PairCharacter P) (X : PairModule.{u} P)
    (p : B →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint p (pairCharacterTwist χ X).coaction v =
      p (χ.value : B) • atPoint p X.coaction v := by
  change LinearMap.tensorComponent p.toLinearMap
    (shift X.V (χ.value : B) (X.coact v)) =
      p (χ.value : B) • LinearMap.tensorComponent p.toLinearMap (X.coact v)
  generalize X.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw, smul_add]
  | tmul v b => simp [shift, LinearMap.lTensor_tmul, smul_smul]

/-- A unitary character twist retains the identical invariant Hermitian form. -/
def pairCharacterTwistForm (χ : PairCharacter P) (γ : PairConjugation P)
    (hχ : χ.IsUnitary γ) (X : PairModule.{u} P) (H : X.InvariantHermitianForm γ) :
    (pairCharacterTwist χ X).InvariantHermitianForm γ where
  toForm := H.toForm
  hermitian := H.hermitian
  lieInvariant := by
    intro x (v : X.V) (w : X.V)
    change H.toForm ((pairCharacterTwist χ X).action x v) w =
      H.toForm v (-((pairCharacterTwist χ X).action (γ.lie x) w))
    rw [pairCharacterTwist_action, pairCharacterTwist_action, hχ.1]
    simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
      neg_add, map_neg, neg_smul, neg_neg]
    exact congrArg (fun z ↦ z + conj (χ.differential x) • H.toForm v w)
      (by simpa only [map_neg] using H.lieInvariant x v w)
  compactInvariant := by
    intro p (v : X.V) (w : X.V)
    change H.toForm (atPoint (γ.coordinate.point p).ofConv (pairCharacterTwist χ X).coaction v)
      (atPoint p.ofConv (pairCharacterTwist χ X).coaction w) = H.toForm v w
    rw [pairCharacterTwist_atPoint, pairCharacterTwist_atPoint]
    simp only [map_smulₛₗ, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_smul]
    rw [mul_comm, hχ.2, one_smul]
    exact H.compactInvariant p v w

/-- Untwisting a unitary character also retains the identical Hermitian form. -/
def pairCharacterUntwistForm (χ : PairCharacter P) (γ : PairConjugation P)
    (hχ : χ.IsUnitary γ) (X : PairModule.{u} P)
    (H : (pairCharacterTwist χ X).InvariantHermitianForm γ) : X.InvariantHermitianForm γ where
  toForm := H.toForm
  hermitian := H.hermitian
  lieInvariant := by
    intro x v w
    let b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ := H.toForm
    change b (X.action x v) w = b v (-X.action (γ.lie x) w)
    have h : b ((pairCharacterTwist χ X).action x v) w =
      b v (-((pairCharacterTwist χ X).action (γ.lie x) w)) := H.lieInvariant x v w
    rw [pairCharacterTwist_action, pairCharacterTwist_action, hχ.1] at h
    simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
      neg_add, map_neg, neg_smul, neg_neg] at h
    have e := add_right_cancel h
    simpa only [map_neg] using e
  compactInvariant := by
    intro p v w
    let b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ := H.toForm
    have h : b (atPoint (γ.coordinate.point p).ofConv (pairCharacterTwist χ X).coaction v)
      (atPoint p.ofConv (pairCharacterTwist χ X).coaction w) = b v w := H.compactInvariant p v w
    rw [pairCharacterTwist_atPoint, pairCharacterTwist_atPoint] at h
    simp only [map_smulₛₗ, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_smul] at h
    rw [mul_comm, hχ.2, one_smul] at h
    exact h

/-- Invariant Hermitian forms correspond without any rescaling. -/
def pairCharacterTwistFormEquiv (χ : PairCharacter P) (γ : PairConjugation P)
    (hχ : χ.IsUnitary γ) (X : PairModule.{u} P) :
    X.InvariantHermitianForm γ ≃ (pairCharacterTwist χ X).InvariantHermitianForm γ where
  toFun := pairCharacterTwistForm χ γ hχ X
  invFun := pairCharacterUntwistForm χ γ hχ X
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

/-- The form correspondence fixes every value, hence every relative sign. -/
theorem pairCharacterTwistFormEquiv_apply (χ : PairCharacter P) (γ : PairConjugation P)
    (hχ : χ.IsUnitary γ) (X : PairModule.{u} P) (H : X.InvariantHermitianForm γ)
    (v w : X.V) :
    (pairCharacterTwistFormEquiv χ γ hχ X H).toForm v w = H.toForm v w := rfl

/-- Unitarizability is equivalent in both directions for the actual constituent. -/
theorem pairCharacterTwist_unitarizable_iff (χ : PairCharacter P) (γ : PairConjugation P)
    (hχ : χ.IsUnitary γ) (X : PairModule.{u} P) :
    (pairCharacterTwist χ X).IsUnitarizable γ ↔ X.IsUnitarizable γ := by
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨pairCharacterUntwistForm χ γ hχ X H, hH⟩
  · rintro ⟨H, hH⟩
    exact ⟨pairCharacterTwistForm χ γ hχ X H, hH⟩

end ClassicalFPP.SectionFour
