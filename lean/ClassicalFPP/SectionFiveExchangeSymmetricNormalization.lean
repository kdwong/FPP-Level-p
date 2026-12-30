import ClassicalFPP.SectionFiveExchangeCoinducedEvaluation
import ClassicalFPP.SymmetricHomogeneousScalar

/-! The compensated symmetric inducing coefficient for the exchange parabolic.

The two defining modules have their specified split actions, and the
character has the displayed compensating differential. The resulting
split and nilpotent actions are proved for the actual tensor coefficient.
Draft awaiting its first examination.
-/

noncomputable section
open ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

local notation "q" => exchangeUpperParabolic
local notation "n" => exchangeUpperNilradical

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : GKCoordinates B q} [Q.Presentation] (U₀ U₁ : Representations Q) (k l : ℕ)

/-- The two homogeneous defining coefficients with the compensating
continuous character, in the original order of the two quaternionic lines. -/
def exchangeNormalizedSymmetricCoefficient (χ : PairCharacter Q) : Representations Q :=
  pairCharacterTwist χ (Representations.rationalTensorProduct
    (Representations.symmetricHomogeneous U₀ k) (Representations.symmetricHomogeneous U₁ l))

/-- The homogeneous degrees cancel against the compensating character.
The normalized split scalar is independent of both compact degrees. -/
theorem exchangeNormalizedSymmetricCoefficient_split_action
    (χ : PairCharacter Q) (r : ℂ)
    (h₀ : ∀ v : U₀.V, U₀.action exchangeUpperSplit v = v)
    (h₁ : ∀ v : U₁.V, U₁.action exchangeUpperSplit v = -v)
    (hχ : χ.differential exchangeUpperSplit = 2 * (r + 2) - k + l)
    (z : (exchangeNormalizedSymmetricCoefficient U₀ U₁ k l χ).V) :
    (exchangeNormalizedSymmetricCoefficient U₀ U₁ k l χ).action exchangeUpperSplit z =
      (2 * (r + 2)) • z := by
  have hs₀ (v : (Representations.symmetricHomogeneous U₀ k).V) :=
    Representations.symmetricHomogeneous_action_scalar U₀ k exchangeUpperSplit 1
      (fun v ↦ by simpa only [one_smul] using h₀ v) v
  have hs₁ (v : (Representations.symmetricHomogeneous U₁ l).V) :=
    Representations.symmetricHomogeneous_action_scalar U₁ l exchangeUpperSplit (-1)
      (fun v ↦ by simpa only [neg_one_smul] using h₁ v) v
  let T := Representations.rationalTensorProduct
    (Representations.symmetricHomogeneous U₀ k) (Representations.symmetricHomogeneous U₁ l)
  have hT : T.action exchangeUpperSplit =
      ((k : ℂ) - l) • (LinearMap.id : Module.End ℂ T.V) := by
    apply TensorProduct.ext'
    intro a b
    change (Representations.rationalTensorProduct
      (Representations.symmetricHomogeneous U₀ k) (Representations.symmetricHomogeneous U₁ l)).action
        exchangeUpperSplit (a ⊗ₜ[ℂ] b) = ((k : ℂ) - l) • (a ⊗ₜ[ℂ] b)
    rw [Representations.rationalTensorProduct_action_tmul, hs₀, hs₁]
    simp only [mul_one, mul_neg_one, neg_smul, TensorProduct.tmul_neg,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', sub_eq_add_neg, add_smul]
  change (pairCharacterTwist χ T).action exchangeUpperSplit z = _
  rw [pairCharacterTwist_action, hT, hχ]
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [← add_smul]
  congr 1
  ring

/-- Trivial nilpotent action on the defining modules and the character
gives trivial nilpotent action on the full compensated tensor coefficient. -/
theorem exchangeNormalizedSymmetricCoefficient_nilpotent_action
    (χ : PairCharacter Q)
    (h₀ : ∀ X : n, ∀ v : U₀.V,
      U₀.action (LieSubalgebra.inclusion exchangeUpperNilradical_le X) v = 0)
    (h₁ : ∀ X : n, ∀ v : U₁.V,
      U₁.action (LieSubalgebra.inclusion exchangeUpperNilradical_le X) v = 0)
    (hχ : ∀ X : n, χ.differential (LieSubalgebra.inclusion exchangeUpperNilradical_le X) = 0)
    (X : n) (z : (exchangeNormalizedSymmetricCoefficient U₀ U₁ k l χ).V) :
    (exchangeNormalizedSymmetricCoefficient U₀ U₁ k l χ).action
      (LieSubalgebra.inclusion exchangeUpperNilradical_le X) z = 0 := by
  let a := LieSubalgebra.inclusion exchangeUpperNilradical_le X
  have hs₀ (v : (Representations.symmetricHomogeneous U₀ k).V) :
      (Representations.symmetricHomogeneous U₀ k).action a v = 0 := by
    simpa only [mul_zero, zero_smul] using
      (Representations.symmetricHomogeneous_action_scalar U₀ k a 0
        (fun v ↦ (h₀ X v).trans (zero_smul ℂ v).symm) v)
  have hs₁ (v : (Representations.symmetricHomogeneous U₁ l).V) :
      (Representations.symmetricHomogeneous U₁ l).action a v = 0 := by
    simpa only [mul_zero, zero_smul] using
      (Representations.symmetricHomogeneous_action_scalar U₁ l a 0
        (fun v ↦ (h₁ X v).trans (zero_smul ℂ v).symm) v)
  let T := Representations.rationalTensorProduct
    (Representations.symmetricHomogeneous U₀ k) (Representations.symmetricHomogeneous U₁ l)
  have hT : T.action a = 0 := by
    apply TensorProduct.ext'
    intro v w
    change (Representations.rationalTensorProduct
      (Representations.symmetricHomogeneous U₀ k) (Representations.symmetricHomogeneous U₁ l)).action
        a (v ⊗ₜ[ℂ] w) = 0
    simpa only [hs₀, hs₁, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
      LinearMap.zero_apply] using
      (Representations.rationalTensorProduct_action_tmul
        (Representations.symmetricHomogeneous U₀ k) (Representations.symmetricHomogeneous U₁ l) a v w)
  change (pairCharacterTwist χ T).action a z = 0
  rw [pairCharacterTwist_action, hT, hχ X]
  simp only [LinearMap.zero_apply, zero_smul, add_zero]

end ClassicalFPP.SectionFive
