import SharedGK.CharacterTwists.Characters
import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.CompactRestrictionFunctor

noncomputable section

open scoped TensorProduct
namespace ClassicalFPP.Representations
universe u

variable {A C g h : Type u}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates A g} [P.Presentation]
    {Q₀ : GKCoordinates C g} [Q₀.Presentation]
    {Q : GKCoordinates C h} [Q.Presentation]

/-- A twist with trivial compact character does not alter the compact
restriction of a representation, even after restriction of the Lie action. -/
theorem trivial_twist_restriction_coact
    (r : GKCoordinates.CompactRestriction P Q₀) (j : h →ₗ⁅ℂ⁆ g)
    (hj : j.comp Q.inclusion = Q₀.inclusion)
    (hja : (j.toLinearMap.rTensor C).comp Q.adjoint.coact =
      Q₀.adjoint.coact.comp j.toLinearMap)
    (ψ : PairCharacter Q) (hψ : (ψ.value : C) = 1) (X : Representations.{u} P) :
    (pairCharacterTwist ψ ((restrictLieFunctor j hj hja).obj (restrictCompact r X))).coact =
      (TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap).comp X.coact := by
  let T := (restrictLieFunctor j hj hja).obj (restrictCompact r X)
  have hshift : RationalComodule.shift T.V (ψ.value : C) = LinearMap.id := by
    rw [hψ]
    apply TensorProduct.ext'
    intro v c
    change v ⊗ₜ[ℂ] (c * 1) = v ⊗ₜ[ℂ] c
    rw [mul_one]
  have h : (pairCharacterTwist ψ T).coact = T.coact :=
    (pairCharacterTwist_coact ψ T).trans
      (by rw [hshift, LinearMap.id_comp])
  exact h.trans ((restrictLieFunctor_coact j hj hja (restrictCompact r X)).trans
    (restrictCompact_coact r X))

end ClassicalFPP.Representations
