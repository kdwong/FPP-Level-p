import AlgebraicFPP.Symplectic.CompactPreimageCharacter
import ClassicalFPP.SectionFiveQuaternionicFullTensorCharacterWeights
import ClassicalFPP.SectionFourReductiveProductWitness

/-! Actual Frobenius quotients supply all ordinary and residual compact Cartan equations. -/

noncomputable section
open LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
  quaternionicResidualOrdinaryFullDiagonalCoordinate
  quaternionicResidualOrdinarySharedDiagonalCoordinate
  quaternionicCompactMatrixAction
variable (s m : ℕ)
local notation "A₁" => quaternionicCompactCoordinateAlgebra (s + m)
local notation "A₂" => quaternionicCompactCoordinateAlgebra s
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "IndCoord" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "φ" => quaternionicResidualOrdinaryFullDiagonalCoordinate s m
local notation "ψ" => quaternionicResidualOrdinarySharedDiagonalCoordinate s m
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : CommRing IndCoord := inferInstance
private local instance : Algebra ℂ IndCoord := inferInstance
private local instance : Module ℂ IndCoord := Algebra.toModule
private local instance : HopfAlgebra ℂ IndCoord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicCompactMatrixAction

private def fullOrdinaryTensorWeights
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (c₁ : RationalRepresentation (quaternionicCompactCoordinateAlgebra (s + m)) U)
    (c₂ : RationalRepresentation (quaternionicCompactCoordinateAlgebra s) V)
    (lam : Weight s) (w : U ⊗[ℂ] V) : Prop :=
  (∀ i : Fin s,
    TensorProduct.map (quaternionicCompactMatrixAction (s + m) c₁
      (minusculeDiagonal (Pi.single (i.castAdd m) 1)).val) LinearMap.id w +
    TensorProduct.map LinearMap.id (quaternionicCompactMatrixAction s c₂
      (minusculeDiagonal (Pi.single i 1)).val) w = (lam i : ℂ) • w) ∧
  (∀ j : Fin m,
    TensorProduct.map (quaternionicCompactMatrixAction (s + m) c₁
      (minusculeDiagonal (Pi.single (j.natAdd s) 1)).val) LinearMap.id w = 0)

set_option maxHeartbeats 4300000 in
/-- In every original rational factor decomposition, a nonzero Frobenius
map supplies a nonzero vector mapping to the actual highest tensor. Its
ordinary Cartan weights are the prescribed row, and all independent
positive residual Cartan operators annihilate it. -/
theorem quaternionicResidualOrdinaryHom_full_weight_vector
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra s))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hprod : SectionFour.IsRationalProductCompactType τ η δ) (lam : Weight s) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z lam).coaction
    letI := productRationalTensor τ.action η.action
    letI := δ.action
    ∀ f : Hom ℂ IndCoord (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 →
      ∃ w : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ), w ≠ 0 ∧
        f.toLinearMap (hprod.choose.toLinearMap w) =
          (quaternionicResidualOrdinarySymmetricCoefficientCoordinates s m lam).symm
            (quaternionicResidualCoefficientHighest lam) ∧
        fullOrdinaryTensorWeights s m τ.action η.action lam w := by
  letI cRestricted : TauCeti.Comodule ℂ IndCoord (Fin δ.dim → ℂ) :=
    corestrictRationalComodule (r).toCoalgHom δ.action
  letI cCoeff : TauCeti.Comodule ℂ IndCoord (Z lam).V := (Z lam).coaction
  letI := productRationalTensor τ.action η.action
  letI := δ.action
  intro f hf
  obtain ⟨v, hv, hfv, hvchar⟩ :=
    quaternionicResidualOrdinaryHom_lift_full_highest_character s m δ lam f hf
  obtain ⟨w,hw,he,hchar⟩ := preimage_character_of_bijective
    (productRationalTensor τ.action η.action) δ.action hprod.choose hprod.choose_spec
    (fun t : Fin (s + m) → ℂˣ ↦ (quaternionicResidualOrdinaryDiagonalPoint s m
      (fun i ↦ t (i.castAdd m)) (fun j ↦ t (j.natAdd s))).comp (r).toAlgHom)
    (fun t : Fin (s + m) → ℂˣ ↦ ∏ i : Fin s, (t (i.castAdd m) : ℂ) ^ lam i)
    v hv hvchar
  exact ⟨w,hw,(congrArg f.toLinearMap he).trans hfv,
    quaternionicFullSharedTensor_weights_of_inducing_character s m τ.action η.action lam w hchar⟩

end ClassicalFPP.SectionFive
