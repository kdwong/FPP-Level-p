import AlgebraicFPP.Symplectic.CoordinatePull
import AlgebraicFPP.Symplectic.CoordinateRadical

/-! Normalized inflation for an isomorphism of parabolics. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I J g h : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing I] [HopfAlgebra ℂ I] [CommRing J] [HopfAlgebra ℂ J]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {S : CartanPair B h} [S.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P I} [R.ambientPair.Presentation]
  {U : ProperThetaStableParabolic S J} [U.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "H" => ℂ ⊗[ℝ] h
local notation "K" => ℂ ⊗[ℝ] A
local notation "L" => ℂ ⊗[ℝ] B

namespace ParabolicCoordinates
variable (d : ParabolicCoordinates R U)


variable (hJ : AlgebraicPointsSeparate J) (Z : Representations.{0} R.leviPair)
local notation "Z₁" => d.on_levi.pull hJ Z
local notation "W₁" => d.on_parabolic.pull hJ (R.normalizedParabolic Z)

private theorem determinant_map {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    (a : I ≃ₐc[ℂ] J) (u : I) :
    (TensorProduct.map (LinearMap.id : W →ₗ[ℂ] W) a.toBialgHom.toCoalgHom.toLinearMap).comp
        (TensorProduct.map f ((LinearMap.mul ℂ I).flip u)) =
      (TensorProduct.map f ((LinearMap.mul ℂ J).flip (a u))).comp
        (TensorProduct.map LinearMap.id a.toBialgHom.toCoalgHom.toLinearMap) := by
  apply TensorProduct.ext'
  intro v b
  change f v ⊗ₜ[ℂ] a (b * u) = f v ⊗ₜ[ℂ] (a b * a u)
  rw [map_mul]

theorem preserves_normalization (W : Representations.{0} R.parabolicPair)
    (hW : R.IsNormalizedInflation Z W) :
    U.IsNormalizedInflation (Z₁) (d.on_parabolic.pull hJ W) := by
  obtain ⟨e,ha,hc⟩ := hW
  refine ⟨e,?_,?_⟩
  · intro x
    change ∀ v : Z.V, W.action (d.parabolic x) (e v) =
      e (Z.action (d.levi (U.projection x)) v + LinearMap.trace ℂ U.u (U.radicalAction x) • v)
    intro v
    rw [ha,d.projection,d.radical_trace]
  · have he : U.determinantCharacter = d.subgroup R.determinantCharacter :=
      hJ _ _ (fun p ↦ d.radical_determinant p)
    rw [d.on_parabolic.coact,d.on_levi.coact,LinearMap.comp_assoc,hc,
      ← LinearMap.comp_assoc,he,determinant_map,LinearMap.comp_assoc]

/-- The normalization by the determinant is preserved on the actual
inflated parabolic module. -/
theorem normalized_inflation : U.IsNormalizedInflation (Z₁) (W₁) :=
  d.preserves_normalization hJ Z _ (R.normalizedParabolic_isNormalizedInflation Z)

end ParabolicCoordinates
end ClassicalFPP
