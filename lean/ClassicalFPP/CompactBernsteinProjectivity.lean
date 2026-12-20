import ClassicalFPP.LieRestrictionProjectivity
import ClassicalFPP.CartanCompactLiePairs

noncomputable section

open CategoryTheory TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "𝔪" => Q.ambientPair.inclusion.range

private def ambientTangentSubcomodule (hB : AlgebraicPointsSeparate B) :
    letI := Q.ambientPair.adjoint
    TauCeti.Subcomodule ℂ B 𝔤 :=
  subcomoduleOfAlgebraicPoints hB Q.ambientPair.adjoint (𝔪).toSubmodule (by
    intro p x hx
    obtain ⟨D, rfl⟩ := hx
    refine ⟨conjugateTangent (toConv p) D, ?_⟩
    exact (Q.ambientPair.inclusion_conjugateTangent Q.ambient_preservesBracket
      Q.ambient_adjoint_differential (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤)) (toConv p) D).symm)

private def ambientTangentPair (hB : AlgebraicPointsSeparate B) : AlgebraicPair B (𝔪) where
  inclusion := Q.ambientPair.inclusion.rangeRestrict
  adjoint :=
    let _ := Q.ambientPair.adjoint
    TauCeti.Subcomodule.instComodule (Q.ambientTangentSubcomodule hB)

/-- Restricting from the ambient Lie algebra to its compact Lie algebra at the
compact Levi group preserves projective objects. -/
theorem restrictLeviToCompactLie_preservesProjectiveObjects
    (hC : AlgebraicPointsSeparate Coord) (hB : AlgebraicPointsSeparate B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1) :
    (PairModule.restrictLieFunctor P.k.incl
      (Q.compactLieAtLeviGroup_inclusion hC)
      (Q.compactLieAtLeviGroup_adjoint hC)).PreservesProjectiveObjects := by
  let _ := Q.ambientPair.adjoint
  exact RationalCoinduction.restrictLie_preservesProjectiveObjects P.k Q.ambientPair
    (Q.compactLieAtLeviGroup hC) Q.ambient_preservesBracket
    (Q.compactLieAtLeviGroup_adjoint hC) (Q.compactLieAtLeviGroup_inclusion hC)
    Q.ambient_adjoint_differential (𝔪) (Q.ambientTangentPair hB)
    (TauCeti.Subcomodule.subtype (Q.ambientTangentSubcomodule hB)).map_coact
    (LieHom.ext fun _ ↦ rfl) Q.ambientPair.inclusion.surjective_rangeRestrict hB l hl h₁

end ClassicalFPP.ProperThetaStableParabolic
