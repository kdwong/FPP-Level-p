import SharedGK.Comparison.CanonicalLeft
import ClassicalFPP.BernsteinZuckermanCompactMultiplicity

/-! Restriction of the middle-degree comparison to the compact Lie algebra. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

local notation "D" => ambientBlocks ha P
local notation "S" => leviBlocks Q hb

variable (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)
local notation "F" => Representations.restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

/-- For every determinant coordinate the compact Bernstein–Zuckerman
comparison is the restriction of a natural isomorphism of ambient modules. -/
def HasAmbientComparison : Prop :=
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  letI := (D).decidable
  letI := (S).decidable
  letI := PairHecke.enoughProjectives (S).summand (S).internal (S).finite Q.ambient_preservesBracket
  letI := PairHecke.enoughProjectives (S).summand (S).internal (S).finite
    (Q.compactLieAtLeviGroup_preservesBracket hC)
  let BΓ := PairHecke.bernsteinDerived (D).summand (D).internal (D).finite
    (S).summand (S).internal (S).finite Q.compactPairRestriction P.preservesBracket
    Q.ambient_preservesBracket Q.degree
  let RΓ := Representations.zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree
  ∀ ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ,
    ∃ E : BΓ ≅ RΓ, ∀ Y : Representations.{0} Q.ambientPair,
      (F).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso (D).summand (D).internal (D).finite
          (S).summand (S).internal (S).finite hC hB (D).trivial (D).trivial_eq
          (S).trivial (S).trivial_eq ε).hom.app Y

end ClassicalFPP.ABPTV
