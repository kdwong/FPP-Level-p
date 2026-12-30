import ClassicalFPP.ZuckermanProduct
import ClassicalFPP.CartanCompactLiePairs
import ClassicalFPP.ProductAdjointAction
import ClassicalFPP.SectionTenIntegral
import ClassicalFPP.ZuckermanDerived

/-! Right-derived Zuckerman induction in the presence of a fixed exterior factor. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open scoped Classical TensorProduct RingTheory.LinearMap
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule Representations

variable {A B I g h : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing I] [HopfAlgebra ℝ I]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation] (S : CartanPair B h) [S.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P (ℂ ⊗[ℝ] I)) [Q.ambientPair.Presentation]

local notation "G" => ℂ ⊗[ℝ] g
local notation "H" => ℂ ⊗[ℝ] h
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => ℂ ⊗[ℝ] (I ⊗[ℝ] B)
local notation "R" => productPairCoordinates P.pairCoordinates S.pairCoordinates
local notation "T" => productPairCoordinates Q.ambientPair S.pairCoordinates
local notation "r" => productPairCoordinates_restrictFirst P.pairCoordinates S.pairCoordinates
  Q.compactPairRestriction

theorem ambient_differential (Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] I)) (x : G) :
    LinearMap.tensorComponent (tangentFunctional _ Y) (Q.ambientPair.adjoint.coact x) =
      ⁅Q.ambientPair.inclusion Y,x⁆ := by
  letI := P.adjoint
  rw [Q.ambient_adjoint,corestrict_coact_apply,LinearMap.tensorComponent_map,
    LinearMap.id_apply,Q.ambient_inclusion,LieHom.comp_apply]
  have h := P.adjoint_differential (Q.compactInclusion Y) x
  rw [Q.compact_differential] at h
  exact h

theorem product_bracket :
    EnvelopingCoaction.PreservesBracket (T).adjoint :=
  productPairCoordinates_preservesBracket Q.ambientPair S.pairCoordinates
    Q.ambient_preservesBracket S.preservesBracket

theorem full_bracket :
    EnvelopingCoaction.PreservesBracket (R).adjoint :=
  productPairCoordinates_preservesBracket P.pairCoordinates S.pairCoordinates
    P.preservesBracket S.preservesBracket

variable (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
  (hI : AlgebraicPointsSeparate (ℂ ⊗[ℝ] I))
  (hK : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
  (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (I ⊗[ℝ] B))) (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))

variable [IsKilling ℂ (ℂ ⊗[ℝ] h)]

/-- Applying the right-derived Zuckerman functor in the first factor
commutes with exterior tensor product by an admissible second factor. -/
def productZuckerman (Y : Representations.{0} S.pairCoordinates)
    (hY : HasFiniteMultiplicities Y.coaction) (M : Representations.{0} Q.ambientPair) (n : ℕ) :
    productPairTensor P.pairCoordinates S.pairCoordinates hK
      ((zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
        Q.restriction.toCoalgHom.toLinearMap n).obj M) Y ≅
    (zuckermanDerived (full_bracket (P := P) S) (product_bracket S Q)
      (r).coordinate.toCoalgHom.toLinearMap n).obj
        (productPairTensor Q.ambientPair S.pairCoordinates hJ M Y) := by
  let i := (reductive_iff_integral hB).mp hb
  let y := i.choose
  have hy := i.choose_spec
  exact zuckermanDerivedProductCompactIsoObj S.pairCoordinates Q.compactPairRestriction
    (S.compactLiePair hB) S.k.incl (S.compactLiePair_inclusion hB) (S.compactLiePair_adjoint hB)
    hK Subtype.val_injective (S.compactLiePair_full hB) hA hI hB hJ hb
    (toConv y) ((integral_iff hB y).mpr hy.2) hy.1
    P.preservesBracket Q.ambient_preservesBracket (full_bracket (P := P) S) (product_bracket S Q)
    (productPairCoordinates_adjoint_differential P S)
    (productPairCoordinates_differential_of_factors Q.ambientPair S.pairCoordinates
      (ambient_differential Q) S.adjoint_differential) Y hY M n

end ClassicalFPP.SectionTen
