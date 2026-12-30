import AlgebraicFPP.Symplectic.CompactTangentSubpair
import SharedGK.RationalRepresentations.Reductivity
import ClassicalFPP.ZuckermanProduct
import ClassicalFPP.SectionTenIntegral
import ClassicalFPP.ZuckermanDerived

/-! Right-derived Zuckerman functors with an arbitrary unchanged factor. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open scoped Classical TensorProduct RingTheory.LinearMap
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
open RationalComodule Representations SectionTen

variable {A B I g h : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing I] [HopfAlgebra ℝ I]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [U : P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] I) g} [V : Q.Presentation]
  (S : GKCoordinates (ℂ ⊗[ℝ] B) h) [W : S.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)

local notation "PP" => productPairCoordinates P S
local notation "QQ" => productPairCoordinates Q S
local notation "rr" => productPairCoordinates_restrictFirst P S r

/-- If the compact restriction is confined to the first factor,
then exterior tensor product by an admissible module of the second
factor commutes with all the right-derived Zuckerman functors. -/
def exteriorZuckerman
    (hK : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
    (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (I ⊗[ℝ] B)))
    (Y : Representations.{0} S) (hY : HasFiniteMultiplicities Y.coaction)
    (M : Representations.{0} Q) (n : ℕ) :
    productPairTensor P S hK
      ((zuckermanDerived U.preservesBracket V.preservesBracket
        r.coordinate.toCoalgHom.toLinearMap n).obj M) Y ≅
    (zuckermanDerived (inferInstance : (PP).Presentation).preservesBracket
      (inferInstance : (QQ).Presentation).preservesBracket
      (rr).coordinate.toCoalgHom.toLinearMap n).obj (productPairTensor Q S hJ M Y) := by
  let hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B) := W.linearReductivity
  let i := (reductive_iff_integral W.separates).mp hb
  let y := i.choose
  have hy := i.choose_spec
  exact zuckermanDerivedProductCompactIsoObj S r
    S.tangentPair S.inclusion.range.incl S.tangentPair_inclusion S.tangentPair_adjoint
    hK Subtype.val_injective S.tangentPair_full U.separates V.separates W.separates hJ hb
    (toConv y) ((integral_iff W.separates y).mpr hy.2) hy.1
    U.preservesBracket V.preservesBracket
    (inferInstance : (PP).Presentation).preservesBracket
    (inferInstance : (QQ).Presentation).preservesBracket
    (inferInstance : (PP).Presentation).adjoint_differential
    (inferInstance : (QQ).Presentation).adjoint_differential Y hY M n

end ClassicalFPP.SectionFour
