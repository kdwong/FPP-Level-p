import ClassicalFPP.RelativePairResolutionExact
import ClassicalFPP.RelativeHermitianConnecting
import ClassicalFPP.ProjectiveSequenceHomologyConnecting

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory WithConv
open ClassicalFPP.RationalComodule ClassicalFPP.Representations

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (γ : PairConjugation P)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [HasExt.{u} (Representations.{u} P)] (T : Representations.{u} P)

local notation "J" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ
local notation "j" => relativePairArbitraryResolutionHom H P Q hP hi hB hinc hder hQ
local notation "DT" => restrictedHermitianDual T γ hB hP
local notation "K" => relativePairArbitraryResolutionShortComplex H P Q hP hi hB hinc hder hQ l hl h₁
local notation "BSeq" => relativeHermitianTargetSequence H P Q hP hi hB hinc hder hQ γ l hl h₁ T

/-- The actual target relative connecting morphism is native Ext composition
under the actual standard Hom--Ext isomorphisms, in every degree. -/
theorem relativeHermitianTargetHomologyIsoExt_connecting
    (S : ShortComplex (Representations.{u} P)) (hS : S.ShortExact) (n : ℕ)
    (η : ((J S.X₁ l hl h₁).complex.linearYonedaObj ℤ (DT)).homology n) :
    (projectiveHomologyIsoExt (R := ℤ) (J S.X₃ l hl h₁) (DT) (n + 1)).hom
      (ShortComplex.ShortExact.δ
        (relativeHermitianTargetSequence_shortExact
          H P Q hP hi hB hinc hder hQ γ l hl h₁ T S hS) n (n + 1) rfl η) =
      hS.extClass.comp
        ((projectiveHomologyIsoExt (R := ℤ) (J S.X₁ l hl h₁) (DT) n).hom η) (by omega) := by
  exact projectiveSequenceHomologyIsoExt_connecting S hS
    (J S.X₁ l hl h₁) (J S.X₂ l hl h₁) (J S.X₃ l hl h₁)
    (j S.X₁ S.f l hl h₁) (j S.X₂ S.g l hl h₁) (K S).zero
    (relativePairArbitraryResolutionShortComplex_shortExact H P Q hP hi hB hinc hder hQ l hl h₁ S hS)
    (relativeHermitianTargetSequence_shortExact H P Q hP hi hB hinc hder hQ γ l hl h₁ T S hS) n η

end ClassicalFPP.LieCochain
