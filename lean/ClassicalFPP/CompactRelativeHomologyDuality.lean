import ClassicalFPP.ComplementaryHomology
import ClassicalFPP.CompactRelativeDualityDifferential
import ClassicalFPP.CompactRelativeBoundedDegrees
import ClassicalFPP.CompactRelativeSection
import ClassicalFPP.CompactRelativeQuotientTrace

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [DecidableEq ι]
  (H : LieSubalgebra ℂ g) (P : AlgebraicPair B g) (Q : AlgebraicPair B H)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (Y : PairModule.{u} P)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))
  (hAmbient : ∀ x : g, LinearMap.trace ℂ g (LieAlgebra.ad ℂ g x) = 0)

local notation "W" => g ⧸ H.toSubmodule
local notation "topDegree" => Module.finrank ℂ (W)
local notation "integral" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "hleft" => CompactHecke.integralAtTrivial_left D hD i₀ h₀
local notation "hunit" => CompactHecke.integralAtTrivial_one D hD i₀ h₀
local notation "htrace" => trace_quotientAdjoint_eq_zero_of_normalizedIntegral
  H P Q hP hi hB hinc hder hQ integral hleft hunit hAmbient
local notation "Yt" => PairModule.tensorProduct
  (compactRelativeDualDeterminant H P Q hP hi hB hinc hder htrace) Y hB
local notation "K" => compactPairRelativeChainComplex H P Q hP hi hB (Yt)
local notation "L" => relativePairCochainComplex H P Q hP hi hB hinc hder Y hQ

set_option maxHeartbeats 600000 in
/-- Complementary contraction induces compact relative homology–cohomology duality
when the ambient adjoint action has trace zero. -/
def compactRelativeHomologyIsoCohomology
    (j k : ℕ) (h : j + k = topDegree) : (K).homology j ≅ (L).homology k := by
  have sectionExists := exists_compactRelativeSection H P Q hi hB hinc hder hQ integral hleft hunit
  let s := sectionExists.choose
  have hs := sectionExists.choose_spec
  exact complementaryHomologyIso (K) (L) topDegree
    (compactPairRelativeChain_isZero H P Q hP hi hB hinc hder hQ (Yt))
    (relativePairCochain_isZero H P Q hP hi hB hinc hder hQ Y)
    (fun _ _ ↦ compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ Y htrace D hD i₀ h₀)
    (fun _ _ ↦ compactRelativeDuality_d H P Q hP hi hB hinc hder hQ Y htrace D hD i₀ h₀ s
      (LinearMap.congr_fun hs.2.1) hs.1 (fun x ↦ (hs.2.2 x).trans (hAmbient (s x))))
    j k h

/-- The actual compact relative homology comparison sends a cycle class to
the class of its complementary relative cochain, without an additional scalar. -/
theorem compactRelativeHomologyIsoCohomology_apply_cycle
    (j k : ℕ) (h : j + k = topDegree) (x : (K).cycles j) (y : (L).cycles k)
    (hxy : compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ Y htrace D hD i₀ h₀ h
      ((K).iCycles j x) = (L).iCycles k y) :
    (compactRelativeHomologyIsoCohomology H P Q hP hi hB hinc hder hQ Y
      D hD i₀ h₀ hAmbient j k h).hom ((K).homologyπ j x) = (L).homologyπ k y := by
  unfold compactRelativeHomologyIsoCohomology
  apply complementaryHomologyIso_apply_cycle
  exact hxy

end ClassicalFPP.LieCochain

