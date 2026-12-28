import ClassicalFPP.CompactRelativeHomologyDuality
import ClassicalFPP.ComplementaryCycles

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.LieCochain
universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [DecidableEq ι]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (Y : Representations.{u} P)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))
  (hAmbient : ∀ x : g, LinearMap.trace ℂ g (LieAlgebra.ad ℂ g x) = 0)

local notation "W" => g ⧸ H.toSubmodule
local notation "m" => Module.finrank ℂ (W)
local notation "integral" => CompactHecke.localUnit D hD (Singleton.singleton i₀)
local notation "hleft" => CompactHecke.integralAtTrivial_left D hD i₀ h₀
local notation "hunit" => CompactHecke.integralAtTrivial_one D hD i₀ h₀
local notation "htrace" => trace_quotientAdjoint_eq_zero_of_normalizedIntegral
  H P Q hP hi hB hinc hder hQ integral hleft hunit hAmbient
local notation "Yt" => Representations.tensorProduct
  (compactRelativeDualDeterminant H P Q hP hi hB hinc hder htrace) Y hB
local notation "K" => compactPairRelativeChainComplex H P Q hP hi hB (Yt)
local notation "L" => relativePairCochainComplex H P Q hP hi hB hinc hder Y hQ
local notation "e" => compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ Y htrace D hD i₀ h₀

local notation "boundedK" => compactPairRelativeChain_isZero H P Q hP hi hB hinc hder hQ (Yt)
local notation "boundedL" => relativePairCochain_isZero H P Q hP hi hB hinc hder hQ Y
local notation "compD" =>
  compactRelativeDuality_d_of_trace H P Q hP hi hB hinc hder hQ Y D hD i₀ h₀ hAmbient

/-- Actual complementary determinant contraction sends compact relative cycles to relative cocycles. -/
def compactRelativeDualityCyclesMap (j k : ℕ) (h : j + k = m) : (K).cycles j ⟶ (L).cycles k :=
  complementaryCyclesMap (K) (L) m boundedL (fun _ _ ↦ e) compD j k h

local notation "c" => compactRelativeDualityCyclesMap H P Q hP hi hB hinc hder hQ Y D hD i₀ h₀ hAmbient

/-- No choice of a second cocycle is required: the actual complementary term defines it. -/
theorem compactRelativeDualityCyclesMap_i (j k : ℕ) (h : j + k = m) :
    c j k h ≫ (L).iCycles k = (K).iCycles j ≫ (e h).toModuleIso.hom :=
  complementaryCyclesMap_i (K) (L) m boundedL (fun _ _ ↦ e) compD j k h

/-- The constructed cocycle represents the image under the existing actual relative duality isomorphism. -/
theorem compactRelativeDualityCyclesMap_homologyπ (j k : ℕ) (h : j + k = m) :
    c j k h ≫ (L).homologyπ k =
      (K).homologyπ j ≫
        (compactRelativeHomologyIsoCohomology H P Q hP hi hB hinc hder hQ Y D hD i₀ h₀ hAmbient j k h).hom :=
  complementaryCyclesMap_homologyπ (K) (L) m boundedK boundedL (fun _ _ ↦ e) compD j k h

end ClassicalFPP.LieCochain
