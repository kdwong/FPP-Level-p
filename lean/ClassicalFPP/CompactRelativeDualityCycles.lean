import ClassicalFPP.CompactRelativeHomologyDuality
import ClassicalFPP.ComplementaryCycles

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.LieCochain
universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [DecidableEq ι]
  (H : LieSubalgebra ℂ g) (P : PairCoordinates B g) (Q : PairCoordinates B H)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (Y : GKModule.{u} P)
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
local notation "Yt" => GKModule.tensorProduct
  (compactRelativeDualDeterminant H P Q hP hi hB hinc hder htrace) Y hB
local notation "K" => compactPairRelativeChainComplex H P Q hP hi hB (Yt)
local notation "L" => relativePairCochainComplex H P Q hP hi hB hinc hder Y hQ
local notation "e" => compactRelativeDualityTerm H P Q hP hi hB hinc hder hQ Y htrace D hD i₀ h₀

/-- Actual complementary determinant contraction sends compact relative cycles to relative cocycles. -/
def compactRelativeDualityCyclesMap (j k : ℕ) (h : j + k = m) : (K).cycles j ⟶ (L).cycles k := by
  have sectionExists := exists_compactRelativeSection H P Q hi hB hinc hder hQ integral hleft hunit
  let s := sectionExists.choose
  have hs := sectionExists.choose_spec
  exact complementaryCyclesMap (K) (L) m
    (relativePairCochain_isZero H P Q hP hi hB hinc hder hQ Y)
    (fun _ _ ↦ e)
    (fun _ _ ↦ compactRelativeDuality_d H P Q hP hi hB hinc hder hQ Y htrace D hD i₀ h₀ s
      (LinearMap.congr_fun hs.2.1) hs.1 (fun x ↦ (hs.2.2 x).trans (hAmbient (s x))))
    j k h

local notation "c" => compactRelativeDualityCyclesMap H P Q hP hi hB hinc hder hQ Y D hD i₀ h₀ hAmbient

/-- No choice of a second cocycle is required: the actual complementary term defines it. -/
theorem compactRelativeDualityCyclesMap_i (j k : ℕ) (h : j + k = m) :
    c j k h ≫ (L).iCycles k = (K).iCycles j ≫ (e h).toModuleIso.hom := by
  unfold compactRelativeDualityCyclesMap
  apply complementaryCyclesMap_i

/-- The constructed cocycle represents the image under the existing actual relative duality isomorphism. -/
theorem compactRelativeDualityCyclesMap_homologyπ (j k : ℕ) (h : j + k = m) :
    c j k h ≫ (L).homologyπ k =
      (K).homologyπ j ≫
        (compactRelativeHomologyIsoCohomology H P Q hP hi hB hinc hder hQ Y D hD i₀ h₀ hAmbient j k h).hom := by
  unfold compactRelativeDualityCyclesMap compactRelativeHomologyIsoCohomology
  apply complementaryCyclesMap_homologyπ

end ClassicalFPP.LieCochain
