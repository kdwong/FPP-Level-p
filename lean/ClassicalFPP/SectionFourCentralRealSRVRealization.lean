import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.ExternalRealFineLanglandsQuotient
import ClassicalFPP.SymplecticRealWeightSpan
import ClassicalFPP.SectionFourCentralSRVRealization

/-! The same central representation with its dominant real SR--V parameter. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
  (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
  (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "I" => centralOriginalInductionGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "P" => originalSymplecticCartanPair n

private local instance (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    J.leviPair.Presentation := J.leviPresentation
private local instance (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    J.cartanPair.Presentation := J.cartanPresentation

/-- The real classification supplies a quotient onto the same X.
Both SR--V correspondence witnesses and the same real continuous parameter
are retained for the subsequent discrete-plane identification. -/
theorem centralOriginal_exists_real_srv_ordinary_quotient
    (hSRV : (I).RealLanglandsRealizationStatement)
    (h23 : ABPTV.Theorem23Statement (P))
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (delta : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction delta)
    (hdelta : (originalNativeCompactWeightData n).IsHighestWeight delta
      (originalNativeCompactWeight n (fun i ↦ (mu i : ℂ))))
    (psi : Module.Dual ℂ (originalNativeFullCartan n))
    (hpsi : HasInfinitesimalCharacter X.obj.lieAction
      ((originalLowestPositiveCartan n mu hmu).centralCharacter psi))
    (hreal : ∀ i, ((originalNativeFullWeightBasis n).repr psi i).im = 0) :
    let L := originalContentBottomLayerInput n mu hmu
      (central_signedContent_ne_zero s hpos mu hlen hform) X delta hX hlow hdelta
    ∃ J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T),
      (I).SameCompactRestrictions J ∧
      ∃ K : OrdinaryInduction.SRV.HalfRootData J,
        K.Proposition42ForwardStatement ∧ K.Theorem43QuotientStatement ∧
        ∃ gamma : Representations.{0} J.cartanPair,
          OrdinaryInduction.IsFineAt gamma ((G).lambda - (G).rhoU) ∧
          J.FineOccurs gamma (L.selectedLevi h23).lowestType ∧
          ∃ nu : Module.Dual ℂ (G).splitSpace, J.IsDominant nu ∧
            (∀ (H : (G).splitSpace) (H₀ : LieAlgebra.Symplectic.sp (Fin n) ℝ),
              H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (nu H).im = 0) ∧
            (∃ f : J.data.innerPrincipal gamma nu ⟶ (L.selectedLevi h23).inducing,
              Function.Surjective (Representations.linearMap f)) ∧
            OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation n) X)
              (J.data.ordinaryFrom (J.data.discreteCoefficient K.tau gamma) nu) := by
  let L := originalContentBottomLayerInput n mu hmu
    (central_signedContent_ne_zero s hpos mu hlen hform) X delta hX hlow hdelta
  obtain ⟨J, hJ, K, h42, h43, gamma, hg, hocc, nu, hnu, hnureal, f, hf⟩ :=
    hSRV h23 X L rfl psi hpsi
      (originalNativeFull_real_mem_rootSpan n mu hmu psi hreal)
  exact ⟨J, hJ, K, h42, h43, gamma, hg, hocc, nu, hnu, hnureal, ⟨f, hf⟩,
    h43 h23 X L rfl gamma hg nu hnu ⟨f, hf⟩⟩

end ClassicalFPP.SectionFour
