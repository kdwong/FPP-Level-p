import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.SectionFourCentralSRVFineSigns

/-! The full positive-plane inducing assertion of Lemma 4.4. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open CategoryTheory
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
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
local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "P" => originalSymplecticCartanPair n
local notation "PL" => centralOriginalOrdinaryLeviPair s hs hpos mu hmu hlen hform
local notation "C0" => centralLinearLeviCoordinates s hs hpos mu hmu hlen hform

private local instance (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    J.leviPair.Presentation := J.leviPresentation
private local instance (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    J.cartanPair.Presentation := J.cartanPresentation

set_option maxHeartbeats 1950000 in
/-- The real SR--V realization retains both quotient maps at a single
continuous parameter. The ordinary datum has the prescribed discrete planes
and signs, and the inner principal series maps onto the selected fine Levi
module for the same original representation. -/
theorem centralPlaneInducingDatum_and_fineLevi_of_srv
    (h23 : ABPTV.Theorem23Statement (P))
    (hSRV : (I).RealLanglandsRealizationStatement)
    (hclass : ∀ J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T),
      OrdinaryInduction.SRV.InductionGeometry.LinearDiscreteSeriesClassificationStatement
        (O₀ := centralOriginalOrdinaryCompactCoordinateAlgebra s hs) (Fib) J)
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
      ∃ (Z : Representations.{0} J.leviPair)
        (S : Finset (centralOrdinaryLineIndices (n := n) s))
        (nu : Module.Dual ℂ (G).splitSpace),
        S.card = j ∧ J.IsDominant nu ∧
        (∀ (H : (G).splitSpace) (H₀ : LieAlgebra.Symplectic.sp (Fin n) ℝ),
          H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (nu H).im = 0) ∧
        Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
          (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (PL) (C0))
          (C0).compact (centralOrdinarySubsetSign s hs S)) ∧
        OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation n) X)
          (J.data.ordinaryFrom Z nu) ∧
        (∀ H : (G).splitSpace, ((G).lambda - (G).rhoU) H.val = 0) ∧
        ∃ gamma : Representations.{0} J.cartanPair,
          OrdinaryInduction.IsFineAt gamma ((G).lambda - (G).rhoU) ∧
          J.FineOccurs gamma (L.selectedLevi h23).lowestType ∧
          ∃ q : J.data.innerPrincipal gamma nu ⟶ (L.selectedLevi h23).inducing,
            Function.Surjective (Representations.linearMap q) := by
  obtain ⟨J, hJ, K, h42, h43, gamma, hg, hocc, nu, hnu, hnureal, hinner, hquot⟩ :=
    centralOriginal_exists_real_srv_ordinary_quotient s hs hpos mu hmu hlen hform
      hSRV h23 X delta hX hlow hdelta psi hpsi hreal
  let hpair : (PL) = J.leviPair := hJ.1.symm
  let coordinates := centralLinearLeviCoordinatesAlong s hs hpos mu hmu hlen hform J hpair
  obtain ⟨S, hcard, hline⟩ := centralOriginal_fine_hasLineCharacter s hs hpos mu hmu hlen hform
    h23 X delta hX hlow hdelta J hJ K gamma hg hocc
  have hdiscrete := hclass J coordinates
    (centralLinearLeviCoordinatesAlong_parameter s hs hpos mu hmu hlen hform J hpair)
    (centralLinearLeviCoordinatesAlong_cartan_diagonal s hs hpos mu hmu hlen hform J hpair)
    K h42 gamma hg (centralOrdinarySubsetSign s hs S)
    (centralOrdinarySubsetSign_square s hs S) hline
  have hplane : OrdinaryInduction.LinearLeviCoordinates.plane (Fib) J.leviPair coordinates =
      OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (PL) (C0) :=
    funext (centralLinearLeviCoordinatesAlong_plane s hs hpos mu hmu hlen hform J hpair)
  have hcompact : coordinates.compact = (C0).compact :=
    funext (centralLinearLeviCoordinatesAlong_compact s hs hpos mu hmu hlen hform J hpair)
  rw [hplane, hcompact] at hdiscrete
  exact ⟨J, hJ, J.data.discreteCoefficient K.tau gamma, S, nu,
    hcard, hnu, hnureal, hdiscrete, hquot,
    OrdinaryInduction.SRV.fine_parameter_split_zero J K h42, gamma, hg, hocc, hinner⟩

/-- The positive-plane case of Lemma 4.4, obtained from the joint
ordinary and fine-Levi quotient realization. -/
theorem centralPlaneInducingDatum_of_srv
    (h23 : ABPTV.Theorem23Statement (P))
    (hSRV : (I).RealLanglandsRealizationStatement)
    (hclass : ∀ J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T),
      OrdinaryInduction.SRV.InductionGeometry.LinearDiscreteSeriesClassificationStatement
        (O₀ := centralOriginalOrdinaryCompactCoordinateAlgebra s hs) (Fib) J)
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
    CentralPlaneInducingDatum hs hpos mu hmu hlen hform X := by
  obtain ⟨J, hJ, Z, S, nu, hcard, hnu, hnureal, hdiscrete, hquot, _⟩ :=
    centralPlaneInducingDatum_and_fineLevi_of_srv s hs hpos mu hmu hlen hform
      h23 hSRV hclass X delta hX hlow hdelta psi hpsi hreal
  exact ⟨J, hJ, Z, S, nu, hcard, hnu, hnureal, hdiscrete, hquot⟩

end ClassicalFPP.SectionFour
