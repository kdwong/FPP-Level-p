import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralSelectedFineSigns
import ClassicalFPP.SectionFourCentralCompensatedSigns
import ClassicalFPP.SectionFourCentralLinearLeviTransport
import ClassicalFPP.SectionFourCentralRealSRVRealization

/-! The discrete-series sign character of the same prescribed SR--V fine datum. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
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
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent mu)
local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "P" => originalSymplecticCartanPair n
local notation "PL" => centralOriginalOrdinaryLeviPair s hs hpos mu hmu hlen hform
local notation "rho" => centralOriginalCommonOrdinaryComplexRestriction s hs mu
local notation "iL" => centralOriginalCommonLeviComplexRestriction s hs mu
local notation "hc" => central_signedContent_ne_zero s hpos mu hlen hform
local notation "C" => originalContentBottomLayerCartan n mu hmu (hc)

private local instance (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    J.leviPair.Presentation := J.leviPresentation
private local instance (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    J.cartanPair.Presentation := J.cartanPresentation

/-- The SAME fine representation chosen by SR--V has the required
compensated character on exactly j actual ordinary line factors. The
proof uses the prescribed compact Levi type of the selected correspondent. -/
theorem centralOriginal_fine_hasLineCharacter
    (h23 : ABPTV.Theorem23Statement (P))
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (delta : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction delta)
    (hdelta : (originalNativeCompactWeightData n).IsHighestWeight delta
      (originalNativeCompactWeight n (fun i ↦ (mu i : ℂ))))
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (hcompact : (I).SameCompactRestrictions J)
    (K : OrdinaryInduction.SRV.HalfRootData J) (gamma : Representations.{0} J.cartanPair)
    (hgamma : OrdinaryInduction.IsFineAt gamma ((G).lambda - (G).rhoU))
    (hocc : let L := originalContentBottomLayerInput n mu hmu (hc) X delta hX hlow hdelta
      J.FineOccurs gamma (L.selectedLevi h23).lowestType) :
    let hpair : (PL) = J.leviPair := hcompact.1.symm
    ∃ S : Finset (centralOrdinaryLineIndices (n := n) s), S.card = j ∧
      J.HasLineCharacter (Fib)
        (centralLinearLeviCoordinatesAlong s hs hpos mu hmu hlen hform J hpair)
        K gamma (centralOrdinarySubsetSign s hs S) := by
  let L := originalContentBottomLayerInput n mu hmu (hc) X delta hX hlow hdelta
  let Z := L.selectedLevi h23
  obtain ⟨f, hf, hco⟩ := hocc
  have hinner : J.data.inner.parabolicData.compact.coordinate = (iL) := hcompact.2.2.2.1
  let Occ (r : B →ₐc[ℂ] T) : Prop :=
    (corestrictRationalComodule r.toCoalgHom Z.lowestType.action).coact.comp f =
      (f.rTensor T).comp gamma.coact
  have hcoL : Occ (iL) := Eq.mp (congrArg Occ hinner) hco
  have hshift : originalNativeCompactWeight n (fun i ↦ (mu i : ℂ)) =
      Z.lowestWeight + (C).noncompactShift := Z.weight_shift
  obtain ⟨S, hcard, hS⟩ := centralSelectedFine_residual_signs mu hmu hs hlen hform
    (hc) (C) Z.lowestType Z.lowestWeight Z.lowest.2.1 hshift
    J.cartanPair gamma ((G).lambda - (G).rhoU) hgamma f hf hcoL
  let Sign (r : O →ₐc[ℂ] T) : Prop :=
    ∀ p : T →ₐ[ℂ] ℂ,
      (∀ q : Fin (n - s), q.val < s →
        (centralOrdinaryComplexFiberCoefficient s hs q).map (p.comp r.toAlgHom) = 1) →
      ∀ v : gamma.V, atPoint p gamma.coaction v =
        p (r (centralOrdinarySubsetSign s hs S : O)) • v
  have hcartan : J.data.cartan.compact.coordinate = (rho) := hcompact.2.2.2.2
  have hS' : Sign J.data.cartan.compact.coordinate := Eq.mpr (congrArg Sign hcartan) hS
  have houter : J.data.outer.parabolicData.compact.coordinate =
      centralOriginalOrdinaryComplexRestriction s hs := hcompact.2.2.1
  let hpair : (PL) = J.leviPair := hcompact.1.symm
  exact ⟨S, hcard,
    centralLinearLevi_hasLineCharacter_of_residual s hs hpos mu hmu hlen hform
      J (centralLinearLeviCoordinatesAlong s hs hpos mu hmu hlen hform J hpair)
      (centralLinearLeviCoordinatesAlong_matrix s hs hpos mu hmu hlen hform J hpair)
      houter K gamma S hS'⟩

end ClassicalFPP.SectionFour
