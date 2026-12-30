import AlgebraicFPP.Symplectic.SiegelMatchedBlocks
import AlgebraicFPP.Symplectic.BlockPrincipalQuotient
import AlgebraicFPP.Symplectic.RelativeBlockInduction
import AlgebraicFPP.Symplectic.RelativeBlockDegree
import AlgebraicFPP.Symplectic.SiegelQuotient

/-! From the minimal principal series on the fine Levi to the prescribed
cohomologically induced module on the Siegel Levi. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxHeartbeats 1550000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
open CategoryTheory

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal


variable {p q : ℕ} (α : Weight p) (β : Weight q)
    (ha : Antitone α) (hb : Antitone β) (i : Fin p ⊕ Fin q)
    (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
    (hγ : F.conjugation = quaternionicSiegelUnitaryConjugation p q α β ha hb i)
local notation "Cu" => siegelMatrixCoordinates p q α β ha hb i F hγ
local notation "R" => quaternionicContentProperParabolic α β ha hb i
local notation "C₀" => quaternionicContentBottomLayerCartan α β ha hb i
local notation "C" => quaternionicSiegelBottomLayerCartan α β ha hb i
local notation "Q" => quaternionicSiegelProperParabolic p q α β ha hb i
local notation "n" => (p + q + 1 : ℕ)
local notation "χ" => quaternionicSiegelDeterminantCharacter p q (n)
local notation "Y" => quaternionicSiegelUnitaryModule p q α β ha hb i

local notation "N" => siegelNestedData α β ha hb i
local notation "I" => (N).relative.rightInductionFunctor (Q).levi_preservesBracket (N).relative.degree

/-- The Langlands quotient assertion for the minimal principal series
of the fine Levi, in the block coordinates determined by the datum. -/
def FineLanglandsQuotients : Prop :=
  let w : Module.Dual ℂ (D[p,q]).h := originalQuaternionicContentWeight p q α β
  let b := originalQuaternionicFullWeightBasis p q
  ∀ d : UnitaryBlockDatum p q, d.IsValid →
    d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) (-(n : ℤ)) →
    ∀ (W : Representations.{0} (R).leviPair),
    (InLeviAdmissiblePacket (C₀) (w - (R).rhoU.comp (C₀).includeCompact) W ∧
      SiegelFineType α β ha hb i W) →
    (∃ lam, (R).HasLeviInfinitesimalCharacter W lam ∧
      SiegelBlocks.BlockCharacter d 0 (fun j ↦ b.repr lam j)) →
    ∀ {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
      (U : (Cu).BlockInductionCoordinates d B D)
      (r : U.RelativeCoordinates (N).relative (siegel_identifies α β ha hb i)),
      U.PrincipalQuotient (r.on_levi.pull U.leviPairPresentation.separates W)

set_option allowUnsafeReducibility true in
attribute [local irreducible] RelativeNormalizedInductionData.rightInductionFunctor
  siegelNestedData

theorem FineLanglandsQuotients.principal
    (h : FineLanglandsQuotients α β ha hb i F hγ)
    (hs : (Cu).RealizesBlockData) :
    SiegelPrincipalQuotients α β ha hb i F hγ :=
  fun d hd hw W hW hχ ↦ (hs d hd).2.2.elim fun B hb' ↦
    hb'.elim fun D hD' ↦ hD'.elim fun hB hB' ↦ hB'.elim fun hD hD'' ↦
    hD''.elim fun hBH hBH' ↦ hBH'.elim fun hDH hDH' ↦ by
      letI := hB
      letI := hD
      letI := hBH
      letI := hDH
      refine hDH'.elim fun U _ ↦ ?_
      let r := Classical.choice
        (siegel_relative_coordinates α β ha hb i hd hw («C» := Cu) rfl rfl U)
      refine (r.lift_quotient U.leviPairPresentation.separates W
        (h d hd hw W hW hχ U r)).elim fun V hV ↦ ?_
      refine hV.elim fun π hπ ↦ ?_
      exact ⟨V,π,hπ.1,r.full_series (compactUnitaryFactor_pointsSeparate p q)
        U.leviPairPresentation.separates (Q).levi_preservesBracket V (r.degree hd) hπ.2⟩

end ClassicalFPP.SectionFive
