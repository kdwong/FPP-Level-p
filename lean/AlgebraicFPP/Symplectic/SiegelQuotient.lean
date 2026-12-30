import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.NestedQuotient
import AlgebraicFPP.Symplectic.SeriesQuotient
import AlgebraicFPP.Symplectic.SiegelSeries

/-! Relative induction of a principal series quotient in the Siegel Levi. -/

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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

section RelativeSeries

open CategoryTheory
variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  {D : CompactWeightData P} (C₁ : BottomLayerCartan D Q₁) (C₂ : BottomLayerCartan D Q₂)

local notation "R" => N.relative
local notation:max "U" W:arg =>
  ((R).rightInductionFunctor Q₂.levi_preservesBracket (R).degree).obj W


include C₁ C₂ in
private theorem relative_series_of_surjection
    {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P' : GKCoordinates (ℂ ⊗[ℝ] A) g} [P'.Presentation] {p q : ℕ}
    {F' : UnitarySignatureContext P' p q} (D' : UnitaryMatrixCoordinates F')
    (d : UnitaryBlockDatum p q)
    (f : Representations.{0} Q₂.leviPair → Representations.{0} P')
    (hf : ∀ {Z T}, Representations.IsSubquotient Z T →
      Representations.IsSubquotient (f Z) (f T))
    (W : Representations.{0} Q₁.leviPair) (Z : Representations.{0} Q₂.leviPair)
    (hZ : Z.IsIrreducible) (hs : Representations.IsSubquotient Z (U W))
    (hq : ∃ (V : Representations.{0} Q₁.leviPair) (π : V ⟶ W),
      Function.Surjective (Representations.linearMap π) ∧ D'.FullSeries d (f (U V))) :
    D'.InInducedSeries d (f Z) := by
  obtain ⟨V, π, hπ, hV⟩ := hq
  exact hV.constituent (hf (N.relative_subquotient_of_quotient C₁ C₂ hZ π hπ hs))

end RelativeSeries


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

/-- A surjection on the fine Levi such that the source induces to the
prescribed standard module on the Siegel Levi. -/
def SiegelPrincipalQuotients : Prop :=
  let w : Module.Dual ℂ (D[p,q]).h := originalQuaternionicContentWeight p q α β
  let b := originalQuaternionicFullWeightBasis p q
  ∀ d : UnitaryBlockDatum p q, d.IsValid →
    d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) (-(n : ℤ)) →
    ∀ (W : Representations.{0} (R).leviPair),
    (InLeviAdmissiblePacket (C₀) (w - (R).rhoU.comp (C₀).includeCompact) W ∧
      SiegelFineType α β ha hb i W) →
    (∃ lam, (R).HasLeviInfinitesimalCharacter W lam ∧
      SiegelBlocks.BlockCharacter d 0 (fun j ↦ b.repr lam j)) →
    ∃ (V : Representations.{0} (R).leviPair) (π : V ⟶ W),
      Function.Surjective (Representations.linearMap π) ∧
      (Cu).FullSeries d ((Y) ((I).obj V))

private local instance : CommRing (quaternionicSiegelCompactLeviCoordinateAlgebra p q) := inferInstance
private local instance : Algebra ℂ (quaternionicSiegelCompactLeviCoordinateAlgebra p q) := inferInstance
private local instance : Module ℂ (quaternionicSiegelCompactLeviCoordinateAlgebra p q) := Algebra.toModule
private local instance : HopfAlgebra ℂ (quaternionicSiegelCompactLeviCoordinateAlgebra p q) := inferInstance
private local instance : LieRing (quaternionicSiegelComplexLie p q) := inferInstance
private local instance : LieAlgebra ℂ (quaternionicSiegelComplexLie p q) := inferInstance

theorem siegel_constituent {Z T : Representations.{0} (Q).leviPair}
    (hs : Representations.IsSubquotient Z T) : Representations.IsSubquotient ((Y) Z) ((Y) T) :=
  coordinate_subquotient (Q).leviPair (originalQuaternionicSiegelPair p q)
    (quaternionicSiegelCompactHopfEquiv p q).toBialgHom
    (quaternionicSiegelLeviLieEquiv p q α β ha hb i).toLieHom
    (quaternionicSiegelPairComparison_inclusion p q α β ha hb i)
    (quaternionicSiegelPairComparison_adjoint p q α β ha hb i)
    (compactUnitaryFactor_pointsSeparate p q) hs

set_option allowUnsafeReducibility true in
attribute [local irreducible] RelativeNormalizedInductionData.rightInductionFunctor
  quaternionicSiegelUnitaryModule siegelNestedData

set_option maxHeartbeats 420000 in
theorem SiegelPrincipalQuotients.relative
    (h : SiegelPrincipalQuotients α β ha hb i F hγ) :
    SiegelRelativeSeries α β ha hb i F hγ :=
  fun d hd hw W Z hW hχ hs hZ ↦
    relative_series_of_surjection (P := P[p,q]) (Q₁ := R) (Q₂ := Q)
      (D := D[p,q]) (P' := originalQuaternionicSiegelPair p q)
      (F' := F) (p := p) (q := q) (N) (C₀) (C) (Cu) d (Y)
      (siegel_constituent α β ha hb i) W Z hZ hs.1 (h d hd hw W hW hχ)

end ClassicalFPP.SectionFive
