import AlgebraicFPP.Symplectic.SiegelQuotient
import AlgebraicFPP.Symplectic.SiegelPrincipalSections
import AlgebraicFPP.RelativeHighestSubquotient
import ClassicalFPP.SectionFiveQuaternionicBottomCartan

/-! Passage to the middle degree on the quaternionic Siegel Levi.
The fine module enters through a subquotient, including at singular
parameters. -/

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
private theorem relative_series_of_aligned
    {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P' : GKCoordinates (ℂ ⊗[ℝ] A) g} [P'.Presentation] {p q : ℕ}
    {F' : UnitarySignatureContext P' p q} (D' : UnitaryMatrixCoordinates F')
    (d : UnitaryBlockDatum p q)
    (f : Representations.{0} Q₂.leviPair → Representations.{0} P')
    (hf : ∀ {Z T}, Representations.IsSubquotient Z T →
      Representations.IsSubquotient (f Z) (f T))
    (W : Representations.{0} Q₁.leviPair) (Z : Representations.{0} Q₂.leviPair)
    (hZ : Z.IsIrreducible) (hs : Representations.IsSubquotient Z (U W))
    (hc : ∀ z : B₁, z * z = z → z = 0 ∨ z = 1)
    (baseWeight : C₁.Weight) (hW : ∃ τ ξ, C₁.IsLeviLowest W τ ξ ∧ baseWeight = ξ + C₁.noncompactShift)
    {φ : Module.Dual ℂ Q₁.C.h} (hχ : Q₁.HasLeviInfinitesimalCharacter W φ)
    (hl : ∃ σ, C₂.IsLeviLowest Z σ ((@id C₂.Weight baseWeight) - C₂.noncompactShift))
    (hq : ∃ V : Representations.{0} Q₁.leviPair,
      Representations.IsSubquotient W V ∧ D'.FullSeries d (f (U V))) :
    D'.InInducedSeries d (f Z) := by
  obtain ⟨V, hWV, hV⟩ := hq
  obtain ⟨τ, ξ, hτ, he⟩ := hW
  obtain ⟨σ, hσ⟩ := hl
  exact hV.constituent (hf (N.relative_subquotient_of_subquotient C₁ C₂ hc hZ hs
    hτ hσ (he.symm.trans (sub_add_cancel _ _).symm) hχ hWV))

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


set_option allowUnsafeReducibility true in
attribute [local irreducible] RelativeNormalizedInductionData.rightInductionFunctor
  quaternionicSiegelUnitaryModule siegelNestedData

set_option maxHeartbeats 465000 in
theorem siegel_series_of_aligned_types
    (hs : (Cu).RealizesBlockData)
    {d : UnitaryBlockDatum p q} (hd : d.IsValid)
    (hw : d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) (-(n : ℤ)))
    (W : Representations.{0} (R).leviPair) (Z : Representations.{0} (Q).leviPair)
    (hi : W.IsIrreducible) (hW : SiegelFineType α β ha hb i W)
    (hχ : ∃ lam, (R).HasLeviInfinitesimalCharacter W lam ∧
      SiegelBlocks.BlockCharacter d 0 (fun j ↦ (originalQuaternionicFullWeightBasis p q).repr lam j))
    (hsub : Representations.IsSubquotient Z ((I).obj W)) (hZ : Z.IsIrreducible)
    (hl : ∃ σ, (C).IsLeviLowest Z σ
      (@id (C).Weight (originalQuaternionicRowWeight p q α β) - (C).noncompactShift)) :
    (Cu).InInducedSeries d ((Y) Z) := by
  exact relative_series_of_aligned (P := P[p,q]) (Q₁ := R) (Q₂ := Q)
    (D := D[p,q]) (P' := originalQuaternionicSiegelPair p q)
    (F' := F) (p := p) (q := q) (N) (C₀) (C) (Cu) d (Y)
    (siegel_constituent α β ha hb i) W Z hZ hsub
    (quaternionicContentCompactLeviCoordinate_connected α β ha hb)
    (originalQuaternionicRowWeight p q α β) hW hχ.choose_spec.1 hl
    (siegel_principal_section α β ha hb i F hγ hs hd hw W hi hW hχ)

end ClassicalFPP.SectionFive
