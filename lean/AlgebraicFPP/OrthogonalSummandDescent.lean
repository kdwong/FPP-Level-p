import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalIntervalLift
import ClassicalFPP.SectionFourProposition45Auxiliary

/-! Passage from the tensor factors of the orthogonal Levi to the
ordinary unitary group at the common translated lowest weight. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option Elab.async false
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)
local notation "X₀" => Q.grading.val

local notation "S₁" => intervalSupport (d₀)
local notation "L₁" => block (φ) (S₁) (X₀)
local notation "L₂" => block (φ) (S₁)ᶜ (X₀)
local notation "ho" => orthogonalCompactOpposite_involutive (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
local notation "F₁" => PairedLevel (opp) (S₁) (d₀) (1 : ℂ) (s.unitaryAxis R)
local notation "hdiag" => signature_paired_grading P hθ D Q C hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "e₁" => s.fullBasis (basis₁)


open SectionSeven SectionThree SectionFour
variable {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
local notation "Z₀" => ABPTV.BottomLayerInput.selectedLevi I h23
local notation "U₁" => CompactFactor.summandTangents Q (φ) (S₁)
local notation "U₂" => CompactFactor.summandTangents Q (φ) (S₁)ᶜ
local notation "A₁" => CompactFactor.coordinate (U₁)
local notation "A₂" => CompactFactor.coordinate (U₂)
local notation "f₁" e:arg => normalizedPlaneFactor P hθ D Q C hD s (R := R) e
local notation "𝓣" => OrthogonalSummand Q (φ) (S₁) C.realAdjoint (Z₀).inducing
local notation "𝓨" t:arg => ABPTV.inCoordinates (OrthogonalSummand.firstPresentation t)
  (OrthogonalSummand.Y t)

open CategoryTheory

variable {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℂ g']
  {P' : GKCoordinates (ℂ ⊗[ℝ] A') g'} [P'.Presentation]

variable (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β)
  (hg : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C.compactGrading).re = Sum.elim U.x U.y i)

attribute [local irreducible] normalizedPlaneFactor

set_option maxHeartbeats 1250000 in
include hg hα hβ in
theorem unitary_summand_descent (K : ABPTV.CompactRealization A₀)
    (hp : HasSignatureAction P) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (T : 𝓣) (E : F₁)
    {d : UnitaryBlockDatum p q} (hd : d.IsValid) (u : ℝ)
    (hw : d.lowestWeight = R.translatedWeight (e₀) (Z₀).lowestWeight u)
    {F : UnitarySignatureContext P' p q} (N : UnitaryMatrixCoordinates F)
    (hb : N.HasStandardCompactTypes) :
    PlaneUnitaryDescent T.firstReal (𝓨 T) (f₁ E) N d u :=
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)) :=
    FiniteDimensional.of_injective T.first.inclusion.toLinearMap T.firstPresentation.injective
  interval_cover_lowest P hθ D Q C hD s I h23 (R := R)
    («A₁» := A₁) («A₂» := A₂) (g₁ := L₁) (g₂ := L₂) (M := T.first) (N := T.second)
    (γ₁ := T.firstReal) (γ₂ := T.secondReal) (Y := 𝓨 T) (W := T.W)
    (P' := P') (F := F) (d := d) U hα hβ hg hε hδ hpos h₁ h₂
    T.cover T.firstCompact T.secondCompact (generated_connected (U₁)) (generated_connected (U₂))
    T.firstPresentation.injective T.secondPresentation.injective
    (f₁ E) (signature_plane_factors P hθ D Q C hD s (R := R) E T.cover.map.lie T.sum)
    (normalizedPlaneFactor_diagonal P hθ D Q C hD s (R := R) E T.cover.map.lie T.sum)
    hd u hw ((ABPTV.inCoordinates_simple T.firstPresentation T.Y).mp T.simple)
    (ABPTV.inCoordinates_hc T.firstPresentation T.Y) N hb
    (covering_of_plane_summand P hθ D Q C hD s (R := R) T E K hp N)

end ClassicalFPP.SectionSix
