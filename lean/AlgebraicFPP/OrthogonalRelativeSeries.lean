import AlgebraicFPP.InducedFromPlaneDescent
import ClassicalFPP.SectionFourProposition45Auxiliary
import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.OrthogonalCompatibleSummand
import AlgebraicFPP.OrthogonalSummandDescent
import AlgebraicFPP.InducedFromShift
import AlgebraicFPP.OrthogonalIntervalParameters
import AlgebraicFPP.OrthogonalIntervalSeries

/-! The ordinary constituent on the selected planes determines the required labelled series. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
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


local notation "j₁" => intervalInclusion P hθ D Q C hD
local notation "ψ₁" => C.fineParameter I h23
local notation "c₀" => fullPlaneContent α β ε δ t

variable {F : UnitarySignatureContext P' p q} (N : UnitaryMatrixCoordinates F)

/-- Relative induction on the chosen summand, for the descended lowest
type and the prescribed character of every block. -/
def PlaneInduction (R : GradedRows α β ε δ t z p q) : Prop :=
  ∀ (T : 𝓣) (_ : T.CompatibleComplement) (E : PairedLevel (opp) (S₁) (d₀) (1 : ℂ) (s.unitaryAxis R))
    (d : UnitaryBlockDatum p q) (_ : d.IsValid) (u : ℝ),
    d.lowestWeight = R.translatedWeight (e₀) (Z₀).lowestWeight u →
    d.LabelledCharacter (fun j ↦ ((e₁).repr ((ψ₁) - Q.rhoU) (R.fullIndex j)).re + u) →
    ∀ (π : PairCover F.conjugation T.firstReal) (Y : Representations.{0} P'),
      (∀ x, N.lie (π.lie x) = normalizedPlaneFactor P hθ D Q C hD s (R := R) E x) →
      Y.IsIrreducible → Y.IsHarishChandra → F.IsLowestOnModule Y d.lowestWeight →
      ∀ χ : PairCharacter T.first, χ.differential = N.shiftTrace π u →
        χ.IsUnitary T.firstReal → (π.shifted χ Y ≅ (𝓨 T)) → N.InInducedSeries d Y

set_option maxHeartbeats 2400000 in
include hg hα hβ in
theorem interval_series_of_relative_induction [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hz : 0 < z) (hne : ∃ i, planeGrade α β ε δ t i = z)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (std : N.IsStandard) (cls : N.SummandRules)
    (hs : SymmetricDifferences (c₀) (fun i ↦ ((e₁).repr (ψ₁) i).re - (c₀) i))
    (ha : PlaneInduction P hθ D Q C hD s I h23 N R) :
    IntervalSeries P hθ D Q C hD s I h23 R := by
  intro E
  proof_checkpoint "orthogonal series: interval datum"
  have dataI := interval_unitary_datum P hθ D Q C hD s I h23 (R := R)
    U hα hβ hg hε hδ hz hne h₁ h₂ (ψ₁) hs
  refine dataI.elim fun d hdu ↦ hdu.elim fun u hdata ↦ ?_
  have hd := hdata.1
  have hw := hdata.2.1
  have hχ := hdata.2.2
  proof_checkpoint "orthogonal series: interval summand"
  have sumI := (signatureIntervalCut P hθ D Q C hD).compatible_summand K
    C.realAdjoint C.ambientConnected (Z₀).inducing (Z₀).irreducible (Z₀).harishChandra
  refine sumI.elim fun T hT ↦ ?_
  proof_checkpoint "orthogonal series: receiving descent"
  have hdesc :=
    unitary_summand_descent P hθ D Q C hD s I h23 (R := R)
      U hα hβ hg K hp hε hδ hpos h₁ h₂ T E hd u hw N std.1
  have hj (x : L₁) : T.cover.map.lie (x,0) = (j₁) x := by
    apply Subtype.ext
    rw [T.sum]
    exact add_zero _
  proof_checkpoint "orthogonal series: summand in the cover"
  exact ⟨d,hd,u,T.cover.induced_of_descent (f₁ E) (j₁) hj T.irreducible.1
    N std cls u d hdesc (ha T hT E d hd u hw hχ),hw,hχ⟩

end ClassicalFPP.SectionSix
