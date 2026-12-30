import AlgebraicFPP.OrthogonalInducedPlacement
import AlgebraicFPP.FineParameter

/-! A single relative unitary induction gives the full family of
first-level positions on the selected interval. -/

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
local notation "j₁" => intervalInclusion P hθ D Q C hD
local notation "ψ₁" => C.fineParameter I h23
local notation "v₁" => (fun i ↦ ((e₁).repr (ψ₁) i).re)

/-- The representation on the summand of grade one belongs to the
unitary series with the indicated lowest weight and split labels.
Both the infinitesimal character and the compact weight are measured
before the radical translation. -/
def IntervalSeries (R : GradedRows α β ε δ t z p q) : Prop :=
  ∀ E : PairedLevel (opp) (S₁) (d₀) (1 : ℂ) (s.unitaryAxis R),
    ∃ (d : UnitaryBlockDatum p q) (_hd : d.IsValid) (u : ℝ),
      InducedUnitarySummand (normalizedPlaneFactor P hθ D Q C hD s (R := R) E)
        (j₁) (Z₀).inducing u d ∧
      d.lowestWeight = R.translatedWeight (e₀) (Z₀).lowestWeight u ∧
      d.LabelledCharacter (fun j ↦ ((e₁).repr ((ψ₁) - Q.rhoU) (R.fullIndex j)).re + u)

theorem realized_of_interval_series [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
    (hz : 0 < z) (hne : ∃ i, planeGrade α β ε δ t i = z)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : I.lowestType = μ) (hH : ABPTV.IsHermitian ρP X)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (U : PositiveInterval α β ε δ t R.top R.bottom)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim U.x U.y i)
    (hs : IntervalSeries P hθ D Q C hD s I h23 R) :
    ∃ (A₁' g₁ : Type) (_ : CommRing A₁') (_ : HopfAlgebra ℝ A₁') (_ : LieRing g₁)
      (_ : LieAlgebra ℂ g₁) (M : GKCoordinates (ℂ ⊗[ℝ] A₁') g₁) (_ : M.Presentation),
      R.Realized (e₀) X μ I.weight h23 M (v₁) := by
  have E := signature_interval_level P hθ D Q C hD s (R := R) U hα hβ hg
  obtain ⟨d,hd,u,h,hw,hχ⟩ := hs E
  obtain ⟨T,hT⟩ := signature_induced_component P hθ D Q C hD s I h23 (R := R)
    U hα hβ hg K hp hε hδ hz hne hpos hμ hH h₁ h₂ E hd u h hw (ψ₁) hχ
  exact ⟨_,_,_,_,_,_,T.first,T.firstPresentation,hT⟩

end ClassicalFPP.SectionSix
