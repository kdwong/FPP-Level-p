import AlgebraicFPP.OrthogonalPlaneCover
import AlgebraicFPP.OrthogonalSummand
import AlgebraicFPP.OrdinaryUnitaryComparison
import AlgebraicFPP.UnitaryLieSelection

/-! The actual irreducible Harish-Chandra constituent on the generated
compact factor inherits the unitary signature theorem with the common
translation of its weights. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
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

open IsotropicRescaling
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "w₀" => signatureLength (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "σ" => complexificationConjugation
  (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))
local notation "θ" => complexificationLieEquiv P.theta

open SectionFour Matrix
local notation "f₁" E:arg => normalizedPlaneFactor P hθ D Q C hD s (R := R) E
local notation "y₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "y₂" => (fun j : Fin q ↦ finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q))
local notation "j₀" => s.unitaryAxis R
local notation "c₁" => ((c₀) ∘ (j₀))
local notation "U₁" => CompactFactor.summandTangents Q (φ) (S₁)
local notation "A₁" => CompactFactor.coordinate (U₁)
local notation "B₁" => ℂ ⊗[ℝ] A₁
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (B₁)
local notation "r₁" => CompactFactor.restrict (U₁)
open ABPTV RationalComodule
open SectionSeven

local notation "Y₁" t:arg =>
  ABPTV.inCoordinates (OrthogonalSummand.firstPresentation t) (OrthogonalSummand.Y t)

attribute [local irreducible] normalizedPlaneFactor

theorem normalizedPlaneFactor_selection {Z : Representations.{0} Q.leviPair}
    (T : OrthogonalSummand Q (φ) (S₁) C.realAdjoint Z)
    (E : F₁) (K : CompactRealization A₀)
    (hp : HasSignatureAction P)
    (u : ℝ) {d : UnitaryBlockDatum p q} (hd : d.IsValid)
    (h : OrdinaryUnitaryComparison (f₁ E) u d hd (Y₁ T)) :
    UnitaryFactorSelection T.firstReal (f₁ E) u d hd (Y₁ T) := by
  obtain ⟨A',g',i,j,k,l,P',R₀,F,N,std,inputs,hm,ht⟩ := h
  letI : P'.Presentation := R₀
  letI : T.first.Presentation := T.firstPresentation
  have hcover := normalizedPlaneFactor_cover (P' := P') P hθ D Q C hD s
    (R := R) E K hp
  refine (hcover T.first T.inclusion T.firstReal T.conjugation N).elim fun L he ↦ ?_
  have hs := (ABPTV.inCoordinates_simple T.firstPresentation T.Y).mp T.simple
  exact N.selection_of_lie_comparison (f₁ E) u d (Y₁ T) hs hd std inputs hm L he
    (generated_connected (U₁)) T.firstCompact ht

end ClassicalFPP.SectionSix
