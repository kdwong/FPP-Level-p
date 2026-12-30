import AlgebraicFPP.OrthogonalChosenComponent
import AlgebraicFPP.OrthogonalSummand

/-! Placement of a unitary factor given the two restrictions on the compact
Cartan. The ambient orthogonal realization and its summand are arbitrary. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven SectionThree SectionFour SectionFive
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

local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "e₁" => s.fullBasis (basis₁)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
variable {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
local notation "Z₀" => ABPTV.BottomLayerInput.selectedLevi I h23

open CompactFactor
variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
    (Φ : (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
    (V : Set J)
local notation "L₁" => block Φ V Q.grading.val
local notation "L₂" => block Φ Vᶜ Q.grading.val
local notation "U₁" => summandTangents Q Φ V
local notation "U₂" => summandTangents Q Φ Vᶜ
local notation "𝓣" => OrthogonalSummand Q Φ V C.realAdjoint (Z₀).inducing
local notation "𝓨" t:arg => ABPTV.inCoordinates (OrthogonalSummand.firstPresentation t)
  (OrthogonalSummand.Y t)

variable (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β)
  (hg : ∀ i, (s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
    P D hθ hD) i C.compactGrading).re = Sum.elim U.x U.y i)

include hg hα hβ in
theorem chosen_interval_at_summand
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hz : 0 < z) (hne : ∃ i, planeGrade α β ε δ t i = z)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : I.lowestType = μ) (hH : ABPTV.IsHermitian ρP X)
    (h₁ : ∀ i, (e₀).repr I.weight (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr I.weight (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (T : 𝓣) (f : (L₁) ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (hp : LiePlaneFactors C T.cover.map.lie (e₀) R.top R.bottom)
    (hf : ∀ H, f (T.cover.map.lie.symm (Q.leviPair.inclusion (C.tangent H))).1 =
      Matrix.diagonal (planeUnitaryDiagonal (e₀) R.top R.bottom H))
    {d : UnitaryBlockDatum p q} (hd : d.IsValid) (u : ℝ)
    (sel : UnitaryFactorSelection T.firstReal f u d hd (𝓨 T))
    (hw : d.lowestWeight = R.translatedWeight (e₀) (Z₀).lowestWeight u)
    (ψ : Dual ℂ Q.C.h)
    (hχ : d.LabelledCharacter (fun j ↦ ((e₁).repr (ψ - Q.rhoU) (R.fullIndex j)).re + u)) :
    R.Realized (e₀) X μ I.weight h23 T.first (fun i ↦ ((e₁).repr ψ i).re) :=
  chosen_interval_component P hθ D Q C hD s (R := R)
    (A₁ := coordinate (U₁)) (A₂ := coordinate (U₂)) (g₁ := L₁) (g₂ := L₂)
    (M := T.first) (N := T.second) (γ₁ := T.firstReal) (γ₂ := T.secondReal)
    (Y := 𝓨 T) (W := T.W) (X := X) (μ := μ) I h23 U hα hβ hg
    hε hδ hz hne hpos hμ hH h₁ h₂ T.cover T.firstCompact T.secondCompact
    (generated_connected (U₁)) (generated_connected (U₂))
    T.firstPresentation.injective T.secondPresentation.injective T.irreducible
    f hp hf hd u sel hw ψ hχ

end ClassicalFPP.SectionSix
