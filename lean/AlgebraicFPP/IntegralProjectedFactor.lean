import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralProjectedPair
import AlgebraicFPP.PlaneSelectedRelative
import AlgebraicFPP.PlaneOrthogonalRestriction
import AlgebraicFPP.PlaneOrthogonalFactor
import AlgebraicFPP.SignatureTailSummand
import AlgebraicFPP.Symplectic.SelectedParameter

/-! The two Cartan parameters on the simple ideal of the intermediate Levi. -/

set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 395000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local irreducible] SectionFour.RelativeNormalizedInductionData.rightInductionFunctor
open CompactFactor
attribute [local irreducible] ABPTV.BottomLayerInput.selectedLevi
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

open SectionSeven
variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)
open CategoryTheory Langlands.LinearAlgebraicGroups SectionFour
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [Nonempty (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t))]
variable {α : Weight a} {β : Weight b} (s : PlaneSigns a b ε δ)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (h23 : ABPTV.Theorem23Statement P) (I : ABPTV.BottomLayerInput C X)
local notation "ec" => s.basis (basis₀)
local notation "Z" => I.selectedLevi h23

theorem IsOrthogonalFactor.integral_projection
    {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    {P' : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] l₀)} [P'.Presentation]
    {γ : PairConjugation P'} {Y : Representations.{0} P'}
    (u : Fin a ⊕ Fin b → ℝ) (ha : I.lambdaA = realCoordinateWeightMap (ec) u)
    (hreal : C.fineParameter I h23 - Q.rhoU ∈ Q.C.rootSystem.rootSpan ℝ)
    (H : IsOrthogonalFactor P Q hr ht (Z).inducing γ Y) :
    ∃ V : RestrictedModule (ℂ ⊗[ℝ] (l₀)),
        V.IsMultiple Y ∧
        IntegralProjectedPair (s.tail hr ht) V (fun i ↦ u (tailSlots hr ht i))
          (fun i ↦ ((s.fullBasis (signatureOriginalFullCartanDualBasis
            (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)).repr
              (C.fineParameter I h23) (tailCoordinates hr ht i)).re) := by
  have hs₁ := C.selected_relative I h23
  obtain ⟨e,L,hL,hM,hY⟩ := IsOrthogonalFactor.restriction P Q hr ht (Z).irreducible.1 H
  have pair := IntegralProjectedPair.summand P hθ D Q C hD (X := X) I h23
      hs₁ s u ha hreal hr ht e L hL hM
  exact ⟨_,hY,pair⟩

#print axioms IsOrthogonalFactor.integral_projection
end ClassicalFPP.SectionSix
