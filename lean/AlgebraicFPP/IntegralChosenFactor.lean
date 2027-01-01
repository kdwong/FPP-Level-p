import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralRetainedTailWeight
import AlgebraicFPP.SignatureTailSummand
import AlgebraicFPP.Symplectic.SelectedParameter

/-! The integral covering factor of the actual selected Levi module, with its fine parameter. -/

set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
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

local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)
local notation "X₀" => Q.grading.val

local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD

open SectionSeven
variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
local notation "S₀" => Set.range (j₀)
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "θ₁" => signatureRealCartan (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "U" => block (φ) (S₀) (X₀)
local notation "U₁" => summandTangents Q (φ) (S₀)
local notation "A₁" => coordinate (U₁)
local notation "U₂" => summandTangents Q (φ) (S₀)ᶜ
local notation "A₂" => coordinate (U₂)
local notation "L₂" => block (φ) (S₀)ᶜ (X₀)
open CategoryTheory Langlands.LinearAlgebraicGroups SectionFour
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [Nonempty (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t))]

/-- The module lies in the restriction of the selected Levi module to
the indicated orthogonal summand. We retain the fine representative,
since the infinitesimal character alone records only a Weyl orbit. -/
inductive ChosenIntegralFactor (α : Weight a) (β : Weight b) (s : PlaneSigns a b ε δ)
    (ξ : Dual ℂ Q.C.h)
    {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    {P' : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] l₀)} [P'.Presentation]
    (γ : PairConjugation P') (Y : Representations.{0} P') : Prop where
  | of_selected (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
      (D : CompactWeightData P) (C : BottomLayerCartan D Q)
      (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
      {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X)
      (h23 : ABPTV.Theorem23Statement P)
      (hw : I.weight = integralRows (s.basis
        (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)) α β)
      (hv : C.fineParameter I h23 - Q.rhoU = ξ)
      {A' : Type} [CommRing A'] [HopfAlgebra ℝ A']
      {N : GKCoordinates (ℂ ⊗[ℝ] A') (L₂)} [N.Presentation]
      {γ₂ : PairConjugation N} {W : Representations.{0} N}
      (M : LeviCover (Q.leviPairConjugation C.realAdjoint) γ γ₂ (I.selectedLevi h23).inducing Y W)
      (irr : W.IsIrreducible)
      (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
      (hL : ∀ x y, (M.map.lie (x,y)).val = (e x).val + y.val)
      (hM : ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val) :
      ChosenIntegralFactor α β s ξ γ Y

end ClassicalFPP.SectionSix
