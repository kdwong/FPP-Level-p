import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTailWeight
import AlgebraicFPP.SignatureTailSummand
import AlgebraicFPP.Symplectic.SelectedParameter

/-! The orthogonal ideal and the product covering, with the inducing object fixed. -/

noncomputable section
set_option Elab.async false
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

inductive IsOrthogonalFactor (Z : Representations.{0} Q.leviPair)
    {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    {P' : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] l₀)} [P'.Presentation]
    (γ : PairConjugation P') (Y : Representations.{0} P') : Prop where
  | intro {Γ : PairConjugation Q.leviPair}
      {A' : Type} [CommRing A'] [HopfAlgebra ℝ A']
      {N : GKCoordinates (ℂ ⊗[ℝ] A') (L₂)} [N.Presentation]
      {γ₂ : PairConjugation N} {W : Representations.{0} N}
      (M : LeviCover Γ γ γ₂ Z Y W)
      (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
      (hL : ∀ x y, (M.map.lie (x,y)).val = (e x).val + y.val)
      (hM : ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val) :
      IsOrthogonalFactor Z γ Y

end ClassicalFPP.SectionSix
