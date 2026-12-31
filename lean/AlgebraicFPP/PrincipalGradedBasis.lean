import SharedGK.Modules.Basic
import AlgebraicFPP.GradedCartan
import AlgebraicFPP.SpinFineImageSigns
import AlgebraicFPP.SpinProjectionSigns
import AlgebraicFPP.SignatureZeroImages
import AlgebraicFPP.SignatureWholeImages

/-! Regrading the ambient Cartan twice preserves all the projective coordinates. -/

set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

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
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

open ClassicalFPP.SectionThree

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)

open SectionFour CompactFactor CategoryTheory

variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "T₀" => ABPTV.theorem23 P


theorem basis_after_grading (z : C.Weight) (hz : C.Dominant (fun _ ↦ True) z) (hn : z ≠ 0) :
    signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
      P hθ D (C.projectedParameterParabolic z hz hn) (C.atWeight z hz hn) hD = (basis₁) := by
  let Q' := C.projectedParameterParabolic z hz hn
  have e : signatureOriginalFullFunctionEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q'
      (C.atWeight z hz hn) hD =
      signatureOriginalFullFunctionEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD := by
    apply LinearEquiv.ext
    intro t
    funext i
    cases i <;> rfl
  exact congrArg (fun c : Q.C.h ≃ₗ[ℂ] (FullIndex a b ε δ → ℂ) ↦
    (Basis.ofEquivFun c).dualBasis) e

#print axioms basis_after_grading
end ClassicalFPP.SectionSeven
