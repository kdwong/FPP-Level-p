import SharedGK.Modules.Basic
import AlgebraicFPP.GradedCartan
import AlgebraicFPP.SpinFineImageSigns
import AlgebraicFPP.SpinProjectionSigns
import AlgebraicFPP.SignatureZeroImages
import AlgebraicFPP.SignatureWholeImages

/-! The normalized coordinates depend only on the embedded Cartan subalgebra. -/

set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 490000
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



local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "a₀" => signaturePlaneCoordinates (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "a₁" => signatureUnpairedCoordinates (Fin ε) (Fin a) (Fin δ) (Fin b)

/-- The unpaired coordinate is multiplied by the imaginary unit. -/
def AxisReading
    (s : PlaneSigns a b ε δ) (h : LieSubalgebra ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra
      (Fin ε) (Fin a) (Fin δ) (Fin b)))
    (v : Dual ℂ h → FullIndex a b ε δ → ℝ) : Prop :=
  ∃ c : h ≃ₗ[ℂ] (FullIndex a b ε δ → ℂ),
    (∀ X i, c X (.inl i) = (a₀) ((φ) X.val).val i) ∧
    (∀ X i, c X (.inr i) = Complex.I * (a₁) ((φ) X.val).val i) ∧
    v = fun ξ i ↦ ((s.fullBasis (Basis.ofEquivFun c).dualBasis).repr ξ i).re

theorem axis_reading_iff (v : Dual ℂ Q.C.h → FullIndex a b ε δ → ℝ) :
    AxisReading s Q.C.h v ↔ v = fun ξ i ↦ ((e₁).repr ξ i).re := by
  let c := signatureOriginalFullFunctionEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD
  constructor
  · rintro ⟨g, hp, hu, rfl⟩
    have h : g = c := by
      apply LinearEquiv.ext
      intro x
      funext i
      cases i with
      | inl i => exact hp x i
      | inr i => exact hu x i
    rw [h]
    rfl
  · intro hv
    exact ⟨c,fun _ _ ↦ rfl,fun _ _ ↦ rfl,hv⟩

#print axioms axis_reading_iff
end ClassicalFPP.SectionSeven
