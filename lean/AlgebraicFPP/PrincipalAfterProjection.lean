import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalAtWeight
import AlgebraicFPP.PrincipalImageStep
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

include K in
theorem principal_after_projection
    (hp : HasSignatureAction P) (he : ε ≤ 1) (hd : δ ≤ 1)
    (ha : Antitone α) (hb : Antitone β)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hz : ¬ ∀ i, contents α β ε δ i = 0)
    (laws : SplitOrdinaryCorrespondence) (ints : FinePrincipalIntegrals) :
    let u := realCoordinateWeightMap (e₀) (fun i ↦ contents α β ε δ (.inl i))
    C.ProjectedImageData X (T₀) μ (spinRows (e₀) α β) u
      (fun {B'} [CommRing B'] [HopfAlgebra ℂ B'] (U : ProperThetaStableParabolic P B')
        [U.ambientPair.Presentation] ξ y ↦ SpinZeroImages P U s (α := α) (β := β) ξ y)
      (fun ξ i ↦ ((e₁).repr ξ i).re) := by
  intro u
  refine C.image_data_of_parabolic (AxisReading s) _ ?_ _ ?_
  · intro B' _ _ U _ T I _ _ hg v hv
    exact principal_at_weight P hθ D U T hD K s hp he hd ha hb Λ hχ hz laws ints I hg v hv
  · exact (axis_reading_iff P hθ D Q C hD s _).mpr rfl

#print axioms principal_after_projection
end ClassicalFPP.SectionSeven
