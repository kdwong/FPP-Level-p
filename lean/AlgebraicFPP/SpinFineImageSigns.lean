import AlgebraicFPP.ProjectedImageData
import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourProposition45Auxiliary
import AlgebraicFPP.SpinProjectionSigns
import AlgebraicFPP.SignatureZeroImages
import AlgebraicFPP.SignatureWholeImages

/-! The parameter on the selected Cartan. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 475000
set_option Elab.async false
set_option cleanup.letToHave false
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

include K hpos in
/-- The image condition on a projected parabolic determines the ordinary
series on its zero block. Here the function of the full parameter is
arbitrary. -/
theorem spin_zero_of_projected_images
    (hp : HasSignatureAction P) (R : SpinTorus D (B₀))
    (he : ε ≤ 1) (hd : δ ≤ 1) (ha : Antitone α) (hb : Antitone β)
    {J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))}
    (Λ : J.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hz : ¬ ∀ i, contents α β ε δ i = 0)
    (v : Dual ℂ Q.C.h → FullIndex a b ε δ → ℝ)
    (images : C.ProjectedImageData X (T₀) μ (spinRows (e₀) α β)
      (realCoordinateWeightMap (e₀) (fun i ↦ contents α β ε δ (.inl i)))
      (fun {B'} [CommRing B'] [HopfAlgebra ℂ B'] (U : ProperThetaStableParabolic P B')
        [U.ambientPair.Presentation] ξ y ↦ SpinZeroImages P U s (α := α) (β := β) ξ y) v)
    (ψ : Dual ℂ Q.C.h)
    (sel : C.SelectedAtProjection X (T₀) μ (spinRows (e₀) α β)
      (realCoordinateWeightMap (e₀) (fun i ↦ contents α β ε δ (.inl i))) ψ) :
    OrientedZeroSeries (e₀) X μ (T₀) α β ε δ (v ψ) := by
  proof_checkpoint "spin fine: transfer"
  refine C.of_projected_image_data (X := X) (h23 := T₀) (μ := μ)
    (w := spinRows (e₀) α β) (u := realCoordinateWeightMap (e₀)
      (fun i ↦ contents α β ε δ (.inl i)))
    (OrientedZeroSeries (e₀) X μ (T₀) α β ε δ)
    (fun {B'} [CommRing B'] [HopfAlgebra ℂ B'] (U : ProperThetaStableParabolic P B')
      [U.ambientPair.Presentation] ξ y ↦ SpinZeroImages P U s (α := α) (β := β) ξ y)
    ?_ v images sel
  proof_checkpoint "spin fine: original signature"
  intro B' _ _ U ρU T I ht hw hg y H
  checked_auxiliary =>
    have result := signature_zero_of_images (v := y) (X := X) (μ := μ)
      P hθ D U T hD s (T₀) I K hp R hpos ha hb he hd ht hw hz hg Λ hχ (@H)
    proof_checkpoint "spin fine: result"
    exact result

end ClassicalFPP.SectionSeven
