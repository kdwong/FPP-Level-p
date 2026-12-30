import AlgebraicFPP.SpinFineImageSigns
import AlgebraicFPP.SpinProjectionSigns
import AlgebraicFPP.SignatureZeroImages
import AlgebraicFPP.SignatureWholeImages

/-! Ordinary images on the original signature and the retained signature. -/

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

/-- The ordinary image assumptions for the whole group and for the
retained summand. Outside these two cases the exceptional mixed plane
is the only remaining ordinary induction. -/
def SpinProjectionImages (α : Weight a) (β : Weight b) (X : HC.{0} ρP.pair)
    (μ : CompactType A₀) (Λ : Q.C.DominantRealParameter) : Prop :=
  let u := realCoordinateWeightMap (e₀) (fun i ↦ contents α β ε δ (.inl i))
  if ∀ i, contents α β ε δ i = 0 then
    let L := lines ((ε + δ) % 2) (contents α β ε δ) (fun i ↦ ((e₁).repr Λ.val.val i).re)
    ∀ J, LineMotion L.d L.x J → OrderedSpinImages P hθ D hD s K C.realAdjoint X μ L.x J L.d α β
  else if ∃ i, contents α β ε δ i = 0 then
    C.ProjectedImageData X (T₀) μ (spinRows (e₀) α β) u
      (fun {B'} [CommRing B'] [HopfAlgebra ℂ B'] (U : ProperThetaStableParabolic P B')
        [U.ambientPair.Presentation] ξ y ↦ SpinZeroImages P U s (α := α) (β := β) ξ y)
      (fun ξ i ↦ ((e₁).repr ξ i).re)
  else
    ∀ ψ, C.SelectedAtProjection X (T₀) μ (spinRows (e₀) α β) u ψ →
      ResidualInductions (e₀) X μ (T₀) α β ε δ (fun i ↦ ((e₁).repr ψ i).re)

include hpos in
theorem projection_signs_of_images
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm) (R : SpinTorus D (B₀))
    (he : ε ≤ 1) (hd : δ ≤ 1) (ha : Antitone α) (hb : Antitone β)
    (hs : Simple X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (images : SpinProjectionImages P hθ D Q C hD K s α β X μ Λ) :
    SpinProjectionSigns P hθ D Q C hD s α β X μ Λ := by
  proof_checkpoint "spin images: cases"
  unfold SpinProjectionSigns
  unfold SpinProjectionImages at images
  dsimp only at images
  by_cases hz : ∀ i, contents α β ε δ i = 0
  · rw [if_pos hz] at images ⊢
    proof_checkpoint "spin images: whole"
    exact signature_whole_of_images P hθ D hD s K C hp hN R he hd hpos ha hb hs ho
      ⟨Q.C,Λ,hχ⟩ hμ hz images
  rw [if_neg hz] at images ⊢
  by_cases hm : ∃ i, contents α β ε δ i = 0
  · rw [if_pos hm] at images
    intro ψ fine
    unfold ResidualInductions
    rw [if_pos hm]
    proof_checkpoint "spin images: select"
    exact spin_zero_of_projected_images P hθ D Q C hD K hpos s hp R he hd ha hb
      Λ hχ hz (fun ξ i ↦ ((e₁).repr ξ i).re) images ψ fine
  rw [if_neg hm] at images
  exact images

end ClassicalFPP.SectionSeven
