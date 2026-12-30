import AlgebraicFPP.SignatureOrderedMotion
import AlgebraicFPP.SignatureMinimalDeformation

/-! Proposition 7.2 at zero content from the ordinary images on the ordered axes. -/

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
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

open ClassicalFPP.SectionThree

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)

open SectionFour CompactFactor

variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)

local notation "L₀" => (fun (zparam : Q.C.DominantRealParameter) ↦
  SectionSeven.lines ((ε + δ) % 2) (contents α β ε δ)
    (fun i ↦ ((e₁).repr zparam.val.val i).re))

include order hδ hpos hX hlow in
theorem firstLevel_spin_zero_of_images
    (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K]
    (hp : HasSignatureAction P) (hN : D.HasKillingNorm)
    (R : SpinTorus D (B₀))
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hz : ∀ i, contents α β ε δ i = 0) (hout : Λ.OutsideFPP)
    (source : ∀ I, LineMotion (L₀ Λ).d (L₀ Λ).x I →
      OrderedSpinImages P hθ D hD s K C.realAdjoint X μ (L₀ Λ).x I (L₀ Λ).d α β) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  apply firstLevel_spin_zero_content P hθ D Q C hD order hδ hpos hX hlow s
    R hα hβ hμ H hH Λ hχ hz hout
  intro I hI
  have hd : (L₀ Λ).d ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
  exact signature_ordered_motion P hθ D hD s K C.realAdjoint hp hN C.ambientPoints
    C.ambientConnected (order.trans hδ) hδ hpos hμ hα hβ hz hd
    ((ABPTV.inCoordinates_simple ρP X).mpr hX) hlow.1 ⟨Q.C,Λ,hχ⟩ hI (source I hI)

end ClassicalFPP.SectionSeven
