import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.IntegralOrdinaryOnLowest
import AlgebraicFPP.SelectionAtProjection
import AlgebraicFPP.OrientedProjectedContents

/-! Integral signature criterion at the projected parameter of the given lowest type. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 760000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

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
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)


open CompactFactor SectionFour
variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "T₀" => ABPTV.theorem23 P

/-- Only the ordinary series of the selected zero factor is required.
The parabolic of the projection is intrinsic to the given weight. -/
def IntegralProjectionSigns (hα : Antitone α) (hβ : Antitone β)
    (X : HC.{0} ρP.pair) (μ : CompactType A₀) (Λ : Q.C.DominantRealParameter) : Prop :=
  if ∀ i, integralContents α β ε δ i = 0 then
    IntegralCartan.OrderedSigns (Q := Q) hα hβ (e₀) (e₁) X μ Λ.val.val
  else
    ∀ ψ, C.SelectedAtProjection X (T₀) μ (integralRows (e₀) α β)
      (integralContentWeight (e₀) α β ε δ) ψ →
      IntegralCartan.OrderedSigns (Q := Q) hα hβ (e₀) (e₁) X μ ψ

include hε hδ hpos hX hlow in
theorem indefinite_of_integral_projection
    (K : ABPTV.CompactRealization A₀) (hp : HasSignatureAction P)
    (hu : UnitarySummandInputs)
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (integralRows (e₀) α β))
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hgood : ABPTV.GoodRangeIrreducibility P)
    (hdom : (¬ ∀ i, integralContents α β ε δ i = 0) →
      C.Dominant (fun _ ↦ True) (integralRows (e₀) α β + (2 : ℂ) • D.rho))
    (ho : IntegralProjectionSigns P hθ D Q C hD s hα hβ X μ Λ)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  unfold IntegralProjectionSigns at ho
  by_cases hz : ∀ i, integralContents α β ε δ i = 0
  · refine indefinite_of_integral_signs P hθ D Q C hD hε hδ hpos hX hlow s
      K hp hu hα hβ hμ H hH Λ hχ hgood ?_ hno hout
    simpa only [OrdinaryAtIntegralType,if_pos hz] using ho
  rw [if_neg hz] at ho
  obtain ⟨y,hy,hny,hg⟩ :=
    integral_content_parabolic P hθ D Q C hD s hε hδ hpos hα hβ (hdom hz) hz
  let Q' := C.projectedParameterParabolic y hy hny
  let T := C.atWeight y hy hny
  let I := orientedIntegralInput P hθ D Q' T hD s hε hδ hpos hα hβ
    (hdom hz) hg X μ hX hlow hμ
  have hs := C.selectedAtProjection_of_grading (T₀) y hy hny I
  refine indefinite_of_integral_signs P hθ D Q' T hD hε hδ hpos hX hlow s
    K hp hu hα hβ hμ H hH Λ hχ hgood ?_ hno hout
  rw [OrdinaryAtIntegralType,if_neg hz]
  exact ⟨I,rfl,rfl,oriented_grading P hθ D Q' T hD s
    (integralContents α β ε δ) (fun _ ↦ rfl) hg,ho _ hs⟩

end ClassicalFPP.SectionSix
