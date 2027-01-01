import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralDirectSeries
import AlgebraicFPP.IntegralReversedSeries
import AlgebraicFPP.IntegralFlagFullTurn

/-! The integral parameter in both possible dimension orders, with the original
Cartan coordinates retained when the projection is zero. -/

set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1680000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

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


open SectionSeven CompactFactor SectionFour
variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "T₀" => ABPTV.theorem23 P


open IntegralCut


include hε hδ in
theorem ordered_signs_from_sources
    (hα : Antitone α) (hβ : Antitone β)
    (T : SpinTorus D (B₀)) (hz : T.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A₀))
    (ψ : Dual ℂ Q.C.h)
    (src : IntegralSources P hθ D hD s (T₀) α β X μ (fun i ↦ ((e₁).repr ψ i).re))
    (laws : IntegralInductionTheorems) :
    IntegralCartan.OrderedSigns (Q := Q) hα hβ (e₀) (e₁) X μ ψ := by
  have hb := integral_planes_signed s T hz
  unfold IntegralCartan.OrderedSigns
  split
  · rename_i hd
    exact signs_from_direct_source P hθ D hD s hα hβ hε hδ hd _ hb src laws
  rename_i hd
  refine signs_from_reversed_source P hθ D hD s hα hβ hε hδ (le_of_not_ge hd)
    (fun i ↦ ((e₁).repr ψ i).re) _ ?_ hb src laws
  intro i
  dsimp only [swapFull]
  rw [Basis.repr_reindex_apply]
  rcases i with (i|i)|i <;> rfl

include hε hδ hpos hX hlow in
theorem integral_projection_from_ordinary
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hp : HasSignatureAction P)
  (T : SpinTorus D (B₀)) (hN : D.HasKillingNorm)
  (hz : T.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A₀))
  (Λ : Q.C.DominantRealParameter)
  (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
  (hα : Antitone α) (hβ : Antitone β)
  (hμ : D.IsHighestWeight μ (integralRows (e₀) α β))
  (hdom : C.Dominant (fun _ ↦ True) (integralRows (e₀) α β + (2 : ℂ) • D.rho))
  (laws : IntegralInductionTheorems) :
  IntegralProjectionSigns P hθ D Q C hD s hα hβ X μ Λ := by
  unfold IntegralProjectionSigns
  split
  · rename_i h
    refine ordered_signs_from_sources P hθ D Q C hD hε hδ s hα hβ T hz Λ.val.val ?_ laws
    exact integral_sources_whole P hθ D hD s _
      (@fun _ ↦ integral_source_at_zero P hθ D Q C hD hε hδ hpos hX hlow s
        K hp T hN hμ Λ hχ hα hβ hdom h) h
  rename_i h
  intro ψ sel
  exact ordered_signs_from_sources P hθ D Q C hD hε hδ s hα hβ T hz ψ
    (integral_sources_nonzero P hθ D Q C hD hε hδ hpos hX hlow s
      K hp T hN hμ Λ hχ h sel) laws

#print axioms ordered_signs_from_sources
#print axioms integral_projection_from_ordinary
end ClassicalFPP.SectionSix
