import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTailSource
import AlgebraicFPP.IntegralProjectionSigns
import AlgebraicFPP.PlaneEntireCut

/-! The case of an empty exterior in the integral reduction. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 780000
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


variable [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  {h23 : ABPTV.Theorem23Statement P}
local notation "Y₀" => ABPTV.inCoordinates ρP X

private theorem all_indices {m : ℕ} (x : Weight m) : tailWeight x (le_refl _) = x :=
  funext fun i ↦ congrArg x (SectionSeven.tail_self i)

include hX hlow hpos C in
theorem whole_integral_source
    (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hp : HasSignatureAction P)
    (T : SpinTorus D (B₀)) (hN : D.HasKillingNorm)
    (hμ : D.IsHighestWeight μ (integralRows (e₀) α β))
    (Λ : Q.C.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (v : FullIndex a b ε δ → ℝ)
    (pair : IntegralProjectedPair s (RestrictedModule.along (Y₀) id)
      (IntegralCut.values α β ε δ) v) :
    IntegralTailSource P hθ D hD (le_refl a) (le_refl b) s h23 α β X μ v := by
  have hF : RetainedFactor D X μ (integralRows (e₀) α β) h23 D LinearMap.id
      (integralRows (e₀) α β) C.realAdjoint (Y₀) :=
    .whole C C.realAdjoint (Y₀) (LinearEquiv.refl ℂ _) (Representations.intertwines_id _)
  refine ⟨A₀,inferInstance,inferInstance,inferInstance,K,inferInstance,P,ρP,C.realAdjoint,hθ,D,hD,
    X,μ,LinearMap.id,s,hp,hN,hpos,⟨T⟩,C.ambientConnected,(ABPTV.inCoordinates_simple ρP X).mpr hX,
    hlow,?_,TailProjection.self (e₀),?_,⟨Q.C,Λ,hχ⟩,_,
    RestrictedModule.self (Y₀) hX.1,?_⟩
  · simpa only [all_indices] using hμ
  · simpa only [all_indices] using hF.toPositions
  have e (i : Fin a ⊕ Fin b) : tailSlots (le_refl a) (le_refl b) i = i := by
    cases i with
    | inl i => exact congrArg Sum.inl (SectionSeven.tail_self i)
    | inr j => exact congrArg Sum.inr (SectionSeven.tail_self j)
  have d (i : FullIndex a b ε δ) : tailCoordinates (le_refl a) (le_refl b) i = i := by
    cases i with
    | inl i => exact congrArg Sum.inl (e i)
    | inr _ => rfl
  simp only [e,d]
  exact pair

#print axioms whole_integral_source
end ClassicalFPP.SectionSix
