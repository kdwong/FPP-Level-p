import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralProjectionSigns
import AlgebraicFPP.IntegralCutGrading
import AlgebraicFPP.IntegralCutSupport
import AlgebraicFPP.IntegralInputReal
import AlgebraicFPP.IntegralCutSelection
import AlgebraicFPP.IntegralSourceOnLevi

/-! Restriction of the chosen weight and the fine representative at the integral cut. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1550000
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
variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [Nonempty (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t))]

include hε hδ hpos hX hlow in
theorem integral_source_proper
    {h23 : ABPTV.Theorem23Statement P}
  (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hp : HasSignatureAction P)
  (T : SpinTorus D (B₀)) (hN : D.HasKillingNorm)
  (hμ : D.IsHighestWeight μ (integralRows (e₀) α β))
  (Λ : Q.C.DominantRealParameter)
  (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (supp : Supports α β ε δ r t)
    (hc : r < a ∨ t < b)
    {ψ : Dual ℂ Q.C.h}
    (sel : C.SelectedAtProjection X h23 μ (integralRows (e₀) α β)
      (integralContentWeight (e₀) α β ε δ) ψ) :
    IntegralTailSource P hθ D hD hr ht s h23 α β X μ
      (fun i ↦ ((e₁).repr ψ i).re) :=
    let W := fun w : Dual ℂ Q.C.h ↦ IntegralTailSource P hθ D hD hr ht s h23 α β X μ
      (fun i ↦ ((e₁).repr w i).re)
    (integral_projection_at_tail P hθ D Q C hD hε hδ s supp hc sel).elim
      fun y h ↦ h.elim fun hy h ↦ h.elim fun hny h ↦ h.elim fun I hv ↦
        (congrArg W hv.2.2.2.1).mp (integral_source_on_levi P hθ D (C.projectedParameterParabolic y hy hny)
          (C.atWeight y hy hny) hD hr ht (α := α) (β := β) s h23 I K hp T hpos hε hδ hN
          (((C.atWeight y hy hny).real_fine_at_input I h23 (L := Q.C) Λ hχ).2)
          hv.1 hv.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2 hv.2.2.1)

#print axioms integral_source_proper
end ClassicalFPP.SectionSix
