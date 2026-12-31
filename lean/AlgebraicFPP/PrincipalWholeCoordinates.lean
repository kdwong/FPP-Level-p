import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalSpectrum
import AlgebraicFPP.PrincipalZeroOrder

/-! The full set of split coordinates when all contents vanish. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 290000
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


local notation "v₀" => signatureOriginalFullCartanBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
open Module
variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}

theorem principal_whole_coordinates {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : (𝔤) →ₗ⁅ℂ⁆ Module.End ℂ V} {c : ℕ} (ξ : Module.Dual ℂ Q.C.h)
    (hr : ξ ∈ Q.C.rootSystem.rootSpan ℝ)
    (hc : HasInfinitesimalCharacter π (Q.C.centralCharacter ξ))
    (x : Fin c → ℝ) (j : Fin c ≃ FullIndex a b ε δ)
    (hj : ∀ i, |((s.fullBasis (basis₁)).repr ξ (j i)).re| = x i) :
    PrincipalSpectrum P hθ D hD π x :=
  ⟨B,inferInstance,inferInstance,Q,C,Q.C,ξ,hr,hc,j,
    fun i ↦ ⟨(v₀) (j i),rfl,(full_abs_repr (v₀) s ξ (j i)).symm.trans (hj i)⟩⟩

#print axioms principal_whole_coordinates
end ClassicalFPP.SectionSeven
