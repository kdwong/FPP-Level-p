import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalWholeCoordinates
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
set_option maxHeartbeats 450000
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

private theorem abs_all_values {ι : Type} [Fintype ι] (u v : ι → ℝ) (hu : ∀ i, u i = 0)
    (d : ℕ) :
    ∃ j : Fin (zeroSet u).card ≃ ι, ∀ i, |v (j i)| = (lines d u v).x i := by
  obtain ⟨j,hj⟩ := zero_order_all _ hu
  exact ⟨j,fun i ↦ congrArg (fun k ↦ |v k|) (hj i)⟩

theorem principal_whole_spectrum {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : (𝔤) →ₗ⁅ℂ⁆ Module.End ℂ V} (hz : ∀ i, contents α β ε δ i = 0)
    (Λ : Q.C.DominantRealParameter) (hc : HasInfinitesimalCharacter π Λ.centralCharacter) :
    PrincipalSpectrum P hθ D hD π
      (lines ((ε+δ)%2) (contents α β ε δ) (fun i ↦ ((s.fullBasis (basis₁)).repr Λ.val.val i).re)).x := by
  let F := fun k ↦ ((s.fullBasis (basis₁)).repr Λ.val.val k).re
  let w := abs_all_values (contents α β ε δ) F hz ((ε+δ)%2)
  exact principal_whole_coordinates P hθ D Q C hD s (π := π) Λ.val.val Λ.val.property hc
    (lines ((ε+δ)%2) (contents α β ε δ) F).x (Classical.choose w) (Classical.choose_spec w)

#print axioms principal_whole_spectrum
end ClassicalFPP.SectionSeven
