import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalSpinCartan
import AlgebraicFPP.SpinRootAction
import AlgebraicFPP.OrthogonalRootIntegral

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open ABPTV.InvariantDifferentials SectionSeven ClassicalLinearRealGroup

variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)


local notation "𝔥₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G


local notation "b₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

include C in
/-- The common half-turn on a spin torus acts trivially on the
complexified Lie algebra, including the remaining split direction. -/
theorem signature_half_turn (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (R : SpinTorus D (b₀)) (ho : Nonempty (Fin a ⊕ Fin b)) :
    ∀ X, RationalComodule.atPoint R.z P.adjoint X = X := by
  letI := ho
  let F := signatureOriginalFullCartanBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD
  apply R.adjoint_fixed Q.C (fun i ↦ F (.inl i))
    (signature_full_axis_compact (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
  intro α i
  have hα : α.val.toLinear ∈ Set.range (fun β : Q.C.h.root ↦ β.val.toLinear) :=
    ⟨α,rfl⟩
  rw [signature_original_full_root_range P hθ D Q C hD hε hδ] at hα
  exact orthogonal_root_integral (Fin ((ε + δ) % 2)) F hα (.inl i)

end ClassicalFPP.SectionSix
