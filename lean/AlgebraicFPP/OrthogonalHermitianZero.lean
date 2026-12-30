import AlgebraicFPP.HCForms
import AlgebraicFPP.SignatureThetaZero

/-! A zero coordinate of a real infinitesimal character in
odd–odd signature, proved by the two adjoint involutions on the
centre. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]

variable [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))]
  {P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))} [ρP : P.pairCoordinates.Presentation] (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
local notation "𝓔" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD

/-- In odd--odd signature any representative of the infinitesimal
character of a Hermitian module has a zero coordinate. -/
theorem signature_hermitian_zero (he : ε = 1) (hd : δ = 1)
    {X : HC.{0} ρP.pair}
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hΛ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (x : Dual ℂ Q.C.h) (hx : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter x)) :
    ∃ i, (𝓔).repr x i = 0 := by
  let : Nontrivial X.obj.V := hX.1
  have hC := signature_stableCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD
  have ht := hermitian_character_of_stableCartan C hC H hH Λ hΛ x hx
  exact signature_theta_zero hθ C hD he hd x ht

end ClassicalFPP.SectionSix
