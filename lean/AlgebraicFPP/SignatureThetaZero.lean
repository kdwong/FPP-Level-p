import AlgebraicFPP.HermitianCartanCharacter
import AlgebraicFPP.OrthogonalStableCartan
import ClassicalFPP.SectionSixOddHermitian

/-! A sign change in the type D Weyl orbit. -/

noncomputable section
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
  {A B V : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V]

variable [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))]
  {P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))} [P.pairCoordinates.Presentation] (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
local notation "𝓔" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD


/-- On the odd–odd Cartan, the Cartan involution negates a single
coordinate. Its Weyl orbit can be fixed only on a coordinate
hyperplane. -/
theorem signature_theta_zero (he : ε = 1) (hd : δ = 1)
    (x : Dual ℂ Q.C.h)
    (ht : Q.C.centralCharacter (x.comp C.thetaCartan) = Q.C.centralCharacter x) :
    ∃ i, (𝓔).repr x i = 0 := by
  obtain ⟨w, hw⟩ := (Q.C.centralCharacter_eq_iff _ _).mp ht
  have hroots := signature_original_full_root_range P hθ D Q C hD he.le hd.le
  have : IsEmpty (Fin ((ε + δ) % 2)) := by rw [he, hd]; exact Fin.isEmpty
  let z : Fin ε × Fin δ := (⟨0, by omega⟩, ⟨0, by omega⟩)
  apply odd_sign_zero Q.C.rootSystem (𝓔) hroots x (.inr z) w
  rintro (p | j)
  · rw [← hw, if_neg (by simp)]
    exact (signature_theta_coordinates hθ C hD x).1 p
  · rw [← hw, if_pos (congrArg Sum.inr (Subsingleton.elim j z))]
    exact (signature_theta_coordinates hθ C hD x).2 j

end ClassicalFPP.SectionSix
