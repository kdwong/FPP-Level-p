import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalAxisInclusion
import AlgebraicFPP.OrthogonalIntegralChart

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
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
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)


local notation "𝔥₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

include C in
/-- The spin torus of the signature group in any linear realization.
The two odd rows require no additional choice of parity. -/
theorem signature_spin_torus (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    letI := H.simple
    ∀ {P₀ : CartanPair A₀ 𝔤₀}, H.HasCompactPair P₀ →
    ∀ (E : (ℂ ⊗[ℝ] 𝔤₀) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] 𝔥₀)),
    (∀ t, E (P₀.inclusion t) = P.inclusion t) →
      Nonempty (SpinTorus D (Basis.ofEquivFun
        (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))) := by
  letI := H.simple
  intro P₀ h E hE
  exact spin_torus_of_full_chart (H := H) (Q := P) h E hE D _ Q.C
    (signatureOriginalFullCartanBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)
    (Fin ((ε+δ)%2)) (signature_original_full_root_range P hθ D Q C hD hε hδ)
    (⟨Sum.inl,Sum.inl_injective⟩ : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ (Fin ε × Fin δ))
    (signature_full_axis_compact (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD)

end ClassicalFPP.SectionSix
