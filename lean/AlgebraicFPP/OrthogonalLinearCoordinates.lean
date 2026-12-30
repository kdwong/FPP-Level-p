import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalSpinCartan
import AlgebraicFPP.OrthogonalCompactNorm
import AlgebraicFPP.FundamentalBorel
import AlgebraicFPP.CompactSubgroup
import SharedGK.ParabolicPairs.InductionPairs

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
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))


local notation "𝔥₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G


variable [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]

/-- Compact weight data, normalized positive chamber and common half-turn
for the given linear form of the orthogonal Lie algebra. -/
theorem signature_linear_coordinates (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hr : P.AdjointDefinedOverReal) :
    letI := H.simple
    ∀ {P₀ : CartanPair A₀ 𝔤₀}, H.HasCompactPair P₀ →
    ∀ (E : (ℂ ⊗[ℝ] 𝔤₀) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] 𝔥₀)),
    (∀ t, E (P₀.inclusion t) = P.inclusion t) →
      ∃ D : CompactWeightData P, ∃ hD : D.h =
        signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P,
        D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD ∧
        D.HasKillingNorm ∧ Nonempty (SpinTorus D (Basis.ofEquivFun
          (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))) := by
  letI := H.simple
  intro P₀ h E hE
  letI := HasCompactPair.finite_type (G := H) h
  obtain ⟨K,_,_,hk⟩ := HasCompactPair.realization (G := H) h
  letI := ABPTV.ambientPresentation P K.linearlyReductive
  obtain ⟨D,hD,hpos,hn⟩ := signature_compact_weights (Fin ε) (Fin δ) P hθ K.algebraicPoints hk
  obtain ⟨Z,Q,_,⟨C⟩⟩ := D.fundamental_bottom hn hk hr
  exact ⟨D,hD,hpos,hn,signature_spin_torus (H := H) P hθ D Q C hD hε hδ h E hE⟩

end ClassicalFPP.SectionSix
