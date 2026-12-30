import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalLinearForm
import AlgebraicFPP.OrthogonalFirstLevel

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


open ABPTV ABPTV.InvariantDifferentials SectionSeven ClassicalLinearRealGroup
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
  {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
local notation "𝔥₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "θ₀" => signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔱" => signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b)

/-- Theorem 1.1 in orthogonal signature, assuming good-range irreducibility
and the two assertions identifying the ordinary and genuine inducing families. -/
theorem theorem11_signature
    (order : ε ≤ δ) (hδ : δ ≤ 1) (e : 𝔤₀ ≃ₗ⁅ℝ⁆ 𝔥₀)
    (hfamily :
      ∀ [IsKilling ℝ (𝔥₀)] [Nontrivial (𝔥₀)] [IsKilling ℂ (ℂ ⊗[ℝ] (𝔥₀))]
        {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
        (P : CartanPair A (𝔥₀)) (K : CompactRealization A),
        P.AdjointDefinedOverReal → (∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) →
      ∀ (hθ : P.theta = (θ₀)) (D : CompactWeightData P) (hD : D.h = (𝔱) P)
        (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD),
        D.HasKillingNorm →
      ∀ (R : SpinTorus D (Basis.ofEquivFun
          (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)))
        (J : PositiveCartan (ℂ ⊗[ℝ] (𝔥₀))),
        let ρ := ambientPresentation P K.linearlyReductive
        GoodRangeIrreducibility (R := ρ) P ∧
        HasIntegralFamilies (ρP := ρ) P hθ D hD (order.trans hδ) hδ hpos J ∧
        HasSpinFamilies (ρP := ρ) P hθ D hD order hδ hpos R J) :
    Theorem11 G H := by
  apply theorem11_of_signature_coordinates order hδ e
  intro _ _ _ A _ _ _ P K hr hk hθ D hD hpos hn R J
  obtain ⟨hg,hi,hs⟩ := hfamily P K hr hk hθ D hD hpos hn R J
  exact firstLevel_orthogonal_linear P hθ D hD K.linearlyReductive order hδ hpos R J hg hi hs

end ClassicalFPP.SectionSix
