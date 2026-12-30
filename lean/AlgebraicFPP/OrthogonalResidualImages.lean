import SharedGK.Modules.Basic
import AlgebraicFPP.SignatureImageTheorem
import AlgebraicFPP.GoodRangeAllPairs

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2200
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix


open ABPTV ABPTV.InvariantDifferentials SectionSeven ClassicalLinearRealGroup

open CompactFactor SectionFour

/-- The integral signs and the genuine ordinary images at the actual
projected parameter, for connected compact covers with defining action. -/
def OrthogonalResidualImages : Prop :=
  ∀ {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)],
    ε ≤ δ → δ ≤ 1 →
      ∀ [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [Nontrivial (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))]
        {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
        (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) (K : CompactRealization A) [PreconnectedSpace K.K],
        P.AdjointDefinedOverReal → (∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) →
        HasSignatureAction P →
      ∀ (hθ : P.theta = (signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))) (D : CompactWeightData P) (hD : D.h = (signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b)) P)
        (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD),
        D.HasKillingNorm →
      ∀ (R : SpinTorus D (Basis.ofEquivFun
          (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))),
        let ρ := ambientPresentation P K.linearlyReductive
        HasProjectionImages (ρP := ρ) P hθ D hD R K

variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
  {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
local notation "𝔥₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "θ₀" => signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b)

/-- Separate good-range irreducibility from the residual calculations. -/
theorem theorem11_signature_of_images
    (order : ε ≤ δ) (hδ : δ ≤ 1) (e : 𝔤₀ ≃ₗ⁅ℝ⁆ 𝔥₀)
    (hu : UnitarySummandInputs) (hkv : GoodRangeAllPairs)
    (hproj : OrthogonalResidualImages) : Theorem11 G H := by
  apply theorem11_signature_images order hδ e hu
  intro _ _ _ A _ _ _ P K _ hr hk hs hθ D hD hpos hn R
  exact ⟨hkv P K hr hk, hproj order hδ P K hr hk hs hθ D hD hpos hn R⟩

end ClassicalFPP.SectionSix
