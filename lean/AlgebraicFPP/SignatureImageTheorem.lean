import AlgebraicFPP.OrthogonalProjectionImages
import AlgebraicFPP.SignatureProjectedTheorem
import AlgebraicFPP.CompactConnectedRealization

/-! The genuine and integral alternatives at the chosen projected ordinary images. -/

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
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
  {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
local notation "𝔥₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "θ₀" => signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔱" => signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b)

open CompactFactor SectionFour Langlands.LinearAlgebraicGroups

/-- For a connected linear form in orthogonal signature the first-level
assertion reduces to the good-range theorem, the unitary inputs, and the
prescribed ordinary images on connected compact realizations. -/
theorem theorem11_signature_images
    (order : ε ≤ δ) (hδ : δ ≤ 1) (e : 𝔤₀ ≃ₗ⁅ℝ⁆ 𝔥₀)
    (hu : UnitarySummandInputs)
    (hfamily :
      ∀ [IsKilling ℝ (𝔥₀)] [Nontrivial (𝔥₀)] [IsKilling ℂ (ℂ ⊗[ℝ] (𝔥₀))]
        {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
        (P : CartanPair A (𝔥₀)) (K : CompactRealization A) [PreconnectedSpace K.K],
        P.AdjointDefinedOverReal → (∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) →
        HasSignatureAction P →
      ∀ (hθ : P.theta = (θ₀)) (D : CompactWeightData P) (hD : D.h = (𝔱) P)
        (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD),
        D.HasKillingNorm →
      ∀ (R : SpinTorus D (Basis.ofEquivFun
          (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))),
        let ρ := ambientPresentation P K.linearlyReductive
        GoodRangeIrreducibility (R := ρ) P ∧
        HasProjectionImages (ρP := ρ) P hθ D hD R K) :
    Theorem11 G H := by
  apply theorem11_signature_projected order hδ e hu
  intro _ _ _ A _ _ _ P K hr hk hp hθ D hD hpos hN R
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨L,hL⟩ := CompactFactor.exists_preconnected K hk
  obtain ⟨hg,hi⟩ := hfamily P L hr hk hp hθ D hD hpos hN R
  exact ⟨hg,projection_series_of_images (ρP := ambientPresentation P L.linearlyReductive)
    P hθ D hD order hδ hpos R L hp hN hi⟩

end ClassicalFPP.SectionSix
