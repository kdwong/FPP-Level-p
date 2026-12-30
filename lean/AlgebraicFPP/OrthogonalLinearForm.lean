import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalOriginalData
import AlgebraicFPP.CompactAdjointOrbit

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

/-- Reduction for a real orthogonal Lie algebra of any linear isogeny type.
The doubled torus and chamber belong to the given compact group. -/
theorem theorem11_of_signature_coordinates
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
        FirstLevelAssertion K.linearlyReductive D J) :
    Theorem11 G H := by
  letI := H.simple
  intro A a₀ b₀ P₀ W
  letI := P₀.complex_isKilling
  intro C h hW
  letI := HasCompactPair.finite_type (G := H) h
  obtain ⟨K,_,_,hk⟩ := HasCompactPair.realization (G := H) h
  have hr := HasCompactPair.adjoint_real (G := H) h
  letI : IsKilling ℝ (𝔤₀) := isKilling_of_posDef_cartanForm P₀.theta P₀.isCartan.2
  letI : IsKilling ℝ (𝔥₀) := e.isKilling
  letI : IsKilling ℂ (ℂ ⊗[ℝ] (𝔥₀)) := isKilling_complexification
  letI : Nontrivial (𝔤₀) := LieAlgebra.IsSimple.nontrivial ℝ (𝔤₀)
  letI : Nontrivial (𝔥₀) := e.injective.nontrivial
  obtain ⟨f,hθ,D,hD,hpos,hn,⟨R⟩⟩ :=
    signature_original_data (H := H) (order.trans hδ) hδ e P₀ h
  let P := CartanPair.inRealCoordinates f P₀
  let J := C.imageBy (complexificationLieEquiv f).symm
  exact CartanPair.firstLevel_on_original_pair f P₀ K hr
    (HasCompactPair.orbits (G := H) h) D J hn
    (hfamily P K (CartanPair.inRealCoordinates_real f P₀ hr) hk hθ D hD hpos hn R J) W C hW

end ClassicalFPP.SectionSix
