import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalLinearCoordinates
import AlgebraicFPP.OrthogonalCartanInvolution
import AlgebraicFPP.CartanLieIsomorphism
import AlgebraicFPP.FirstLevelOnOriginalPair

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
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

/-- A real signature isomorphism supplies the Cartan involution,
compact weight data and doubled torus for the original compact group. -/
theorem signature_original_data (hε : ε ≤ 1) (hδ : δ ≤ 1) (e : 𝔤₀ ≃ₗ⁅ℝ⁆ 𝔥₀) :
    letI := H.simple
    ∀ {A : Type} [CommRing A] [HopfAlgebra ℝ A] (P₀ : CartanPair A 𝔤₀),
      H.HasCompactPair P₀ →
    letI : IsKilling ℝ (𝔤₀) := isKilling_of_posDef_cartanForm P₀.theta P₀.isCartan.2
    letI : IsKilling ℝ (𝔥₀) := e.isKilling
    letI : IsKilling ℂ (ℂ ⊗[ℝ] (𝔥₀)) := isKilling_complexification
    ∃ f : (𝔥₀) ≃ₗ⁅ℝ⁆ 𝔤₀,
      let P := CartanPair.inRealCoordinates f P₀
      ∃ hθ : P.theta = (θ₀), ∃ D : CompactWeightData P, ∃ hD : D.h = (𝔱) P,
        D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD ∧
        D.HasKillingNorm ∧ Nonempty (SpinTorus D (Basis.ofEquivFun
          (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))) := by
  letI := H.simple
  intro A _ _ P₀ h
  letI : IsKilling ℝ (𝔤₀) := isKilling_of_posDef_cartanForm P₀.theta P₀.isCartan.2
  letI : IsKilling ℝ (𝔥₀) := e.isKilling
  letI : IsKilling ℂ (ℂ ⊗[ℝ] (𝔥₀)) := isKilling_complexification
  letI : Nontrivial (𝔤₀) := LieAlgebra.IsSimple.nontrivial ℝ (𝔤₀)
  letI : Nontrivial (𝔥₀) := e.injective.nontrivial
  letI : Nontrivial (ℂ ⊗[ℝ] (𝔥₀)) := inferInstance
  obtain ⟨f,hf⟩ := CartanPair.exists_intertwining_equiv e.symm (θ₀) P₀.theta
    (signature_cartan_involution (Fin ε) (Fin a) (Fin δ) (Fin b)) P₀.isCartan
  let P := CartanPair.inRealCoordinates f P₀
  have hθ : P.theta = (θ₀) := CartanPair.inRealCoordinates_theta f P₀ (θ₀) hf
  have hr := CartanPair.inRealCoordinates_real f P₀ (HasCompactPair.adjoint_real (G := H) h)
  exact ⟨f,hθ,signature_linear_coordinates (H := H) P hθ hε hδ hr h
    (complexificationLieEquiv f).symm (fun _ ↦ rfl)⟩

end ClassicalFPP.SectionSix
