import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.UnitaryMatrixColumns
import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalLinearForm
import AlgebraicFPP.SignatureCoverDescent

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

open CompactFactor SectionFour

/-- For an arbitrary connected linear form in real orthogonal signature,
it suffices to identify the residual ordinary series at the projected
parameter for the single lowest type under consideration on a compact
cover admitting the defining representation. -/
theorem theorem11_signature_projected
    (order : ε ≤ δ) (hδ : δ ≤ 1) (e : 𝔤₀ ≃ₗ⁅ℝ⁆ 𝔥₀)
    (hu : UnitarySummandInputs)
    (hfamily :
      ∀ [IsKilling ℝ (𝔥₀)] [Nontrivial (𝔥₀)] [IsKilling ℂ (ℂ ⊗[ℝ] (𝔥₀))]
        {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
        (P : CartanPair A (𝔥₀)) (K : CompactRealization A),
        P.AdjointDefinedOverReal → (∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) →
        HasSignatureAction P →
      ∀ (hθ : P.theta = (θ₀)) (D : CompactWeightData P) (hD : D.h = (𝔱) P)
        (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD),
        D.HasKillingNorm →
      ∀ (R : SpinTorus D (Basis.ofEquivFun
          (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))),
        let ρ := ambientPresentation P K.linearlyReductive
        GoodRangeIrreducibility (R := ρ) P ∧
        HasProjectionSeries (ρP := ρ) P hθ D hD R) :
    Theorem11 G H := by
  apply theorem11_of_signature_coordinates order hδ e
  intro _ _ _ A _ _ _ P K hr hk hθ D hD hpos hn R J
  let L₀ := compactColumnData (OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b))
  obtain ⟨A',_,_,_,L,p,hk',⟨R'⟩,hp⟩ := signature_matrix_cover P hθ D hD L₀ K hr hk R
  obtain ⟨hg,hs⟩ := hfamily (p.upstairs P) L (p.real_adjoint K L hr) hk' hp hθ
    (p.weights D) hD hpos hn R'
  exact firstLevel_signature_cover P hθ D hD order hδ hpos J K hr hn hu L p hk' hp R' hg hs

end ClassicalFPP.SectionSix
