import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalDescent
import AlgebraicFPP.PlaneGenuineImages

/-! The remaining integral and genuine line series after the discrete planes. -/
set_option Elab.async false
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

open WithConv

/-- Only the orthogonal quotient and the genuine series with a zero block. -/
def OrthogonalLineImages : Prop :=
  ∀ {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)],
    ε ≤ δ → δ ≤ 1 →
      ∀ [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [Nontrivial (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))]
        {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
        (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) (K : CompactRealization A) [PreconnectedSpace K.K],
        P.AdjointDefinedOverReal → (∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1) →
        HasSignatureAction P →
      ∀ (hθ : P.theta = (signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))) (D : CompactWeightData P) (hD : D.h = (signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b)) P)
        (_hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD),
        D.HasKillingNorm →
      ∀ (R : SpinTorus D (Basis.ofEquivFun
          (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD))),
        let ρ := ambientPresentation P K.linearlyReductive
        (R.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A) →
          HasIntegralProjectionImages (ρP := ρ) P hθ D hD) ∧
        (R.z ≠ Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A) →
          Nonempty (Fin a ⊕ Fin b) → HasGenuineLineImages (ρP := ρ) P hθ D hD R K)


theorem orthogonal_descent_of_lines (p : PlaneInductionTheorems) (h : OrthogonalLineImages) :
    OrthogonalImagesByDescent := by
  intro a b ε δ _ _ ord hd _ _ _ A _ _ _ P K _ hr hc hp hθ D hD hpos hn R
  letI := ambientPresentation P K.linearlyReductive
  have u := h ord hd P K hr hc hp hθ D hD hpos hn R
  exact ⟨u.1,fun hR ne ↦ genuine_images_of_lines P hθ D hD hpos R K hp hn ne p (u.2 hR ne)⟩

#print axioms orthogonal_descent_of_lines
end ClassicalFPP.SectionSix
