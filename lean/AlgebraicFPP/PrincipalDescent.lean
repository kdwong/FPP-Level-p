import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalDescent
import AlgebraicFPP.PlaneDescent
import AlgebraicFPP.PrincipalGenuineLines

/-! Descent after the even and odd genuine principal series and the mixed discrete plane. -/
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

/-- The integral representation with trivial covering character. -/
def IntegralProjectionTheorem : Prop :=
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
        R.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A) →
          HasIntegralProjectionImages (ρP := ρ) P hθ D hD

theorem orthogonal_descent_of_integral (p : PlaneInductionTheorems)
    (laws : SplitOrdinaryCorrespondence) (ints : FinePrincipalIntegrals)
    (h : IntegralProjectionTheorem) : OrthogonalImagesByDescent := by
  apply orthogonal_descent_of_lines p
  intro a b ε δ _ _ ord hd _ _ _ A _ _ _ P K _ hr hc hp hθ D hD hpos hn R
  letI := ambientPresentation P K.linearlyReductive
  exact ⟨h ord hd P K hr hc hp hθ D hD hpos hn R,
    fun _ _ ↦ principal_genuine_lines P hθ D hD ord hd hpos R K hp hn laws ints⟩

#print axioms orthogonal_descent_of_integral
end ClassicalFPP.SectionSix
