import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialNormalizedAffineAction
import AlgebraicFPP.AffineTransport

noncomputable section
set_option autoImplicit false
namespace ClassicalFPP.SectionThree

/-- An affine family with fixed compact evaluation also gives affine
variation of the underlying representations, without any hypothesis
of irreducibility or admissibility. -/
theorem affine_motion_of_action {A g W : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]
    {P : GKCoordinates A g} [P.Presentation]
    (S : Representations.{0} P) (Y : ℂ → Representations.{0} P)
    (ε₀ : S.V →ₗ[ℂ] W) (ε : ∀ v, (Y v).V →ₗ[ℂ] W) (ζ : Module.Dual ℂ g)
    (h : SectionFour.HasAffineAlgebraicAction S Y ε₀ ε ζ) : S.HasAffineMotion Y := by
  obtain ⟨F,Δ,hF,_,ha,_,_⟩ := h
  exact ⟨F,Δ,fun t ↦ (hF t).symm,fun t X x ↦ (ha t X x).symm⟩

end ClassicalFPP.SectionThree
