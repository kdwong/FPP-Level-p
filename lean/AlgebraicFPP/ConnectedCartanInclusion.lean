import SharedGK.Modules.Basic
import AlgebraicFPP.ConnectedSubpair
import AlgebraicFPP.CartanPairFromGK
import AlgebraicFPP.Symplectic.LieCoordinates

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open ABPTV

variable {A g h : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [LieRing h] [LieAlgebra ℂ h]
  [FiniteDimensional ℂ h]

/-- A monomorphism from the given complexified Lie algebra into an
algebraic pair induces a Cartan pair whenever the compact group is
connected and its tangent image is exactly the compact summand. -/
theorem cartan_subpair (P : GKCoordinates (ℂ ⊗[ℝ] A) h) [P.Presentation]
    (hp : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hc : ∀ a : ℂ ⊗[ℝ] A, a*a = a → a = 0 ∨ a = 1)
    (θ : g ≃ₗ⁅ℝ⁆ g) (ht : IsCartanInvolution θ)
    (j : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ h) (hj : Function.Injective j)
    (hs : ∀ D, P.inclusion D ∈ j.range)
    (hr : ∀ x, j x ∈ P.inclusion.range ↔ complexificationLieEquiv θ x = x) :
    ∃ Q : CartanPair A g, Q.theta = θ ∧ ∀ D, j (Q.inclusion D) = P.inclusion D := by
  obtain ⟨Y,⟨R⟩,hy⟩ := connected_subpair P j.range hp hc hs
  letI := R
  let e := LieEquiv.ofInjective j hj
  let Z := inLieCoordinates Y e
  have hz (D) : j (Z.inclusion D) = P.inclusion D := by
    have h := congrArg (fun t : j.range ↦ t.val) (e.apply_symm_apply (Y.inclusion D))
    exact h.trans (hy D)
  have he (x) : x ∈ Z.inclusion.range ↔ complexificationLieEquiv θ x = x := by
    rw [← hr x]
    constructor
    · rintro ⟨D,rfl⟩
      exact ⟨D,(hz D).symm⟩
    · rintro ⟨D,hD⟩
      exact ⟨D,hj ((hz D).trans hD)⟩
  exact ⟨cartanPair θ Z ht he,rfl,hz⟩

end ClassicalFPP.CompactFactor
