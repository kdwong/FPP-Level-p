import SharedGK.Modules.Basic
import AlgebraicFPP.ConnectedCentralQuotient
import AlgebraicFPP.FiniteKillingProduct
import AlgebraicFPP.CompactProductConnected

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule


namespace ProductFactor

/-- Connectedness of the complex algebraic compact factor. -/
def ConnectedCompact (F : ProductFactor) : Prop :=
  ∀ e : ℂ ⊗[ℝ] F.A, e * e = e → e = 0 ∨ e = 1

theorem connected_finite (F : ProductFactor) (L : List ProductFactor)
    (hc : ∀ M ∈ F :: L, M.ConnectedCompact) :
    (F.finiteProduct L).ConnectedCompact := by
  induction L generalizing F with
  | nil => exact hc F (by simp)
  | cons G L ih =>
    have h₁ := hc F (by simp)
    have h₂ := ih G (fun M hM ↦ hc M (List.mem_cons_of_mem _ hM))
    exact product_connected (F.K.product (G.finiteProduct L).K).algebraicPoints h₁ h₂

end ProductFactor

/-- In Corollary 10.2 it suffices to have connected compact factors,
a monomorphism on coordinates and an isomorphism on tangent spaces. -/
theorem corollary102_connected (F : ProductFactor) (L : List ProductFactor)
    (hc : ∀ M ∈ F :: L, M.ConnectedCompact)
    (h : ∀ M ∈ F :: L, M.D.HasKillingNorm ∧
      FirstLevelAssertion M.K.linearlyReductive M.D M.C)
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) :
    let M := ProductFactor.finiteProduct F L
    ∀ (P : CartanPair A M.g) (p : Inflation A M.A),
      p.upstairs P = M.P → P.CompactOrbits →
      ∀ D : CompactWeightData P, D.HasKillingNorm →
      ∀ C : PositiveCartan (ℂ ⊗[ℝ] M.g), FirstLevelAssertion ha D C := by
  intro M P p
  exact corollary102_of_killing F L h ha P p
    (p.central_quotient ha M.K.linearlyReductive P M.K (F.connected_finite L hc))

end ClassicalFPP.ABPTV
