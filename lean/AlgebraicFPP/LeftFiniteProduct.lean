import SharedGK.Modules.Basic
import AlgebraicFPP.ConnectedFiniteProduct
import AlgebraicFPP.LeftMain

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


/-- Corollary 10.2 for a finite central quotient of a nonempty finite product.
The parabolic exclusions are expressed by left derived induction throughout. -/
theorem corollary102_left (F : ProductFactor) (L : List ProductFactor)
    (h : ∀ M ∈ F :: L, M.D.HasKillingNorm ∧
      LeftFirstLevelAssertion M.K.linearlyReductive M.D M.C)
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) :
    let M := ProductFactor.finiteProduct F L
    ∀ (P : CartanPair A M.g) (p : Inflation A M.A)
      (_ : SectionTen.CentralQuotient (p.compact ha M.K.linearlyReductive P)),
      p.upstairs P = M.P → P.CompactOrbits →
      ∀ D : CompactWeightData P, D.HasKillingNorm →
      ∀ C : PositiveCartan (ℂ ⊗[ℝ] M.g), LeftFirstLevelAssertion ha D C := by
  intro M P p c e hP D hD C
  exact (leftFirstLevelAssertion_iff ha D C).mpr
    (corollary102_of_killing F L (fun N hn ↦
      ⟨(h N hn).1, (leftFirstLevelAssertion_iff _ _ _).mp (h N hn).2⟩)
      ha P p c e hP D hD C)

/-- In the connected case the algebraic central quotient conditions
follow from the tangent isomorphism and the compact realization. -/
theorem corollary102_left_connected (F : ProductFactor) (L : List ProductFactor)
    (hc : ∀ M ∈ F :: L, M.ConnectedCompact)
    (h : ∀ M ∈ F :: L, M.D.HasKillingNorm ∧
      LeftFirstLevelAssertion M.K.linearlyReductive M.D M.C)
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) :
    let M := ProductFactor.finiteProduct F L
    ∀ (P : CartanPair A M.g) (p : Inflation A M.A),
      p.upstairs P = M.P → P.CompactOrbits →
      ∀ D : CompactWeightData P, D.HasKillingNorm →
      ∀ C : PositiveCartan (ℂ ⊗[ℝ] M.g), LeftFirstLevelAssertion ha D C := by
  intro M P p
  exact corollary102_left F L h ha P p
    (p.central_quotient ha M.K.linearlyReductive P M.K (F.connected_finite L hc))

end ClassicalFPP.ABPTV
