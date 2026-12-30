import SharedGK.Modules.Basic
import AlgebraicFPP.CompactRegularDescent
import AlgebraicFPP.ConnectedQuotientPoints
import AlgebraicFPP.CentralKernelOfDifferential
import AlgebraicFPP.FiniteKernelOfDifferential
import AlgebraicFPP.CoveringChoices

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV.Inflation
open SectionTen RationalComodule
set_option maxHeartbeats 1300000

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} (p : Inflation A B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B))


open Langlands.LinearAlgebraicGroups
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem tangent_eq (T) : coordinateTangentMap p.pullℂ T = p.tangent T := by
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional]
  exact p.differential T

theorem injective_tangent : Function.Injective (coordinateTangentMap p.pullℂ) := by
  intro T S h
  rw [p.tangent_eq,p.tangent_eq] at h
  exact p.tangent.injective h

/-- For a connected source with a compact real form, injective pullback
of coordinates and an isomorphism on tangent spaces imply all the
finite central quotient assertions used in Lemma 10.1. -/
theorem central_quotient (P : CartanPair A g) (K : CompactRealization B)
    (hc : ∀ e : ℂ ⊗[ℝ] B, e * e = e → e = 0 ∨ e = 1) :
    CentralQuotient (p.compact ha hb P) where
  surjective := CompactQuotient.points_surjective p.pullℂ p.injectiveℂ K.algebraicPoints hc
  tangent := p.tangent.surjective
  finite := CompactQuotient.finite_kernel p.pullℂ p.injective_tangent
  central := CompactQuotient.kernel_central p.pullℂ p.injective_tangent K.algebraicPoints hc
  functions f h := CompactQuotient.regular_descent K p.pull f fun x y he ↦ h x ⟨y,he⟩

/-- Under these conditions the first-level assertion descends, with
independent choices of compact and full positive Cartans. -/
theorem firstLevel_connected (K : CompactRealization B)
    (hc : ∀ e : ℂ ⊗[ℝ] B, e * e = e → e = 0 ∨ e = 1)
    {E : CompactWeightData (p.upstairs P)} {J : PositiveCartan (ℂ ⊗[ℝ] g)}
    (hE : E.HasKillingNorm) (hu : FirstLevelAssertion hb E J) (hP : P.CompactOrbits)
    (D : CompactWeightData P) (hD : D.HasKillingNorm) (C : PositiveCartan (ℂ ⊗[ℝ] g)) :
    FirstLevelAssertion ha D C :=
  p.firstLevelAssertion_of_cover ha hb (p.central_quotient ha hb P K hc) hE hu hP D hD C

end ClassicalFPP.ABPTV.Inflation
