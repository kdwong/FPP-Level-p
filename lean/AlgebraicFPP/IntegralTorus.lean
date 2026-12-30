import AlgebraicFPP.CommutingCircles
import AlgebraicFPP.IntegralCircleTangent
import AlgebraicFPP.FiniteCommutingProduct

/-! Integration of simultaneously diagonal integral directions. -/
noncomputable section
open Module Langlands.LinearAlgebraicGroups TauCeti.Comodule WithConv
open scoped Classical TensorProduct DirectSum ComplexConjugate Real
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.WeightLattice
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]
  {V : Type} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ A V]
  (D : ι → AlgebraicGroupLieAlgebra ℂ A)
  (c : ℂ) {κ : Type} (b : Module.Basis κ ℂ V)
  (inj : Function.Injective (lieAction (B := A) V))
  (hd : ∀ i j, ⁅D i,D j⁆ = 0)
  (hw : ∀ i k, ∃ z : ℂ, lieAction V (D i) (b k) = z • b k ∧ ∃ l : ℤ, c * z = l)

include b inj hd hw in
theorem integral_torus (h : ∀ i, IntegralDegrees (D i) c) :
    ∃ r : A →ₐc[ℂ] DiagonalLaurentCoordinate ι,
      ∀ i, coordinateTangentMap r (diagonalLaurentTangent i) = c • D i := by
  let f := fun i ↦ circle (D i) i c (h i)
  obtain ⟨r,hr,_⟩ := finite_commuting_product laurent_separates f
    (fun i j ↦ circles_commute (D i) i c (h i) (D j) j (h j) (hd i j))
    Finset.univ Finset.univ_nonempty
  refine ⟨r,fun i ↦ ?_⟩
  rw [hr]
  trans ∑ j, if i = j then c • D j else 0
  · exact Finset.sum_congr rfl fun j _ ↦ circle_tangent (D j) j c (h j) b inj (hw j) i
  simp

end ClassicalFPP.WeightLattice
