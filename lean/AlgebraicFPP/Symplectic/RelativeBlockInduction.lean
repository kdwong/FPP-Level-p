import AlgebraicFPP.Symplectic.RelativeBlockInflation
import AlgebraicFPP.Symplectic.DerivedInCoordinates
import AlgebraicFPP.Symplectic.LieInCoordinates
import AlgebraicFPP.Symplectic.SeriesQuotient

/-! Relative normalized induction in the unitary coordinates of Definition 4.7. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour SectionTen RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

variable {A₀ B₀ g₀ l : Type} [CommRing A₀] [HopfAlgebra ℂ A₀]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing g₀] [LieAlgebra ℂ g₀]
  [LieRing l] [LieAlgebra ℂ l] {P₀ : GKCoordinates A₀ g₀} [P₀.Presentation]
  {L : GKCoordinates B₀ l} [L.Presentation] {a : A₀ ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)}
  {j : g ≃ₗ⁅ℂ⁆ g₀} {u : Identifies P₀ P a j} {N : RelativeNormalizedInductionData P₀ L}
  {Q : C.BlockInductionCoordinates d B D}

namespace RelativeCoordinates
variable (r : Q.RelativeCoordinates N u)

variable (hP : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hB : AlgebraicPointsSeparate B)
  (hp : EnvelopingCoaction.PreservesBracket P₀.adjoint)
  (Z : Representations.{0} L)

theorem induced :
    Q.IsCohomologicallyInduced (r.on_levi.pull hB Z)
      (u.pull hP ((N.rightInductionFunctor hp d.inductionDegree).obj Z)) := by
  let M := N.normalizedCoinductionFunctor.obj Z
  refine ⟨r.on_parabolic.pull hB (N.normalizedInflationFunctor.obj Z),r.ambient.pull hB M,
    r.normalized hB Z,?_,?_⟩
  · exact r.ambient.coinduced_in_coordinates hB N.parabolic_inclusion N.parabolic_adjoint
      r.parabolic r.parabolic_eq r.on_parabolic N.ambient_bracket (N.normalizedInflationFunctor.obj Z)
  · exact u.derived_in_coordinates hP N.compact Q.compactRestriction r.subgroup r.square
      r.ambient hB hp N.ambient_bracket d.inductionDegree M _ (Iso.refl _)

/-- The only representation-theoretic hypothesis on the inducing object
is its principal-series realization in the fine Levi. -/
theorem full_series (hn : N.degree = d.inductionDegree)
    (hZ : Q.IsPrincipalSeries (r.on_levi.pull hB Z)) :
    C.FullSeries d (u.pull hP ((N.rightInductionFunctor hp N.degree).obj Z)) := by
  rw [hn]
  exact ⟨B,D,inferInstance,inferInstance,inferInstance,inferInstance,Q,_,
    hZ,r.induced hP hB hp Z⟩

end RelativeCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
