import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.RightInduction
import SharedGK.DerivedFunctors.Derived

/-! Normalized cohomological induction for a proper θ-stable parabolic. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)

/-- The same normalization, Lie induction from the opposite parabolic,
and the left derived Bernstein functor. -/
abbrev leftInduction (n : ℕ) : GK.{0} (levi Q hb) ⥤ GK.{0} (ambient P ha) :=
  (compactMap Q ha hb).leftCohomologicalInduction (opposed Q hb) n

end ClassicalFPP.ABPTV
