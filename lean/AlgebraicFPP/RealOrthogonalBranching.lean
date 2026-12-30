import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.InductionPairs
import AlgebraicFPP.ReflectionCoordinates
import AlgebraicFPP.RealRestrictedLowest
import AlgebraicFPP.RealOrthogonalRestriction
import ClassicalFPP.SectionNineProjectors

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (C : ReflectionPair (ambient P ha) R.pair)
local notation "E₀" => ambientPresentation P ha

/-- The compact branching rule for the inclusion of the special
orthogonal group. It suffices to specify the highest weights of the
simple subrepresentations, even when the last entry is zero. -/
def OrthogonalRestriction (M : Matrices D n odd) (hle : n ≤ N)
    (π : (Fin N → ℕ) → CompactType A) : Prop :=
  ∀ τ, Admissible N τ → ∀ δ : CompactType A₀,
    ∀ f : Representation.IntertwiningMap ((E₀).action δ.action)
      ((R.action (π τ).action).comp C.i),
    f.toLinearMap ≠ 0 → M.RestrictedType hle τ δ

theorem branches_even (M : Matrices D (m+1) false) (hle : m+1 ≤ N)
    {π : (Fin N → ℕ) → CompactType A}
    (h : OrthogonalRestriction R ha C M hle π) (τ : Fin N → ℕ) (ht : Admissible N τ) :
    Branches (E₀) C.i (R.action (π τ).action) (M.Constituent (restrictRow hle τ)) := by
  have hc := ReflectionPair.coordinate_point (E₀) R C
  exact branches_of_rational (E₀) ha
    (rational_compact_restriction R (E₀) (ReflectionPair.coordinateMap (E₀) R C)
      C.i hc (π τ).action) (h τ ht)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
