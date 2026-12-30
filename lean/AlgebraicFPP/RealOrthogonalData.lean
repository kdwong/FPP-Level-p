import SharedGK.Modules.Basic
import AlgebraicFPP.RealCompactExtension
import ClassicalFPP.SectionNineOrthogonal
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HermitianPointAction
import AlgebraicFPP.CompactRealization
import ClassicalFPP.GoodRangeUnitaryReflection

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
variable {W : Type} [AddCommGroup W] [Module ℂ W]
local notation "E₀" => ambientPresentation P ha

/-- Orthogonal data in complex coordinates. The restriction to the
connected component and the projection modulo scalar matrices are
specified by the same morphism of pairs. The representation on the
traceless symmetric square is identified after restriction. -/
structure OrthogonalData (M : Matrices D (m+1) odd)
    (hP : P.AdjointDefinedOverReal) (hle : m+1 ≤ N)
    (σ : RationalRepresentation A W) (T : OrthogonalTypes R σ N) where
  cover : ReflectionPair (ambient P ha) R.pair
  determinant : T.det = cover.cosets.det
  exhaustive : ExhaustiveLabels R T.label
  branching : OrthogonalRestriction R ha cover M hle T.label
  isotropy : Representation.Equiv ((R.action σ).comp cover.i) (isotropyRepresentation (E₀) D)
  conjugation : PairConjugation S
  compact : CompactRealization A
  real_points (k) : conjugation.coordinate.point (compact.complexPoints k) = compact.complexPoints k
  subgroup (a) : R.conjugatedPoint conjugation (cover.i a) =
    cover.i ((E₀).conjugatedPoint (P.pairCoordinatesConjugation hP) a)
  reflection : R.conjugatedPoint conjugation cover.cosets.r = cover.cosets.r
  lie (x) : realLieConjugation g₀ (cover.p x) = cover.p (conjugation.lie x)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
