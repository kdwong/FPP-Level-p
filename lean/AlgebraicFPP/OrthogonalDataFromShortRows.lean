import SharedGK.Modules.Basic
import AlgebraicFPP.RealOrthogonalData
import AlgebraicFPP.OrthogonalBranchingConverse
import ClassicalFPP.RealPointHermitianAlgebraic

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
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

variable {π : (Fin N → ℕ) → CompactType A}


variable {W : Type} [AddCommGroup W] [Module ℂ W] {σ : RationalRepresentation A W}
  (T : OrthogonalTypes R σ N)

/-- On an orthogonal pair it is enough to know the occurrence of the
prescribed connected highest weights for the short partitions. Neither
exhaustion nor the exclusion of further constituents is an input. -/
def orthogonalDataOfShort (ht : T.det = C.cosets.det)
    (M : Matrices D (m+1) odd) (hD : D.HasKillingNorm)
    (U : CompactTorusMap D M.axes 1) (hN : N = 2*(m+1) + odd.toNat)
    (hn : m+1 ≤ N) (hb : ShortBranching R ha C T M hn)
    (hP : P.AdjointDefinedOverReal)
    (e : Representation.Equiv ((R.action σ).comp C.i) (isotropyRepresentation (E₀) D))
    (Γ : PairConjugation S) (K : CompactRealization A)
    (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (hi : ∀ k, R.conjugatedPoint Γ (C.i k) =
      C.i ((E₀).conjugatedPoint (P.pairCoordinatesConjugation hP) k))
    (hr : R.conjugatedPoint Γ C.cosets.r = C.cosets.r)
    (hp : ∀ x, realLieConjugation g₀ (C.p x) = C.p (Γ.lie x)) :
    OrthogonalData R ha M hP hn σ T where
  cover := C
  determinant := ht
  exhaustive := exhaustive_of_short R ha C T ht M hD U hN hn hb
  branching := restriction_of_short R ha C T ht M hD U hN hn hb
  isotropy := e
  conjugation := Γ
  compact := K
  real_points k := by
    rw [hΓ]
    exact complexificationConjugation_fixed_realPoint (K.point k).ofConv
  subgroup := hi
  reflection := hr
  lie := hp

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
