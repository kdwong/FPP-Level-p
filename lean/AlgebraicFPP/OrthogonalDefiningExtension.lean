import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalExhaustion
import AlgebraicFPP.CompactHighestOccurrence
import AlgebraicFPP.RealPlaneReflection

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
open WithConv
local notation "f₀" => ReflectionPair.coordinateMap (E₀) R C

/-- For even dimension the defining representation extends to the
full orthogonal group. We write the reflection on the final real
plane in the isotropic basis. In odd dimension only the restriction
to the connected component is used. -/
def LastPlaneExtension (m : ℕ) (odd : Bool)
    (d : RationalRepresentation A₀ ((Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)) → ℂ)) : Prop :=
  match odd, d with
  | true, _ => True
  | false, c =>
      ∃ (b : RationalRepresentation A ((Fin 0 ⊕ Fin (m+1) ⊕ Fin (m+1)) → ℂ))
        (p : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)),
        corestrictRationalComodule (f₀).toCoalgHom b = c ∧
        ∀ v i, atPoint p.ofConv b v i = v (lastPermutation i)

/-- The convention for partition labels on the orthogonal group.
For a partition with at most as many rows as planes, one asks for a
highest vector of the nonnegative row weight. -/
def NonnegativeLabels (M : Matrices D (m+1) odd) (hn : m+1 ≤ N) : Prop :=
  ∀ μ, Admissible N μ → column μ 1 ≤ m+1 →
    D.HasHighestVector (corestrictRationalComodule (f₀).toCoalgHom (T.label μ).action)
      (weight M.q (TypeC.row (restrictRow hn μ)))

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
