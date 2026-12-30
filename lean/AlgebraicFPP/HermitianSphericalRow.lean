import SharedGK.Modules.Basic
import AlgebraicFPP.SphericalLemma91
import ClassicalFPP.SectionNineLists
import ClassicalFPP.MatrixLowerCartanProjection

noncomputable section
open scoped Classical TensorProduct Matrix
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation) {n : ℕ}

namespace SectionNine
open SectionFour ActiveBlock CompactInduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable (Γ : PairConjugation P) (J : HC.{0} R.pair) (ν : Fin (n+1) → ℝ)

local notation "M" => Matrix (Fin (n+1)) (Fin (n+1)) ℂ

/-- Matrix description of the diagonal exponents of a spherical
real or quaternionic factor. No compact type other than the fixed
line is needed to obtain the symmetry of this list. -/
def IsResidualRow (t : ℕ) [NeZero t]
    (ρ : Matrix (Fin t) (Fin t) ℂ → Matrix (Fin t) (Fin t) ℂ) : Prop :=
  ∃ L : l ≃ₗ⁅ℂ⁆ Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ,
    (∀ Z, Z ∈ P.inclusion.range ↔ Skew ρ (L Z)) ∧
    (∀ j, Γ.lie (L.symm (axis (Fin t) j)) = L.symm (axis (Fin t) j)) ∧
    (∀ k : R.K, ∃ g : (Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ)ˣ, ∀ Z,
      matrixAdjoint R L k Z = g.val * Z *
        (↑g⁻¹ : Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ)) ∧
    HasInfinitesimalCharacter J.obj.lieAction (sphericalCharacter L ν)

/-- For a spherical complex factor each of the two complexified
summands contributes half of the real exponent. We specify the
character on the first one. -/
def IsComplexRow : Prop :=
  ∃ j : M →ₗ⁅ℂ⁆ l,
    (∀ X Y, ⁅Γ.lie (j X),j Y⁆ = 0) ∧
    (∀ X, j X + Γ.lie (j (-Xᴴ)) ∈ R.pair.embedding.range) ∧
    HasInfinitesimalCharacter (J.obj.lieAction.comp j)
      (matrixShiftedCartanCharacter (n+1) (lowerCartanProjection (n+1))
        (fun i ↦ ((ν i / 2 : ℝ) : ℂ)))

/-- The exponent list of a spherical factor after removing the
angular or sign character in equation (25). -/
def IsSphericalRow : FactorKind → Prop
  | .real => IsResidualRow R Γ J ν 1 Matrix.transpose
  | .quaternionic => IsResidualRow R Γ J ν 2 Matrix.adjugate
  | .complex _ => IsComplexRow R Γ J ν

end SectionNine
end ClassicalFPP
