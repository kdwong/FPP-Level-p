import SharedGK.Modules.Basic
import AlgebraicFPP.GeneralLinearReferences
import AlgebraicFPP.Paper

/-! The two type A applications of §§9.2–9.3. In both cases the conclusion
uses normalized left induction in the definition of the fundamental case. -/

set_option Elab.async false

namespace ClassicalFPP.ABPTV.External

/-- Knapp–Vogan, Theorem 0.50, in the strictly good range. -/
axiom good_range : LeftGoodRangeTheorem

end ClassicalFPP.ABPTV.External

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra ClassicalLinearRealGroup SectionNine
variable {G A g : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)] {H : ClassicalLinearRealGroup G}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Matrix SectionSix SectionNine.TypeBD
variable {m : ℕ} {odd : Bool}
local notation "J₁" => Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)
local notation "s" => TypeBD.opposite (n := m+1) (odd := odd)

open Rows TypeC TypeBD.Matrices
/-- Theorem 1.1 for a real special linear Lie algebra of rank at least two. -/
theorem theorem11_real_linear_case
    (e : 𝔤₀ ≃ₗ⁅ℝ⁆ g)
    (θ : g ≃ₗ⁅ℝ⁆ g) (hθ : IsCartanInvolution θ)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)))
    (ht : ∀ X i j, M.φ (complexificationLieEquiv θ X) i j = -M.φ X (s j) (s i))
    (hr : ∀ X, complexificationLieEquiv θ X = X →
      M.φ (complexificationConjugation g X) = -(M.φ X)ᴴ)
    (hn : 2 ≤ m+1 ∨ odd = true) :
    LeftTheorem11 G H :=
  (leftTheorem11_iff H).mpr (theorem11_real (H := H) e θ hθ M ht hr hn
    External.good_range.right (OrthogonalAngularCharacters.angular real_orthogonal_labels.characters))

end ClassicalFPP.ABPTV.InvariantDifferentials
end

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Langlands.LinearAlgebraicGroups TauCeti.Comodule
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing
variable {G' : Type} [CommRing G'] [HopfAlgebra ℝ G']
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G')]

open Matrix CategoryTheory SectionSix SectionSeven SectionEight
open SectionNine.TypeC
variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {n : ℕ} [NeZero n]
local notation "s" => SectionEight.opposite (n := n)
local notation "σ₀" => complexificationConjugation g
local notation "J₀" => Fin n ⊕ Fin n

/-- Theorem 1.1 for the quaternionic special linear Lie algebra. -/
theorem theorem11_quaternionic_linear_case (H' : ClassicalLinearRealGroup G')
    (e : AlgebraicGroupLieAlgebra ℝ G' ≃ₗ⁅ℝ⁆ g)
    (θ : g ≃ₗ⁅ℝ⁆ g) (hθ : IsCartanInvolution θ)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin n ⊕ Fin n))
    (ht : ∀ X i j, M.φ (complexificationLieEquiv θ X) i j =
      -(TypeC.sign i * TypeC.sign j * M.φ X (s j) (s i)))
    (hr : ∀ X, complexificationLieEquiv θ X = X → M.φ (σ₀ X) = -(M.φ X)ᴴ) :
    LeftTheorem11 G' H' :=
  (leftTheorem11_iff H').mpr (theorem11_quaternionic H' e θ hθ M ht hr
    External.good_range.right quaternionic_angular_characters.angular)

#print axioms theorem11_real_linear_case
#print axioms theorem11_quaternionic_linear_case
end InvariantDifferentials
end ABPTV
end ClassicalFPP
end
