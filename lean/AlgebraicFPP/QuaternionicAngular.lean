import AlgebraicFPP.QuaternionicPositiveCartan
import AlgebraicFPP.TypeACoroot
import ClassicalFPP.SectionNineAngularCartan

/-! The angular character of the quaternionic special linear group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta
variable {μ : Fin n → ℕ} {u : Fin n → ℝ}

def angular (hD : D.HasKillingNorm) (h : SymmetricExponents μ u) :
    Angular P C.fullCartan (quaternionicLists h).data where
  H₀ := C.grading μ
  e := C.fullCoordinates.e
  coroot α i j hij hr k := by
    rw [C.fullCoordinates.coroot α i j hij hr k]
    split_ifs <;> rfl
  roots := C.fullCoordinates.roots
  differences := C.fullCoordinates.differences
  character j := (quaternionicSpectrum μ u j : ℂ)
  shift := 0
  exponents j := by simp
  center := 0
  grades j := by
    rw [add_zero]
    exact (congrArg Complex.re (C.grading_entry μ j)).trans (Complex.ofReal_re _)
  compact z hz _ := by
    obtain ⟨H,T,he,hf⟩ := C.compact_diagonal hD (C.grading μ) z (quaternionic_opposite h z hz)
    exact ⟨H,T,0,he,fun j ↦ (hf j).trans (add_zero _).symm⟩

theorem angular_order (h : SymmetricExponents μ u) (k : Set.range μ) :
    HasOrder μ ((quaternionicLists h).data.factor k) :=
  order_of_lists (quaternionicLists h) k

theorem angular_parameter (hD : D.HasKillingNorm) (h : SymmetricExponents μ u) :
    (C.angular hD h).parameter = ∑ i : J, (quaternionicSpectrum μ u i : ℂ) •
      C.fullCoordinates.e i := rfl

end Matrices
end TypeC
end ClassicalFPP.SectionNine
