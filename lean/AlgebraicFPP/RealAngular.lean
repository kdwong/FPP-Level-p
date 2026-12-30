import AlgebraicFPP.RealAngularLists
import AlgebraicFPP.RealAngularParabolic
import ClassicalFPP.SectionNineAngularCartan

/-! The angular datum for the real group, including the one-dimensional residual factors. -/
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
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

variable {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}
variable (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
  (hN : N = 2*n + odd.toNat) (hm : Rows.Admissible N μ)

def angular (h : SymmetricExponents (realDegrees μ) u) :
    Angular P C.fullCartan (realLists hN hm h).data where
  H₀ := C.grading (planeRow hN μ)
  e := C.fullCoordinates.e
  coroot α i j hij hr k := by
    rw [C.fullCoordinates.coroot α i j hij hr k]
    split_ifs <;> rfl
  roots := C.fullCoordinates.roots
  differences := C.fullCoordinates.differences
  character j := (realSpectrum hN hm u j : ℂ)
  shift := 0
  exponents j := by simp
  center := 0
  grades j := by
    rw [add_zero]
    exact (congrArg Complex.re (C.grading_entry (planeRow hN μ) j)).trans (Complex.ofReal_re _)
  compact z hz _ := by
    obtain ⟨hp,hz'⟩ := compact_entries hN hm h z hz
    obtain ⟨H,T,he,hf⟩ := C.compact_diagonal hD hn (C.grading (planeRow hN μ)) z hp hz'
    exact ⟨H,T,0,he,fun j ↦ (hf j).trans (add_zero _).symm⟩

theorem angular_order (h : SymmetricExponents (realDegrees μ) u)
    (k : Set.range (realDegrees μ)) :
    RealOrder μ ((realLists hN hm h).data.factor k) (decide (k.val = 1)) :=
  Rows.order_of_lists hm (realLists hN hm h) k

theorem angular_parameter (h : SymmetricExponents (realDegrees μ) u) :
    (C.angular hD hn hN hm h).parameter = ∑ i : J, (realSpectrum hN hm u i : ℂ) •
      C.fullCoordinates.e i := rfl


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
