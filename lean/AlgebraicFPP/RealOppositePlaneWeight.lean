import SharedGK.Modules.Basic
import AlgebraicFPP.RealCenteredHighest
import AlgebraicFPP.RealFinalReflection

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

variable (M : Matrices D (m+1) false)


open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

/-- Interchanging the two isotropic lines in the final plane reverses the
orientation. Centering preserves the chosen positive compact roots. -/
abbrev otherOrientation : Matrices M.centeredData (m+1) false :=
  M.centered.reflect M.centered_last

theorem other_last :
    M.otherOrientation.q M.centeredData.positiveElement (Fin.last m) = 0 := by
  change lastSign (M.centered.q M.centeredData.positiveElement) (Fin.last m) = 0
  rw [lastSign_apply, M.centered_last]
  simp

theorem double_orientation :
    (M.otherOrientation.reflect M.other_last).q = M.q := by
  apply LinearEquiv.ext
  intro H
  funext i
  change lastSign (lastSign (M.q H)) i = M.q H i
  rw [lastSign_apply,lastSign_apply]
  split <;> simp

/-- In the opposite orientation the same compact type has a negative
last coordinate whenever the last row is nonzero. -/
theorem other_highest {δ : CompactType A₀} {ℓ : Fin (m+1) → ℕ}
    (h : D.IsHighestWeight δ (weight M.q (row ℓ))) :
    M.centeredData.IsHighestWeight δ
      (rowWeight (D := M.centeredData) M.otherOrientation.e (negative ℓ)) := by
  rw [M.otherOrientation.reflected_row M.other_last, M.double_orientation]
  exact M.centered_highest h

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
