import SharedGK.Modules.Basic
import AlgebraicFPP.RealLowestPartition
import AlgebraicFPP.RealFinalReflection
import AlgebraicFPP.HCObject

/-! Choice of the last isotropic pair after fixing an actual lowest compact type. -/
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

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [R : P.pairCoordinates.Presentation]
variable {N : ℕ}

/-- The coordinate circles do not depend on the element specifying the
positive system. -/
def centeredTorus (M : Matrices D (m+1) false) (T : CompactTorusMap D M.axes 1) :
    CompactTorusMap M.centeredData M.centered.axes 1 :=
  ⟨T.restrict,T.tangent⟩

/-- A simple module has a nonnegative lowest row after at most one
exchange of the final isotropic lines. The exchange is performed in the
ambient coordinates and leaves the compact chamber and the module fixed. -/
theorem exists_oriented_partition (M : Matrices D (m+1) false)
    (hD : D.HasKillingNorm) (T : CompactTorusMap D M.axes 1)
    (hN : N = 2*(m+1) + false.toNat)
    (X : HC.{0} R.pair) (hX : Simple X) :
    ∃ (L : Matrices M.centeredData (m+1) false) (δ : CompactType A₀) (μ : Fin N → ℕ),
      (L = M.centered ∨ L = M.centered.reflect M.centered_last) ∧
      Admissible N μ ∧ column μ 1 ≤ m+1 ∧
      M.centeredData.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction δ ∧
      M.centeredData.IsHighestWeight δ (weight L.q (planeRow hN μ)) := by
  let Y := inCoordinates (P := P.pairCoordinates) R X
  letI : Nontrivial Y.V := ((inCoordinates_simple (P := P.pairCoordinates) R X).mp hX).1
  have hn : m+1 ≤ N := by omega
  obtain ⟨δ,μ,hm,hs,hl,h⟩ := M.centered.exists_even_partition (M.centered_norm hD)
    (M.centeredTorus T) hN hn Y.coaction
  have he := planeRow_restrictRow hN hn hm hs
  rcases h with hp|⟨_,hp⟩
  · exact ⟨M.centered,δ,μ,Or.inl rfl,hm,hs,hl,he.symm ▸ hp⟩
  refine ⟨M.centered.reflect M.centered_last,δ,μ,Or.inr rfl,hm,hs,hl,?_⟩
  rw [he,← M.centered.reflected_row M.centered_last]
  exact hp

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
