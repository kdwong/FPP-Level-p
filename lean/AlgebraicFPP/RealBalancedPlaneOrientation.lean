import SharedGK.Modules.Basic
import AlgebraicFPP.RealPairedPlaneSeries
import ClassicalFPP.SectionNineRestrictionRows
import ClassicalFPP.SectionNineComplement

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

variable [R : P.pairCoordinates.Presentation]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

/-- If the first column has half the ambient dimension, the final part of
the restricted partition is positive. Thus the orientation is determined
by the highest weight of the specified compact type. -/
theorem orientation_of_balanced {N : ℕ} {μ : Fin N → ℕ}
    (hN : N = 2*(m+1) + false.toNat) (hle : m+1 ≤ N)
    (hm : Admissible N μ) (hbal : 2 * column μ 1 = N)
    {X : HC.{0} R.pair} {δ : CompactType A₀} (C : BottomLayerCartan M.centeredData Q)
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hx : Simple X)
    (ho : δ.Occurs (Representations.coaction (P := P.pairCoordinates) (R := R) X.obj))
    (hδ : D.IsHighestWeight δ (weight M.q (row (restrictRow hle μ))))
    (h : M.IsPairedPlaneSubquotient (R := R) (restrictRow hle μ) X.obj) :
    M.IsPlaneSubquotient (R := R) (restrictRow hle μ) X.obj := by
  apply M.even_of_paired C ha
    ((inCoordinates_simple (P := P.pairCoordinates) R X).mp hx) ho hδ _ h
  have he : N = 2*(m+1) := by simpa using hN
  have hc : column μ 1 = m+1 := by omega
  have ht : (Fin.last m).val < length μ := by
    unfold length
    rw [Fin.val_last]
    omega
  rw [restrictRow, if_pos ht]
  apply (below_column hm.1 1 _).mp
  simpa [hc] using Nat.lt_succ_self m

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
