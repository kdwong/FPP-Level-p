import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneTensorSeries
import AlgebraicFPP.RealReflectionParity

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




open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

open SectionFour OrdinaryInduction
variable [R : P.pairCoordinates.Presentation]

/-- Equal lists of the two real sign characters force the restricted
partition to have a positive part in every plane. Thus the term with
lowest absolute weight zero never occurs in this decomposition. -/
theorem positive_of_equal_lists {N : ℕ} {μ : Fin N → ℕ}
    (hN : N = 2*(m+1) + false.toNat) (hle : m+1 ≤ N) (hm : Admissible N μ)
    (u : Fin (N - column μ 2) → ℝ)
    (he : residualExponents μ u 0 = residualExponents μ u 1)
    (i : Fin (m+1)) : 0 < restrictRow hle μ i := by
  have hbal : 2 * column μ 1 = N := by
    apply (balanced_iff_twice_column hm).mp
    have hc := congrArg Multiset.card he
    simp only [residualExponents,Multiset.card_map] at hc
    rw [← realDegrees_even hm,← realDegrees_odd hm]
    exact hc
  have hn : N = 2*(m+1) := by simpa using hN
  have hc : column μ 1 = m+1 := by omega
  have hl : i.val < length μ := by
    unfold length
    omega
  rw [restrictRow, if_pos hl]
  exact (below_column hm.1 1 _).mp (by simpa [hc] using i.isLt)

theorem all_signs_of_equal_lists {N : ℕ} {μ : Fin N → ℕ}
    (M : Matrices D (m+1) false) (hN : N = 2*(m+1) + false.toNat)
    (hle : m+1 ≤ N) (hm : Admissible N μ)
    (u : Fin (N - column μ 2) → ℝ)
    (he : residualExponents μ u 0 = residualExponents μ u 1)
    {X : GK.{0} R.pair}
    (h : M.IsPlaneTensorSubquotient (R := R) (restrictRow hle μ) X) :
    M.IsAllPlaneSubquotient (R := R) (restrictRow hle μ) X :=
  h.all_signs (positive_of_equal_lists hN hle hm u he)

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
