import SharedGK.Modules.Basic
import AlgebraicFPP.RealRestrictedLowest
import AlgebraicFPP.RealRestrictionRows
import ClassicalFPP.CompactLowestTypeCost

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

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (L : BottomLayerCartan D Q)

private theorem row_injective (M : Matrices D n odd) {μ τ : Fin n → ℕ}
    (e : weight M.q (row μ) = weight M.q (row τ)) : μ = τ := by
  funext k
  have h := LinearMap.congr_fun e (M.axes k)
  rw [M.weight_axes,M.weight_axes] at h
  simp only [TypeC.row,Complex.ofReal_natCast] at h
  exact_mod_cast h

private theorem not_negative_last (M : Matrices D (m+1) false)
    {a b : Fin (m+1) → ℕ} (hb : 0 < b (Fin.last m)) :
    weight M.q (row a) ≠ rowWeight (D := D) M.e (negative b) := by
  intro e
  let k := Fin.last m
  have h := LinearMap.congr_fun e (M.axes k)
  have he (j : Fin (m+1)) : M.e j (M.axes k) = if k = j then 1 else 0 :=
    M.axes_apply k j
  rw [M.weight_axes] at h
  simp only [rowWeight,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,he,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
  simp [k,TypeC.row,negative] at h
  have ht := congrArg Complex.re h
  simp at ht
  have hb' : (0 : ℝ) < b (Fin.last m) := by exact_mod_cast hb
  linarith [show (0 : ℝ) ≤ a (Fin.last m) by positivity]

include L in
/-- A nonnegative highest weight determines the full orthogonal
partition up to the determinant twist. In even dimension the other
orientation with strictly negative last entry is excluded. -/
theorem restriction_fibre (M : Matrices D (m+1) odd)
    (hN : N = 2*(m+1) + odd.toNat) (hle : m+1 ≤ N)
    {μ τ : Fin N → ℕ} (hm : Admissible N μ) (ht : Admissible N τ)
    (hs : column μ 1 ≤ m+1) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ (weight M.q (planeRow hN μ)))
    (hb : M.RestrictedType hle τ δ) : τ = μ ∨ τ = complement μ := by
  rw [planeRow_restrictRow hN hle hm hs] at hδ
  apply restrictRow_fibre hN hle hm ht hs
  cases odd with
  | true =>
    exact row_injective M (L.compactType_highestWeight_eq δ _ _ hδ hb)
  | false =>
    rcases hb with h|⟨h₁,h₂⟩
    · exact row_injective M (L.compactType_highestWeight_eq δ _ _ hδ h)
    · exact (not_negative_last M h₁ (L.compactType_highestWeight_eq δ _ _ hδ h₂)).elim

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
