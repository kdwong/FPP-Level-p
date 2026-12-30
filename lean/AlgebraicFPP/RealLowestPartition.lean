import SharedGK.Modules.Basic
import AlgebraicFPP.RealSignedLattice
import AlgebraicFPP.RealPartitionPlanes
import AlgebraicFPP.CompactTorusLowest
import ClassicalFPP.SectionNineEvenSeries

/-! Lowest partitions for the odd and even special orthogonal groups. -/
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
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

variable [P.pairCoordinates.Presentation] {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {N : ℕ}

private theorem weight_eq_of_nonnegative {ν : Module.Dual ℂ D.h}
    (z : Fin n → ℤ) (hz : ∀ i, ν (C.axes i) = (z i : ℂ)) (hp : ∀ i, 0 ≤ z i) :
    ν = weight C.q (row fun i ↦ (z i).natAbs) := by
  apply C.axes.ext
  intro i
  have h : ((z i).natAbs : ℤ) = z i := by have := hp i; omega
  rw [hz,C.weight_axes]
  simp only [row, Complex.ofReal_natCast]
  exact (congrArg (fun a : ℤ ↦ (a : ℂ)) h.symm).trans (Int.cast_natCast _)

/-- A lowest type of the odd special orthogonal group always has a
short partition with the given nonnegative plane degrees. -/
theorem exists_odd_partition (M : Matrices D n true)
    (hD : D.HasKillingNorm) (T : CompactTorusMap D M.axes 1)
    (hN : N = 2*n + true.toNat) (c : RationalRepresentation A₀ V) :
    ∃ (δ : CompactType A₀) (μ : Fin N → ℕ), Admissible N μ ∧ column μ 1 ≤ n ∧
      D.IsLowest c δ ∧ D.IsHighestWeight δ (weight M.q (planeRow hN μ)) := by
  obtain ⟨δ,hδ⟩ := T.exists_lowest one_ne_zero c
  obtain ⟨ν,hν,_⟩ := hδ.2
  obtain ⟨z,hz,ha,hs,hp⟩ := M.signed_highest_weight hD T hν
  have hv := signed_partition ha hs
  refine ⟨δ,planePartition N (fun i ↦ (z i).natAbs),planePartition_admissible hN hv,
    planePartition_short hv,hδ,?_⟩
  rw [planeRow_planePartition,← M.weight_eq_of_nonnegative z hz (hp rfl)]
  exact hν

private theorem signed_row_axes (M : Matrices D (m+1) false)
    (z : Fin (m+1) → ℤ) (i : Fin (m+1)) :
    rowWeight (D := D) M.e z (M.axes i) = (z i : ℂ) := by
  have he (j : Fin (m+1)) : M.e j (M.axes i) = if i = j then 1 else 0 :=
    M.axes_apply i j
  simp only [rowWeight,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,he,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- The sign of the last compact coordinate distinguishes the two
orientations when a lowest partition has full length. -/
theorem exists_even_partition (M : Matrices D (m+1) false)
    (hD : D.HasKillingNorm) (T : CompactTorusMap D M.axes 1)
    (hN : N = 2*(m+1) + false.toNat) (hn : m+1 ≤ N)
    (c : RationalRepresentation A₀ V) :
    ∃ (δ : CompactType A₀) (μ : Fin N → ℕ), Admissible N μ ∧ column μ 1 ≤ m+1 ∧
      D.IsLowest c δ ∧ M.Constituent (restrictRow hn μ) δ := by
  obtain ⟨δ,hδ⟩ := T.exists_lowest one_ne_zero c
  obtain ⟨ν,hν,_⟩ := hδ.2
  obtain ⟨z,hz,ha,hs,_⟩ := M.signed_highest_weight hD T hν
  let v : Fin (m+1) → ℕ := fun i ↦ (z i).natAbs
  have hv : Antitone v := signed_partition ha hs
  have had := planePartition_admissible hN hv
  have hshort := planePartition_short (N := N) hv
  refine ⟨δ,planePartition N v,had,hshort,hδ,?_⟩
  have he : restrictRow hn (planePartition N v) = v := by
    have ht := (planeRow_restrictRow hN hn had hshort).symm.trans (planeRow_planePartition hN v)
    funext i
    exact Nat.cast_injective (R := ℝ) (congrFun ht i)
  rw [he]
  by_cases hp : 0 ≤ z (Fin.last m)
  · left
    have hz' (i) : 0 ≤ z i := hp.trans (ha (Fin.le_last i))
    exact (M.weight_eq_of_nonnegative z hz hz') ▸ hν
  right
  have heq : negative v = z := by
    funext i
    unfold negative v
    split
    next h => subst i; omega
    next h =>
      have hi : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) h
      have := hs i (Fin.last m) hi
      omega
  refine ⟨show 0 < (z (Fin.last m)).natAbs by omega,?_⟩
  rw [heq]
  have ht : ν = rowWeight (D := D) M.e z := by
    apply M.axes.ext
    intro i
    rw [hz,M.signed_row_axes]
  exact ht ▸ hν

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
