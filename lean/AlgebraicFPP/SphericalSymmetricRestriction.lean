import ClassicalFPP.SphericalActiveTranspositions
import ClassicalFPP.SphericalActiveScalarSection
import AlgebraicFPP.InvariantPermutations
import AlgebraicFPP.InvariantDiagonalPolynomial

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


variable {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (L : l ≃ₗ⁅ℂ⁆ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ))

open ABPTV
open scoped TensorProduct
variable {k : Type} [LieRing k] [LieAlgebra ℂ k] (j : k →ₗ⁅ℂ⁆ l)

/-- The diagonal section in the given matrix coordinates. -/
def diagonalSection : (I → ℂ) →ₗ[ℂ] l :=
  L.symm.toLinearEquiv.toLinearMap.comp scalarSection

theorem diagonalSection_value (x : I → ℂ) :
    L (diagonalSection L x) = scalarBlocks T x :=
  L.apply_symm_apply _

theorem diagonalSection_sum (x : I → ℂ) :
    diagonalSection L x = ∑ i, x i • L.symm (axis T i) := by
  change L.symm (scalarSection x) = _
  rw [scalarSection_eq,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul L.symm _ _

/-- The restriction of an infinitesimally compact-invariant polynomial
to the scalar blocks is a polynomial in the power sums. -/
theorem diagonalSection_symmetric (ρ : Small → Small)
    (hc : ∀ z : ℂ, ρ (z • 1) = z • 1)
    (hK : ∀ Z, Z ∈ j.range ↔ Skew ρ (L Z))
    {d : ℕ} (f : Module.Dual ℂ (Sym[ℂ]^d l))
    (hf : ∀ A, InvariantAt f (j A)) :
    (fun x ↦ diagonalValue f (diagonalSection L x)) ∈
      Algebra.adjoin ℂ (Set.range (PowerSums.power (ι := I))) := by
  apply polynomial_diagonal_mem
  intro σ x
  rw [diagonalSection_sum,diagonalSection_sum]
  refine diagonal_permutations f (fun i ↦ L.symm (axis T i)) ?_ σ x
  intro a b hab
  have hX : L.symm (planeRotation T a b) ∈ j.range := by
    rw [hK,L.apply_symm_apply]
    exact planeRotation_skew ρ hc a b
  obtain ⟨A,hA⟩ := hX
  change j A = L.symm (planeRotation T a b) at hA
  refine ⟨j A,hf A,?_,?_⟩
  · intro i
    rw [hA,← map_add,← L.symm.map_lie,planeRotation_swap_pair a b hab,map_zero]
  · intro i
    rw [hA,← map_sub,← L.symm.map_lie,← L.symm.map_lie,
      planeRotation_swap_square a b hab,map_neg]

end ClassicalFPP.SectionNine.CompactInduction
