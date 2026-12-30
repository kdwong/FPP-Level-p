import ClassicalFPP.SphericalActiveRegularScalarSection
import ClassicalFPP.SphericalActiveAdjointDecomposition
import AlgebraicFPP.SphericalSymmetricRestriction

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

variable {k : Type} [LieRing k] [LieAlgebra ℂ k] (j : k →ₗ⁅ℂ⁆ l)
variable (ρ : Matrix T T ℂ →ₗ[ℂ] Matrix T T ℂ)

/-- A regular element of the scalar diagonal section. -/
def regularHeights (i : I) : ℂ := (i.val : ℂ)

theorem regularHeights_injective : Function.Injective (regularHeights (n := n)) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℂ) h)

theorem diagonalSection_mem (h₁ : ρ 1 = 1) (x : I → ℂ) :
    diagonalSection L x ∈ symmetricSpace L ρ := by
  rw [symmetricSpace_iff,diagonalSection_value]
  apply ext_entry
  intro i j
  rw [entry_adjoint,scalarBlocks_entry,scalarBlocks_entry]
  by_cases h : i = j
  · subst j
    simp [h₁]
  · simp [h,Ne.symm h]

theorem regular_section (hK : ∀ Z, Z ∈ j.range ↔ Skew ρ (L Z))
    (hc : ∀ a, ρ a = a → ∃ c : ℂ, a = c • 1)
    (X : l) (hX : X ∈ symmetricSpace L ρ) :
    ∃ (y : I → ℂ) (A : k),
      X = diagonalSection L y + ⁅j A,diagonalSection L regularHeights⁆ := by
  rw [symmetricSpace_iff] at hX
  obtain ⟨y,he⟩ := diagonal_decomposition ρ hc regularHeights regularHeights_injective (L X) hX
  have hm : L.symm (offDiagonalSolution regularHeights (L X)) ∈ j.range := by
    rw [hK,L.apply_symm_apply]
    exact solution_skew ρ _ _ hX
  obtain ⟨A,hA⟩ := hm
  change j A = L.symm (offDiagonalSolution regularHeights (L X)) at hA
  refine ⟨y,A,L.injective ?_⟩
  change L X = L (diagonalSection L y + ⁅j A,diagonalSection L regularHeights⁆)
  rw [map_add,L.map_lie,hA,L.apply_symm_apply,diagonalSection_value,diagonalSection_value]
  exact he

end ClassicalFPP.SectionNine.CompactInduction
