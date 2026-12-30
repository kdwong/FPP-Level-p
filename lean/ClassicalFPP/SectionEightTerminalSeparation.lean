import ClassicalFPP.SectionEightTerminalEntries

/-! The opposite root vectors separate both terminal rows. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)

open SectionSix SectionSeven

variable (hd : n = 2*(r+1)+δ)
local notation "j₀" => Fin.last r
local notation "a" => planeFirst hd (j₀)
local notation "b" => planeSecond hd (j₀)
local notation "E" => C.splitPositive hd (j₀)
local notation "F" => C.splitNegative hd (j₀)
local notation "T" => ((C.splitCoroot hd (j₀) : P.k) : 𝔤)
local notation "W" => C.splitAxis hd (j₀)
local notation "I₀" => Fin 2 × Fin δ
local notation "E₁" i:arg => C.positivePlane (firstIndex hd i) (extraIndex hd i)
local notation "F₁" i:arg => C.negativePlane (firstIndex hd i) (extraIndex hd i)

theorem terminal_positive_zero (hδ : δ ≤ 1) {X : 𝔤}
    (hs : ⁅V₀,X⁆ = (2:ℂ) • X)
    (h : ∀ j : Fin (r+1), j ≠ j₀ → ⁅((C.splitCoroot hd j : P.k) : 𝔤),X⁆ = 0)
    (h₀ : C.rowForm F X = 0) (h₁ : ∀ i : I₀, C.rowForm (F₁ i) X = 0) :
    X = 0 := by
  have hcross : ∀ i k : Fin n, L X (.inl i) (.inr k) = 0 := by
    apply terminal_vanish hd hδ (fun i k ↦ L X (.inl i) (.inr k))
    · intro i k
      exact (mem_orthogonalPairingLieAlgebra_iff _ opposite_twice _).mp
        (C.phi X).property (.inl i) (.inr k)
    · exact fun i k he ↦ C.terminal_support hd h i k (.inl he)
    · exact (C.rowForm_negative a b X).symm.trans h₀
    exact fun i ↦ (C.rowForm_negative (firstIndex hd i) (extraIndex hd i) X).symm.trans (h₁ i)
  apply C.defining_injective
  rw [map_zero]
  ext i k
  change L X i k = 0
  rcases i with i|i <;> rcases k with k|k
  · by_contra hn
    have he := C.entry_diagonal_weight hs hn
    norm_num [diagonalEntries,C.scalarElement_coord] at he
  · exact hcross i k
  · by_contra hn
    have he := C.entry_diagonal_weight hs hn
    norm_num [diagonalEntries,C.scalarElement_coord] at he
  by_contra hn
  have he := C.entry_diagonal_weight hs hn
  norm_num [diagonalEntries,C.scalarElement_coord] at he

theorem terminal_negative_zero (hδ : δ ≤ 1) {X : 𝔤}
    (hs : ⁅V₀,X⁆ = (-2:ℂ) • X)
    (h : ∀ j : Fin (r+1), j ≠ j₀ → ⁅((C.splitCoroot hd j : P.k) : 𝔤),X⁆ = 0)
    (h₀ : C.rowForm E X = 0) (h₁ : ∀ i : I₀, C.rowForm (E₁ i) X = 0) :
    X = 0 := by
  have hcross : ∀ i k : Fin n, L X (.inr k) (.inl i) = 0 := by
    apply terminal_vanish hd hδ (fun i k ↦ L X (.inr k) (.inl i))
    · intro i k
      exact (mem_orthogonalPairingLieAlgebra_iff _ opposite_twice _).mp
        (C.phi X).property (.inr k) (.inl i)
    · exact fun i k he ↦ C.terminal_support hd h i k (.inr he)
    · exact (C.rowForm_positive a b X).symm.trans h₀
    exact fun i ↦ (C.rowForm_positive (firstIndex hd i) (extraIndex hd i) X).symm.trans (h₁ i)
  apply C.defining_injective
  rw [map_zero]
  ext i k
  change L X i k = 0
  rcases i with i|i <;> rcases k with k|k
  · by_contra hn
    have he := C.entry_diagonal_weight hs hn
    norm_num [diagonalEntries,C.scalarElement_coord] at he
  · by_contra hn
    have he := C.entry_diagonal_weight hs hn
    norm_num [diagonalEntries,C.scalarElement_coord] at he
  · exact hcross k i
  by_contra hn
  have he := C.entry_diagonal_weight hs hn
  norm_num [diagonalEntries,C.scalarElement_coord] at he

end ClassicalFPP.SectionEight.StarCoordinates
