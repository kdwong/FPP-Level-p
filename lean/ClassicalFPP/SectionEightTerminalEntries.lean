import ClassicalFPP.SectionEightTerminalRoots

/-! Support of the two terminal rows in isotropic coordinates. -/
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

/-- A nonzero matrix entry determines the adjoint weight of a diagonal element. -/
theorem entry_diagonal_weight {X : 𝔤} {H : D.h} {z₀ : ℂ} {u v : J}
    (h : ⁅((H : P.k) : 𝔤),X⁆ = z₀ • X) (hv : L X u v ≠ 0) :
    z₀ = diagonalEntries (C.coords H) u - diagonalEntries (C.coords H) v := by
  have hm := congrArg L h
  rw [LieHom.map_lie,map_smul,
    show L ((H : P.k) : 𝔤) = diagonal (diagonalEntries (C.coords H)) from C.diag H] at hm
  have hh := congrArg (fun M : Matrix J J ℂ ↦ M u v) hm
  change ⁅diagonal (diagonalEntries (C.coords H)),L X⁆ u v = z₀ * L X u v at hh
  rw [Ring.lie_def,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
  apply mul_right_cancel₀ hv
  rw [← hh,sub_mul,mul_comm (L X u v)]

theorem terminal_support {X : 𝔤}
    (h : ∀ j : Fin (r+1), j ≠ j₀ → ⁅((C.splitCoroot hd j : P.k) : 𝔤),X⁆ = 0)
    (i k : Fin n)
    (he : L X (.inl i) (.inr k) ≠ 0 ∨ L X (.inr k) (.inl i) ≠ 0) :
    2*r ≤ i.val ∧ 2*r ≤ k.val := by
  have hn (j : Fin (r+1)) (hj : j ≠ j₀) : i.val/2 ≠ j.val ∧ k.val/2 ≠ j.val := by
    have hz := (h j hj).trans (zero_smul ℂ X).symm
    rcases he with he|he
    · have hu := C.entry_diagonal_weight hz he
      change (0:ℂ) = C.coords (C.splitCoroot hd j) i -
        -C.coords (C.splitCoroot hd j) k at hu
      rw [C.splitCoroot_coords,C.splitCoroot_coords] at hu
      split_ifs at hu <;> norm_num at hu <;> exact ⟨by assumption,by assumption⟩
    have hu := C.entry_diagonal_weight hz he
    change (0:ℂ) = -C.coords (C.splitCoroot hd j) k -
      C.coords (C.splitCoroot hd j) i at hu
    rw [C.splitCoroot_coords,C.splitCoroot_coords] at hu
    split_ifs at hu <;> norm_num at hu <;> exact ⟨by assumption,by assumption⟩
  constructor
  · by_contra! hi
    exact (hn ⟨i.val/2,by omega⟩ (by simp [Fin.ext_iff]; omega)).1 rfl
  by_contra! hk
  exact (hn ⟨k.val/2,by omega⟩ (by simp [Fin.ext_iff]; omega)).2 rfl

theorem terminal_order (hδ : δ ≤ 1) (i k : Fin n) (hi : 2*r ≤ i.val)
    (hik : i.val < k.val) :
    (i = a ∧ k = b) ∨ ∃ j : I₀, i = firstIndex hd j ∧ k = extraIndex hd j := by
  by_cases hk : k.val < 2*(r+1)
  · left
    simp only [Fin.ext_iff,planeFirst,planeSecond,Fin.val_last]
    omega
  right
  refine ⟨(⟨i.val-2*r,by omega⟩,⟨k.val-2*(r+1),by omega⟩),?_⟩
  simp only [firstIndex,extraIndex,Fin.ext_iff]
  omega

theorem terminal_vanish (hδ : δ ≤ 1) (f : Fin n → Fin n → ℂ)
    (hs : ∀ i k, f k i = -f i k)
    (h : ∀ i k, f i k ≠ 0 → 2*r ≤ i.val ∧ 2*r ≤ k.val)
    (h₀ : f a b = 0) (h₁ : ∀ i : I₀, f (firstIndex hd i) (extraIndex hd i) = 0) :
    ∀ i k, f i k = 0 := by
  have ho (i k : Fin n) (hik : i.val < k.val) : f i k = 0 := by
    by_contra hn
    rcases terminal_order hd hδ i k (h i k hn).1 hik with ⟨rfl,rfl⟩|⟨j,rfl,rfl⟩
    · exact hn h₀
    exact hn (h₁ j)
  intro i k
  rcases lt_trichotomy i k with hlt|rfl|hgt
  · exact ho i k hlt
  · have hh : (2:ℂ) * f i i = 0 := by
      simpa only [two_mul] using eq_neg_iff_add_eq_zero.mp (hs i i)
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  rw [hs,ho k i hgt,neg_zero]

end ClassicalFPP.SectionEight.StarCoordinates
