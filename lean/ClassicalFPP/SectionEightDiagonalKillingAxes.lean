import ClassicalFPP.SectionEightDiagonalKillingPermutation

/-! All compact coordinate axes are orthogonal and have equal Killing length, including in rank two. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "o₀" => opposite (n := n)
local notation "M" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (o₀))
local notation "E" i:arg => ((C.axes i).val.val : 𝔤)
local notation "B" => killingForm ℂ (𝔤)

theorem killing_off_diagonal {i j : Fin n} (h : i ≠ j) :
    B (E i) (E j) = 0 := by
  let e : Equiv.Perm (J) := Equiv.swap (.inl i) (.inr i)
  have he : ∀ z, e (opposite z) = opposite (e z) := by
    rintro (k|k) <;> by_cases hk : k = i <;>
      simp [e,opposite,Equiv.swap_apply_def,hk]
  have hx : ∀ z, diagonalEntries (C.coords (-C.axes i)) (e z) =
      diagonalEntries (C.coords (C.axes i)) z := by
    rintro (k|k) <;> by_cases hk : k = i <;>
      simp [e,Equiv.swap_apply_def,hk,diagonalEntries,Pi.single_apply]
  have hy : ∀ z, diagonalEntries (C.coords (C.axes j)) (e z) =
      diagonalEntries (C.coords (C.axes j)) z := by
    rintro (k|k) <;> by_cases hk : k = i <;>
      simp [e,Equiv.swap_apply_def,hk,diagonalEntries,h.symm]
  have hr := C.killing_permute e he _ _ _ _ hx hy
  change B (E i) (E j) = B (-(E i)) (E j) at hr
  rw [map_neg,LinearMap.neg_apply] at hr
  exact (mul_eq_zero.mp (show (2 : ℂ) * B (E i) (E j) = 0 by
    rw [two_mul,← sub_neg_eq_add,sub_eq_zero]; exact hr)).resolve_left (by norm_num)

theorem killing_diagonal (i j : Fin n) : B (E i) (E i) = B (E j) (E j) := by
  let s := Equiv.swap i j
  let e : Equiv.Perm (J) := Equiv.sumCongr s s
  have he : ∀ z, e (opposite z) = opposite (e z) := by rintro (k|k) <;> rfl
  have hx : ∀ z, diagonalEntries (C.coords (C.axes j)) (e z) =
      diagonalEntries (C.coords (C.axes i)) z := by
    have hs (k : Fin n) : j = s k ↔ i = k := by
      have hh : s i = s k ↔ i = k := s.injective.eq_iff
      rwa [show s i = j from Equiv.swap_apply_left _ _] at hh
    have hs' (k : Fin n) : s k = j ↔ k = i := by rw [eq_comm,hs,eq_comm]
    rintro (k|k) <;> simp [e,diagonalEntries,Pi.single_apply,hs']
  exact C.killing_permute e he _ _ _ _ hx hx

end StarCoordinates

end ClassicalFPP.SectionEight
