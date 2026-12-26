import ClassicalFPP.SectionSevenTailAxis

/-! Change of the ambient compact weight on the retained axes.
The exterior coordinates cancel in the difference. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSeven

variable {a b ε δ r s : ℕ} {α : Weight a} {β : Weight b}
  {A₀ A₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {f : Basis (Fin r ⊕ Fin s) ℂ (Dual ℂ D₁.h)}
  {p : D.h →ₗ[ℂ] D₁.h} {hr : r ≤ a} {hs : s ≤ b}

theorem shifted_pair_difference (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (α : Weight a) (β : Weight b) (i : CompactRowIndex (Fin ε) (Fin a))
    (j : CompactRowIndex (Fin δ) (Fin b)) :
    shiftedRows e (addAxis α i) (addAxis β j) - spinRows e α β =
      compactRowCartanWeight (fun k ↦ e (.inl k)) i +
      compactRowCartanWeight (fun k ↦ e (.inr k)) j := by
  rw [← shiftedRows_add_left,← shiftedRows_add_right,spinRows]
  abel

/-- The map on compact Cartans reads the two terminal strings. -/
structure TailProjection (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (f : Basis (Fin r ⊕ Fin s) ℂ (Dual ℂ D₁.h))
    (p : D.h →ₗ[ℂ] D₁.h) (hr : r ≤ a) (hs : s ≤ b) : Prop where
  left : ∀ i, (f (.inl i)).comp p = e (.inl (tailIndex hr i))
  right : ∀ j, (f (.inr j)).comp p = e (.inr (tailIndex hs j))

theorem TailProjection.shift (π : TailProjection e f p hr hs)
    (α : Weight a) (β : Weight b) (u : Weight r) (v : Weight s)
    (i : CompactRowIndex (Fin ε) (Fin r)) (j : CompactRowIndex (Fin δ) (Fin s)) :
    (shiftedRows f (addAxis u i) (addAxis v j) - spinRows f u v).comp p =
      shiftedRows e (addAxis α (tailAxis hr i)) (addAxis β (tailAxis hs j)) - spinRows e α β := by
  rw [shifted_pair_difference,shifted_pair_difference,LinearMap.add_comp]
  congr 1
  · rcases i with i | i | i <;> simp [compactRowCartanWeight,tailAxis,π.left]
  rcases j with j | j | j <;> simp [compactRowCartanWeight,tailAxis,π.right]

end ClassicalFPP.SectionSeven
