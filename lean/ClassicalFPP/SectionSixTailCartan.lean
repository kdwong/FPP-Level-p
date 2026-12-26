import ClassicalFPP.SectionSixShapeTrace
import ClassicalFPP.SectionSixTailTransfer

/-! Restriction of the compact Cartan to the two terminal rows. -/

noncomputable section
open Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSix

variable {m n u s : ℕ}

private theorem tail_difference (α : Weight m) (hu : u ≤ m) (w : Fin u → ℤ)
    (x : Fin m → ℂ) (y : Fin u → ℂ) (h : ∀ i, y i = x (tailIndex hu i)) :
    (∑ i, (w i : ℂ) * y i) - (∑ i, ((tailWeight α hu i : ℤ) : ℂ) * y i) =
      (∑ j, (extendRow α hu w j : ℂ) * x j) - ∑ j, ((α j : ℤ) : ℂ) * x j := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hinj : Function.Injective (tailIndex hu) := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  refine Fintype.sum_of_injective _ hinj _ _ ?_ ?_
  · intro j hj
    have h₀ : ¬ m - u ≤ j.val := fun he ↦ hj
      ⟨⟨j.val - (m-u), by omega⟩, Fin.ext (Nat.add_sub_of_le he)⟩
    simp only [extendRow, dif_neg h₀, sub_self]
  · intro i
    rw [h, extendRow_tail]
    rfl

variable {A A₁ g g₁ : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  {P : CartanPair A g} {D : CompactWeightData P}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D.h)}
  {e' : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D₁.h)}
  {hu : u ≤ m} {hs : s ≤ n} {r : D.h →ₗ[ℂ] D₁.h}

/-- The residual coordinates are the final coordinates of each compact row. -/
def TailCartan (e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D.h))
    (e' : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D₁.h))
    (hu : u ≤ m) (hs : s ≤ n) (r : D.h →ₗ[ℂ] D₁.h) : Prop :=
  (∀ i H, e' (.inl i) (r H) = e (.inl (tailIndex hu i)) H) ∧
    ∀ i H, e' (.inr i) (r H) = e (.inr (tailIndex hs i)) H

theorem TailCartan.difference (h : TailCartan e e' hu hs r)
    (α : Weight m) (β : Weight n) (w : Fin u → ℤ) (w' : Fin s → ℤ) :
    (signedRows e' w w' - integralRows e' (tailWeight α hu) (tailWeight β hs)).comp r =
      signedRows e (extendRow α hu w) (extendRow β hs w') - integralRows e α β := by
  apply LinearMap.ext
  intro H
  simp only [integralRows, LinearMap.comp_apply, LinearMap.sub_apply, signedRows_eval,
    add_sub_add_comm]
  exact congrArg₂ (· + ·)
    (tail_difference α hu w (fun i ↦ e (.inl i) H) (fun i ↦ e' (.inl i) (r H)) (fun i ↦ h.1 i H))
    (tail_difference β hs w' (fun i ↦ e (.inr i) H) (fun i ↦ e' (.inr i) (r H)) (fun i ↦ h.2 i H))

end ClassicalFPP.SectionSix
