import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalTailCartan
import AlgebraicFPP.OrthogonalTailEntries
import ClassicalFPP.SectionSevenRowCost

/-! Pullback of changes of weight and cancellation of the compact shifts on the last axes. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 490000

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

theorem TailProjection.basis_comp (h : TailProjection e f p hr hs) (i : Fin r ⊕ Fin s) :
    (f i).comp p = e (tailSlots hr hs i) := by
  cases i with
  | inl i => exact h.left i
  | inr i => exact h.right i

theorem TailProjection.comp_entry (h : TailProjection e f p hr hs)
    (w : Dual ℂ D₁.h) (i : Fin r ⊕ Fin s) :
    e.repr (w.comp p) (tailSlots hr hs i) = f.repr w i := by
  let g : Dual ℂ D₁.h →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ e.repr (v.comp p) (tailSlots hr hs i)
      map_add' := by intros; rw [LinearMap.add_comp,map_add,Finsupp.add_apply]
      map_smul' := by intros; rw [LinearMap.smul_comp,map_smul,Finsupp.smul_apply]; rfl }
  have he : g = f.coord i := by
    apply f.ext
    intro k
    change e.repr ((f k).comp p) (tailSlots hr hs i) = f.repr (f k) i
    simp only [h.basis_comp,Basis.repr_self,Finsupp.single_apply,(tailSlots hr hs).injective.eq_iff]
  exact LinearMap.congr_fun he w

theorem TailProjection.comp_outside (h : TailProjection e f p hr hs)
    (w : Dual ℂ D₁.h) (k : Fin a ⊕ Fin b) (hk : k ∉ Set.range (tailSlots hr hs)) :
    e.repr (w.comp p) k = 0 := by
  let g : Dual ℂ D₁.h →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ e.repr (v.comp p) k
      map_add' := by intros; rw [LinearMap.add_comp,map_add,Finsupp.add_apply]
      map_smul' := by intros; rw [LinearMap.smul_comp,map_smul,Finsupp.smul_apply]; rfl }
  have he : g = 0 := by
    apply f.ext
    intro i
    change e.repr ((f i).comp p) k = 0
    rw [h.basis_comp,Basis.repr_self,Finsupp.single_apply,if_neg (fun h ↦ hk ⟨i,h⟩)]
  exact LinearMap.congr_fun he w

private theorem shift_at_tail {m n d : ℕ} {v : Fin m → ℂ} {u : Fin n → ℂ}
    (h : n ≤ m) (i : Fin n) (he : v (tailIndex h i) = u i) :
    shiftEntry d v (tailIndex h i) = shiftEntry d u i := by
  have hz : m - ((tailIndex h i).val + 1) = n - (i.val + 1) := by
    change m - (m - n + i.val + 1) = _
    omega
  unfold shiftEntry
  rw [he,hz]

theorem shifted_tail {μ : Dual ℂ D.h} {ν : Dual ℂ D₁.h}
    (h : CompactShift e ε δ) (h₁ : CompactShift f ε δ)
    (he : ∀ i, e.repr μ (tailSlots hr hs i) = f.repr ν i)
    (i : Fin r ⊕ Fin s) :
    e.repr (μ + 2 • D.rho) (tailSlots hr hs i) = f.repr (ν + 2 • D₁.rho) i := by
  rw [two_smul ℕ, two_smul ℕ,← two_smul ℂ,← two_smul ℂ]
  cases i with
  | inl i =>
    exact ((h μ).1 _).trans ((shift_at_tail hr i (he (.inl i))).trans ((h₁ ν).1 i).symm)
  | inr i =>
    exact ((h μ).2 _).trans ((shift_at_tail hs i (he (.inr i))).trans ((h₁ ν).2 i).symm)

#print axioms shifted_tail
end ClassicalFPP.SectionSeven
