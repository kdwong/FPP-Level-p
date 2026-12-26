import ClassicalFPP.SectionSevenRowCoroot

/-! Recovering the two dominance conditions from compact
highest-weight inequalities. -/

noncomputable section
open Module ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSeven

variable {I H : Type} [Fintype I] [DecidableEq I] [AddCommGroup H] [Module ℂ H]
  {n ε : ℕ} (e : Basis I ℂ (Dual ℂ H)) (r : Fin n → I)

/-- Nonnegative evaluation on positive coroots from one orthogonal row. -/
def RowDominance (ε : ℕ) (T : H) (χ : Dual ℂ H) : Prop :=
  ∀ α ∈ compactRowCoordinateRoots (Fin ε) (fun i ↦ e (r i)),
    0 < (α T).re → ∃ Y : H, α Y = 2 ∧ (∃ c : ℂ, ∀ j, e j Y = c * e.repr α j) ∧
      0 ≤ (χ Y).re

theorem RowDominance.conditions {T : H} {χ : Dual ℂ H}
    (dom : RowDominance e r ε T χ) (hr : Function.Injective r)
    (hp : ∀ i, 0 < (e (r i) T).re) (hs : StrictAnti fun i ↦ (e (r i) T).re) :
    (∀ i j, i < j → |(e.repr χ (r j)).re| ≤ (e.repr χ (r i)).re) ∧
    (ε = 1 → ∀ i, 0 ≤ (e.repr χ (r i)).re) := by
  have hpos (α : Dual ℂ H) (h : 0 < (α T).re)
      (h₁ : (Nonempty (Fin ε) ∧ ∃ i, α = e (r i) ∨ α = -e (r i)) ∨
        ∃ i j, i ≠ j ∧ (α = e (r i) - e (r j) ∨ α = e (r i) + e (r j) ∨
          α = -(e (r i) + e (r j)))) :=
    dom α ⟨by rintro rfl; simp at h,h₁⟩ h
  constructor
  · intro i j hij
    have hne := hr.ne hij.ne
    have h₁ : 0 < ((e (r i) - e (r j)) T).re := by
      simpa only [LinearMap.sub_apply,Complex.sub_re,sub_pos] using hs hij
    have h₂ : 0 < ((e (r i) + e (r j)) T).re := by
      rw [LinearMap.add_apply,Complex.add_re]
      exact add_pos (hp i) (hp j)
    obtain ⟨Y,hY,⟨c,hc⟩,h⟩ := hpos _ h₁ (.inr ⟨i,j,hij.ne,.inl rfl⟩)
    obtain ⟨Z,hZ,⟨d,hd⟩,h'⟩ := hpos _ h₂ (.inr ⟨i,j,hij.ne,.inr (.inl rfl)⟩)
    simp only [LinearMap.sub_apply,hc,map_sub,Basis.repr_self,Finsupp.sub_apply,
      Finsupp.single_apply,hne,hne.symm,↓reduceIte] at hY
    simp only [LinearMap.add_apply,hd,map_add,Basis.repr_self,Finsupp.add_apply,
      Finsupp.single_apply,hne,hne.symm,↓reduceIte] at hZ
    have hc' : c = 1 := by linear_combination hY / 2
    have hd' : d = 1 := by linear_combination hZ / 2
    have eq₁ : χ Y = e.repr χ (r i) - e.repr χ (r j) := by
      conv_lhs => rw [← e.sum_repr χ,LinearMap.sum_apply]
      simp [LinearMap.smul_apply, Finsupp.single_apply, smul_eq_mul,hc,hc',
        mul_sub,Finset.sum_sub_distrib]
    have eq₂ : χ Z = e.repr χ (r i) + e.repr χ (r j) := by
      conv_lhs => rw [← e.sum_repr χ,LinearMap.sum_apply]
      simp [LinearMap.smul_apply, Finsupp.single_apply, smul_eq_mul,hd,hd',
        mul_add,Finset.sum_add_distrib]
    rw [eq₁,Complex.sub_re] at h
    rw [eq₂,Complex.add_re] at h'
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro hε i
  have : Nonempty (Fin ε) := ⟨⟨0,by omega⟩⟩
  obtain ⟨Y,hY,⟨c,hc⟩,h⟩ := hpos _ (hp i) (.inl ⟨this,i,.inl rfl⟩)
  have h2 : c = 2 := by simpa [hc] using hY
  have eq : χ Y = e.repr χ (r i) * 2 := by
    conv_lhs => rw [← e.sum_repr χ,LinearMap.sum_apply]
    simp [LinearMap.smul_apply, Finsupp.single_apply, smul_eq_mul,hc,h2]
  rw [eq] at h
  norm_num [Complex.mul_re] at h
  linarith

end ClassicalFPP.SectionSeven
