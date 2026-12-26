import ClassicalFPP.SectionSixCompactRootCoordinates
import ClassicalFPP.SectionSixRealWeightCoordinates

/-! Positive coroots of one compact row in the dual coordinates
of the original Cartan. -/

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

/-- The three positive coroots, respectively of the forms 2eᵢ,
eᵢ−eⱼ and eᵢ+eⱼ on the indicated row. -/
def RowCoroot (ε : ℕ) (Y : H) : Prop :=
  (ε = 1 ∧ ∃ i, ∀ j, e j Y = if r i = j then 2 else 0) ∨
  ∃ i k, i < k ∧ ((∀ j, e j Y = (if r i = j then 1 else 0) - (if r k = j then 1 else 0)) ∨
    (∀ j, e j Y = (if r i = j then 1 else 0) + (if r k = j then 1 else 0)))

omit [Fintype I] in
theorem row_coroot (hε : ε ≤ 1) (hr : Function.Injective r)
    (T Y : H) (α : Dual ℂ H)
    (hp : ∀ i, 0 < (e (r i) T).re) (hs : StrictAnti fun i ↦ (e (r i) T).re)
    (root : α ∈ compactRowCoordinateRoots (Fin ε) (fun i ↦ e (r i)))
    (pos : 0 < (α T).re) (hnorm : α Y = 2)
    (prop : ∃ c : ℂ, ∀ j, e j Y = c * e.repr α j) :
    RowCoroot e r ε Y := by
  obtain ⟨c,hc⟩ := prop
  rcases root.2 with ⟨⟨z⟩,i,rfl | rfl⟩ | ⟨i,k,hik,rfl | rfl | rfl⟩
  · have hε' : ε = 1 := Nat.le_antisymm hε (Nat.succ_le_of_lt ((Nat.zero_le z.val).trans_lt z.isLt))
    refine Or.inl ⟨hε',i,fun j ↦ ?_⟩
    have h : c = 2 := by simpa [hc] using hnorm
    rw [hc,h,Basis.repr_self,Finsupp.single_apply]
    simp
  · simp only [LinearMap.neg_apply,Complex.neg_re] at pos
    linarith [hp i]
  · have h : i < k := hs.lt_iff_gt.mp (by
      simpa only [LinearMap.sub_apply,Complex.sub_re,sub_pos] using pos)
    have hrik := hr.ne hik
    simp only [LinearMap.sub_apply,hc,map_sub,Basis.repr_self,Finsupp.sub_apply,
      Finsupp.single_apply,hrik,hrik.symm, ↓reduceIte] at hnorm
    have h1 : c = 1 := by linear_combination hnorm / 2
    exact Or.inr ⟨i,k,h,Or.inl fun j ↦ by
      rw [hc,h1,one_mul,map_sub,Finsupp.sub_apply,Basis.repr_self,Basis.repr_self,
        Finsupp.single_apply,Finsupp.single_apply]⟩
  · have hrik := hr.ne hik
    simp only [LinearMap.add_apply,hc,map_add,Basis.repr_self,Finsupp.add_apply,
      Finsupp.single_apply,hrik,hrik.symm, ↓reduceIte] at hnorm
    have h1 : c = 1 := by linear_combination hnorm / 2
    have he (j : I) : e j Y = (if r i = j then 1 else 0) + (if r k = j then 1 else 0) := by
      rw [hc,h1,one_mul,map_add,Finsupp.add_apply,Basis.repr_self,Basis.repr_self,
        Finsupp.single_apply,Finsupp.single_apply]
    rcases lt_or_gt_of_ne hik with h | h
    · exact Or.inr ⟨i,k,h,Or.inr he⟩
    exact Or.inr ⟨k,i,h,Or.inr fun j ↦ (he j).trans (add_comm _ _)⟩
  · simp only [LinearMap.neg_apply,LinearMap.add_apply,Complex.neg_re,Complex.add_re] at pos
    linarith [hp i,hp k]

theorem axis_eval (x : I → ℝ) (Y : H) (i : I) (c : ℂ)
    (hy : ∀ j, e j Y = if i = j then c else 0) :
    realCoordinateWeightMap e x Y = (x i : ℂ) * c := by
  have he := LinearMap.congr_fun (show ∑ j, e.repr (realCoordinateWeightMap e x) j • e j =
    realCoordinateWeightMap e x from e.sum_repr _) Y
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hy,
    realCoordinateWeightMap_coefficients] using he.symm

theorem pair_eval (x : I → ℝ) (Y : H) (i k : I) (c : ℂ)
    (hy : ∀ j, e j Y = (if i = j then 1 else 0) + (if k = j then c else 0)) :
    realCoordinateWeightMap e x Y = (x i : ℂ) + (x k : ℂ) * c := by
  have he := LinearMap.congr_fun (show ∑ j, e.repr (realCoordinateWeightMap e x) j • e j =
    realCoordinateWeightMap e x from e.sum_repr _) Y
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hy,
    realCoordinateWeightMap_coefficients, mul_add, Finset.sum_add_distrib] using he.symm

end ClassicalFPP.SectionSeven
