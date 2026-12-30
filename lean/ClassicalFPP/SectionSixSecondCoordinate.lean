import ClassicalFPP.SectionSevenRowEstimate

/-! The integral wall in an odd orthogonal row. A defining weight which
is nonzero away from the wall has a second nonzero coordinate after raising. -/
noncomputable section
open Module ClassicalFPP.SectionSeven
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 2100
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSix

variable {I H : Type} [Fintype I] [DecidableEq I] [AddCommGroup H] [Module ℂ H]
  [FiniteDimensional ℂ H] {n ε : ℕ} (e : Basis I ℂ (Dual ℂ H)) (r : Fin n → I)

/-- The short coroot does not distinguish the two weights when its value
on the original and the shifted highest weight is zero. Perturb its
coordinate vector by a signed unit at an index where the weights differ. -/
theorem second_coordinate (Y : H) (γ : Dual ℂ H)
    (hγ : γ Y = 2) (hprop : ∃ c : ℂ, ∀ j, e j Y = c * e.repr γ j)
    (x y : I → ℝ) (i : Fin n) (he : ∀ j, e j Y = if r i = j then 2 else 0)
    (hx : x (r i) = 0) (hy : y (r i) = 0) (k : Fin n) (hk : y (r k) ≠ x (r k)) :
    ∃ Z : H, γ Z = 2 ∧
      0 < ((realCoordinateWeightMap e y - realCoordinateWeightMap e x) Z).re ∧
      (∀ j, |(e j Z).re| ≤ 2) ∧ (∀ j, (∀ a, r a ≠ j) → e j Z = 0) := by
  have hik : r i ≠ r k := fun h ↦ hk (by rw [← h,hy,hx])
  obtain ⟨c,hc⟩ := hprop
  have hc0 : c ≠ 0 := by
    have h := hc (r i)
    rw [he, if_pos rfl] at h
    intro h₀
    norm_num [h₀] at h
  let T := (Module.evalEquiv ℂ H).symm (e.coord (r k))
  have ht (j) : e j T = if r k = j then 1 else 0 := by
    dsimp only [T]
    rw [Module.apply_evalEquiv_symm_apply,Basis.coord_apply,
      Basis.repr_self,Finsupp.single_apply]
    simp [eq_comm]
  have h₀ : γ T = 0 := by
    dsimp only [T]
    rw [Module.apply_evalEquiv_symm_apply,Basis.coord_apply]
    apply (mul_eq_zero.mp (show c * e.repr γ (r k) = 0 by rw [← hc,he,if_neg hik])).resolve_left hc0
  obtain ⟨d,hd,hpos⟩ : ∃ d : ℂ, (d = 1 ∨ d = -1) ∧
      0 < (d * ((y (r k) : ℂ) - (x (r k) : ℂ))).re := by
    rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨-1,.inr rfl,by simp; linarith⟩
    exact ⟨1,.inl rfl,by simp; linarith⟩
  refine ⟨Y + d • T, by rw [map_add,map_smul,hγ,h₀,smul_zero,add_zero],?_,?_,?_⟩
  · rw [map_add,map_smul,LinearMap.sub_apply,LinearMap.sub_apply,
      axis_eval e y Y _ _ he,axis_eval e x Y _ _ he,
      axis_eval e y T _ _ ht,axis_eval e x T _ _ ht,hx,hy]
    simpa [smul_eq_mul] using hpos
  · intro j
    rw [map_add,map_smul,he,ht]
    by_cases hj : r i = j
    · rw [if_pos hj,if_neg (fun h ↦ hik (hj.trans h.symm))]
      norm_num
    rw [if_neg hj]
    rcases hd with rfl|rfl <;> split_ifs <;> norm_num
  intro j hj
  rw [map_add,map_smul,he,ht,if_neg (hj i),if_neg (hj k),smul_zero,add_zero]

end ClassicalFPP.SectionSix
