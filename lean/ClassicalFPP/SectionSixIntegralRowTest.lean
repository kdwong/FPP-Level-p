import ClassicalFPP.SectionSixSecondCoordinate

/-! A Cartan element bounding the weights of the defining representation. -/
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

/-- A forbidden raising power is strictly beyond the largest defining
weight evaluated at a suitable element. In an odd row the zero shift is
allowed only if the last coordinate is strictly positive. -/
theorem integral_row_test (hr : Function.Injective r) (Y : H) (γ : Dual ℂ H)
    (hγ : γ Y = 2) (hprop : ∃ c : ℂ, ∀ j, e j Y = c * e.repr γ j)
    (hY : RowCoroot e r ε Y) (x y : I → ℝ)
    (hx : Antitone fun i ↦ x (r i)) (hxpos : ∀ i, 0 ≤ x (r i))
    (hy : ∀ i k, i < k → |y (r k)| ≤ y (r i))
    (hypos : ε = 1 → ∀ i, 0 ≤ y (r i))
    (hzero : ε = 1 → ∀ i, x (r i) = 0 → ∃ k, y (r k) ≠ x (r k))
    (m : ℕ) (hm : realCoordinateWeightMap e x Y = (m : ℂ)) :
    ∃ (Z : H) (B : ℝ), 0 ≤ B ∧
      B < ((realCoordinateWeightMap e y - realCoordinateWeightMap e x) Z +
        ((m : ℂ) + 1) * γ Z).re ∧
      (∀ j, |(e j Z).re| ≤ B) ∧ (∀ j, (∀ i, r i ≠ j) → e j Z = 0) := by
  have norm (B : ℝ) (h : B < (realCoordinateWeightMap e y Y).re +
      (realCoordinateWeightMap e x Y).re + 2) :
      B < ((realCoordinateWeightMap e y - realCoordinateWeightMap e x) Y +
        ((m : ℂ) + 1) * γ Y).re := by
    rw [LinearMap.sub_apply,hγ,← hm]
    norm_num [Complex.mul_re]
    linarith
  rcases hY with ⟨hε,i,he⟩ | ⟨i,k,hik,he | he⟩
  · by_cases hz : x (r i) = 0 ∧ y (r i) = 0
    · obtain ⟨k,hk⟩ := hzero hε i hz.1
      obtain ⟨Z,hZ,hs,hB,h₀⟩ := second_coordinate e r Y γ hγ hprop x y i he hz.1 hz.2 k hk
      refine ⟨Z,2,by norm_num,?_,hB,h₀⟩
      rw [hZ,Complex.add_re]
      norm_num [Complex.mul_re] at hs ⊢
      linarith [Nat.cast_nonneg (α := ℝ) m]
    refine ⟨Y,2,by norm_num,norm _ ?_,?_,fun j h ↦ by rw [he,if_neg (h i)]⟩
    · rw [axis_eval e y Y _ _ he,axis_eval e x Y _ _ he]
      norm_num [Complex.mul_re]
      by_contra h
      exact hz ⟨by linarith [hxpos i,hypos hε i],by linarith [hxpos i,hypos hε i]⟩
    intro j
    rw [he]
    split_ifs <;> norm_num
  · have he' (j) : e j Y = (if r i = j then 1 else 0) + (if r k = j then -1 else 0) := by
      rw [he,sub_eq_add_neg]
      split_ifs <;> simp
    refine ⟨Y,1,by norm_num,norm _ ?_,?_,fun j h ↦ by rw [he,if_neg (h i),if_neg (h k),sub_zero]⟩
    · rw [pair_eval e y Y _ _ _ he',pair_eval e x Y _ _ _ he']
      simp
      linarith [(abs_le.mp (hy i k hik)).2,hx hik.le]
    intro j
    rw [he]
    split_ifs <;> norm_num
  refine ⟨Y,1,by norm_num,norm _ ?_,?_,fun j h ↦ by rw [he,if_neg (h i),if_neg (h k),add_zero]⟩
  · rw [pair_eval e y Y _ _ 1 he,pair_eval e x Y _ _ 1 he]
    simp
    linarith [(abs_le.mp (hy i k hik)).1,hxpos i,hxpos k]
  intro j
  rw [he]
  by_cases h : r i = j
  · rw [if_pos h,if_neg (fun h' ↦ hik.ne (hr (h.trans h'.symm)))]
    norm_num
  rw [if_neg h]
  split_ifs <;> norm_num

end ClassicalFPP.SectionSix
