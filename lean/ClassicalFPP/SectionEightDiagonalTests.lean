import ClassicalFPP.SectionEightAreaEvaluation

/-! The diagonal torus in each compact special linear factor is
sufficient to bound the exterior-square multiplicity. -/
noncomputable section
open Matrix
open scoped Classical Matrix ComplexConjugate
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 2600

variable {r δ : ℕ}
local notation "I" => Index r δ

/-- The diagonal entries $1,-1$ on plane $i$, zero elsewhere. -/
def test (i : Fin r) : I → ℂ
  | .inl (a,j) => if j = i then (if a = 0 then 1 else -1) else 0
  | .inr _ => 0

theorem test_axis_ne (i : Fin r) (a : Fin 2) : test (δ := δ) i (axis i a) ≠ 0 := by
  fin_cases a <;> simp [test,axis]

theorem test_off (i : Fin r) (b : I) (h : ∀ a, b ≠ axis i a) : test i b = 0 := by
  rcases b with ⟨a,j⟩|b
  · have hj : j ≠ i := by rintro rfl; exact h a rfl
    simp [test,hj]
  rfl

private theorem areaDual_off (y : Fin r → ℂ) (i : Fin r) (a : Fin 2) (b : I)
    (h : ∀ u, b ≠ axis i u) : areaDual δ y (basic (axis i a) b) = 0 := by
  change pairing I (areaTensor δ y) (basic (axis i a) b) = _
  rw [pairing_basic]
  rcases b with ⟨u,j⟩|b
  · have hj : j ≠ i := by rintro rfl; exact h u rfl
    simp [areaTensor,areas,axis,blockDiagonal_apply,hj.symm]
  rfl

/-- A functional of weight zero for all the plane tori is a unique
linear combination of the area forms. A remaining single coordinate
contributes no exterior square. -/
theorem areaDual_of_tests (hδ : δ ≤ 1) (f : Module.Dual ℂ (alternating I))
    (h : ∀ i : Fin r, ∀ p q : I, (test i p + test i q) * f (basic p q) = 0) :
    ∃! y, f = areaDual δ y := by
  let y (i : Fin r) := f (basic (axis i 0) (axis i 1))
  have he (i : Fin r) : f (basic (axis i 0) (axis i 1)) =
      areaDual δ y (basic (axis i 0) (axis i 1)) := (areaDual_plane y i).symm
  have hx (i : Fin r) (a : Fin 2) (b : I) :
      f (basic (axis i a) b) = areaDual δ y (basic (axis i a) b) := by
    by_cases hb : ∃ u, b = axis i u
    · obtain ⟨u,rfl⟩ := hb
      fin_cases a <;> fin_cases u
      · simp [basic_self]
      · exact he i
      · rw [basic_swap,map_neg,map_neg]
        exact congrArg Neg.neg (he i)
      simp [basic_self]
    have hb' : ∀ u, b ≠ axis i u := not_exists.mp hb
    rw [areaDual_off y i a b hb']
    have hh := h i (axis i a) b
    rw [test_off i b hb',add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (test_axis_ne i a)
  have hf : f = areaDual δ y := by
    apply ext_basic
    rintro (⟨a,i⟩|p) q
    · exact hx i a q
    rcases q with ⟨a,i⟩|q
    · rw [basic_swap,map_neg,map_neg]
      exact congrArg Neg.neg (hx i a (.inr p))
    have hp : p = q := Fin.ext (by omega)
    subst p
    simp [basic_self]
  exact ⟨y,hf,fun z hz ↦ areaDual_injective r δ (hz.symm.trans hf)⟩

end ClassicalFPP.SectionEight.Areas
