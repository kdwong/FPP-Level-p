import ClassicalFPP.SectionFourOriginalFullRho

/-! The complementary roots for the leading moving block in type C. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

/-- For a leading block of `p` coordinates, the product of the ambient
long element with the Levi long element reverses and negates the moving
coordinates and fixes the remaining coordinates. This is its coordinate action. -/
def movingBlockComplementCoordinates {n : ℕ} (p : ℕ) (hp : p ≤ n) (b : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ if hi : i.val < p then -b ⟨p - 1 - i.val, by omega⟩ else b i

/-- The complementary positive roots are precisely the mixed roots and
the sum roots in the moving block. The latter include the long roots
on the moving coordinates. -/
theorem originalOrderedPositiveRoot_negative_on_movingBlockComplement
    {n p : ℕ} (hp : p ≤ n) (b : Fin n → ℝ) (hb : StrictAnti b)
    (hpos : ∀ i, 0 < b i) (a : OrderedPositiveCRoot n) :
    (originalOrderedPositiveRoot n a
      (originalNativeFullCartanParameter n (movingBlockComplementCoordinates p hp b))).re < 0 ↔
        a.val.1.val < p ∧ (p ≤ a.val.2.1.val ∨ a.val.2.2 = true) := by
  let i := a.val.1
  let j := a.val.2.1
  let q := a.val.2.2
  let z := movingBlockComplementCoordinates p hp b
  have hval : (originalOrderedPositiveRoot n a (originalNativeFullCartanParameter n z)).re =
      z i + if q then z j else -z j := by
    cases hq : a.val.2.2 <;>
      simp [originalOrderedPositiveRoot, originalFullCoordinate, hq,
        originalNativeFullCartanCoordinates_parameter, i, j, q]
  have hij : i ≤ j := a.property.1
  have hlt (h : q = false) : i < j := by
    apply lt_of_le_of_ne hij
    intro he
    have hs : q = true := a.property.2 he
    rw [h] at hs
    cases hs
  rw [hval]
  change z i + (if q then z j else -z j) < 0 ↔ i.val < p ∧ (p ≤ j.val ∨ q = true)
  by_cases hi : i.val < p
  · let i' : Fin n := ⟨p - 1 - i.val, by omega⟩
    have hzi : z i = -b i' := dif_pos hi
    by_cases hj : j.val < p
    · let j' : Fin n := ⟨p - 1 - j.val, by omega⟩
      have hzj : z j = -b j' := dif_pos hj
      rw [hzi, hzj]
      cases hq : q
      · have hrev : j' < i' := by
          have h : i.val < j.val := hlt hq
          change p - 1 - j.val < p - 1 - i.val
          omega
        simp [hi, not_le_of_gt hj, not_lt_of_ge (hb hrev).le]
      · have hn : -b i' + -b j' < 0 := by linarith [hpos i', hpos j']
        simp [hi, hn]
    · have hzj : z j = b j := dif_neg hj
      have hrev : i' < j := by
        change p - 1 - i.val < j.val
        omega
      rw [hzi, hzj]
      cases hq : q
      · have hn : -b i' + -b j < 0 := by linarith [hpos i', hpos j]
        simp [hi, le_of_not_gt hj, hn]
      · have hn : -b i' + b j < 0 := by linarith [hb hrev]
        simp [hi, le_of_not_gt hj, hn]
  · have hiJ : i.val ≤ j.val := hij
    have hj : ¬ j.val < p := fun h ↦ hi (lt_of_le_of_lt hiJ h)
    rw [show z i = b i from dif_neg hi, show z j = b j from dif_neg hj]
    cases hq : q
    · simp [hi, not_lt_of_ge (hb (hlt hq)).le]
    · have hn : 0 < b i + b j := by linarith [hpos i, hpos j]
      simp [hi, not_lt_of_gt hn]

end ClassicalFPP.SectionFour
