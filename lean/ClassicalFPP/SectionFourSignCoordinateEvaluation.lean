import SharedGK.Modules.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Evaluation of the coordinate characters at a finite diagonal sign point. -/

noncomputable section

open scoped BigOperators

namespace ClassicalFPP.SectionFour.SignCoordinateEvaluation

/-- The character group of the finite diagonal sign group. -/
abbrev Characters (n : ℕ) := Multiplicative (Fin n → ZMod 2)

/-- Its complex coordinate algebra. -/
abbrev CoordinateAlgebra (n : ℕ) := MonoidAlgebra ℂ (Characters n)

/-- The coordinate character of the indicated axis. -/
def coordinate (n : ℕ) (i : Fin n) : CoordinateAlgebra n :=
  MonoidAlgebra.of ℂ (Characters n) (Multiplicative.ofAdd (Pi.single i 1))

variable {n : ℕ}

private def signBit : Multiplicative (ZMod 2) →* ℂ where
  toFun a := if a.toAdd = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    change (if a.toAdd + b.toAdd = 0 then (1 : ℂ) else -1) =
      (if a.toAdd = 0 then 1 else -1) * (if b.toAdd = 0 then 1 else -1)
    have hbits : ∀ x y : ZMod 2,
        (if x + y = 0 then (1 : ℤ) else -1) =
          (if x = 0 then 1 else -1) * (if y = 0 then 1 else -1) := by
      decide
    simpa only [apply_ite, map_mul, map_neg, map_one] using
      congrArg (Int.castRingHom ℂ) (hbits a.toAdd b.toAdd)


private def zeroSignSubsetCharacter (U : Finset (Fin n)) : Characters n →* ℂ where
  toFun g := ∏ i ∈ U, signBit (Multiplicative.ofAdd (g.toAdd i))
  map_one' := by simp
  map_mul' g k := by
    change (∏ i ∈ U, signBit (Multiplicative.ofAdd (g.toAdd i + k.toAdd i))) = _
    simp only [ofAdd_add, map_mul, Finset.prod_mul_distrib]

/-- The sign point whose negative coordinates are exactly the elements of `U`. -/
def point (U : Finset (Fin n)) : CoordinateAlgebra n →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (Characters n) (zeroSignSubsetCharacter U)

theorem point_coordinate (U : Finset (Fin n)) (i : Fin n) :
    point U (coordinate n i) = if i ∈ U then -1 else 1 := by
  rw [point, coordinate, MonoidAlgebra.lift_of]
  change (∏ j ∈ U, signBit (Multiplicative.ofAdd ((Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j))) = _
  have h (j : Fin n) : signBit (Multiplicative.ofAdd ((Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j)) =
      if j = i then -1 else 1 := by
    by_cases h : j = i <;> simp [Pi.single_apply, h, signBit]
  simp only [h, Finset.prod_ite_eq']

/-- Evaluation of the character of a subset is the product of its prescribed signs. -/
theorem point_character (S U : Finset (Fin n)) :
    point U (∏ i ∈ S, coordinate n i) = (-1 : ℂ) ^ (S ∩ U).card := by
  rw [map_prod]
  rw [show (∏ i ∈ S, point U (coordinate n i)) =
      ∏ i ∈ S.filter (fun i ↦ i ∈ U), (-1 : ℂ) by
    rw [Finset.prod_filter]
    simp only [point_coordinate]]
  rw [Finset.filter_mem_eq_inter, Finset.prod_const]

end ClassicalFPP.SectionFour.SignCoordinateEvaluation
