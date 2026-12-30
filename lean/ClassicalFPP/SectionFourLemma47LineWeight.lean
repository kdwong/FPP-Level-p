import SharedGK.Modules.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.Complex.Basic

/-! Recovery of a line parity from the sign of its character. -/

namespace ClassicalFPP.SectionFour

/-- Equality of the values at minus one forces equality of the parities
of an integral weight and a prescribed sign power. -/
theorem lemma47_lineWeight_of_character (β : ℤ) (a : ℕ)
    (h : (((-1 : ℂˣ) ^ β).val : ℂ) = (-1 : ℂ) ^ a) : ∃ r : ℤ, β = (a : ℤ) + 2 * r := by
  let f := Units.map (Int.castRingHom ℂ).toMonoidHom
  have hm (x : ℤ) : f x.negOnePow = (-1 : ℂˣ) ^ x := by
    rw [Int.negOnePow_def, map_zpow]
    congr 1
    apply Units.ext
    simp [f]
  have hu : f β.negOnePow = f (Int.negOnePow a) := by
    rw [hm, hm, zpow_natCast]
    apply Units.ext
    exact h.trans (Units.val_pow_eq_pow_val (-1 : ℂˣ) a).symm
  have hf : Function.Injective f := by
    intro x y he
    apply Units.ext
    have h0 := congrArg (fun u : ℂˣ ↦ u.val) he
    exact Int.cast_injective h0
  obtain ⟨r, hr⟩ := (Int.negOnePow_eq_iff β (a : ℤ)).mp (hf hu)
  exact ⟨r, by omega⟩

end ClassicalFPP.SectionFour
