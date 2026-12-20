import ClassicalFPP.SplitSymplecticEndCompactLineCharacter
import ClassicalFPP.ParabolicParameterCharacters
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The split parameter on the real symplectic line parabolic

The action of the real line parabolic on its distinguished isotropic line
defines `realLineCharacter`. Its logarithmic absolute value is additive,
and exponentiation against a complex parameter gives the corresponding
unnormalized split character. This character is trivial on the compact
intersection because its real line scalars have absolute value one.
-/

noncomputable section
open Matrix ClassicalFPP.NormalizedParabolic

namespace ClassicalFPP.SplitSymplecticEnd

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (n : ℕ) (i : Fin n)
local notation "P" => realLineParabolic n i

/-- The logarithm of the absolute value of the parabolic line scalar. -/
def logRealLineCharacter : P →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (Real.log (realLineCharacter n i g).val)
  map_one' := by simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change Real.log ((realLineCharacter n i (g * h)).val) =
      Real.log (realLineCharacter n i g).val +
        Real.log (realLineCharacter n i h).val
    rw [map_mul, Units.val_mul, Real.log_mul
      (Units.ne_zero (realLineCharacter n i g))
      (Units.ne_zero (realLineCharacter n i h))]

/-- The unnormalized split character corresponding to a complex parameter. -/
def realLineParameterCharacter (x : ℂ) : P →* ℂˣ :=
  parameterCharacter (logRealLineCharacter n i)
    (x • Algebra.linearMap ℝ ℂ)

theorem realLineParameterCharacter_apply (x : ℂ) (g : P) :
    (realLineParameterCharacter n i x g : ℂ) =
      Complex.exp (x * (Real.log (realLineCharacter n i g).val : ℂ)) := by
  rfl

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "r" => Fintype.card (Unit ⊕ J)
local notation "i₀" => ((Fintype.equivFin (Unit ⊕ J)) (Sum.inl ()))

theorem logRealLineCharacter_compact :
    (logRealLineCharacter r i₀).comp (compactParabolicInclusion (J := J)) = 1 := by
  apply MonoidHom.ext
  intro c
  apply Multiplicative.toAdd.injective
  change Real.log (realLineCharacter r i₀ (compactParabolicInclusion c)).val = 0
  change Real.log (realLineScalar r i₀ (compactParabolicInclusion c)) = 0
  rw [lineScalar_on_compact c]
  have hs : c.1.val * c.1.val = (1 : ℝ) := by
    simpa using c.1.property.1
  have hne : c.1.val ≠ 0 := by
    intro hz
    simp [hz] at hs
  have hl := congrArg Real.log hs
  rw [Real.log_mul hne hne, Real.log_one] at hl
  linarith

theorem realLineParameterCharacter_compact (x : ℂ) :
    (realLineParameterCharacter r i₀ x).comp
      (compactParabolicInclusion (J := J)) = 1 := by
  exact parameterCharacter_comp (logRealLineCharacter r i₀)
    (x • Algebra.linearMap ℝ ℂ)
    (compactParabolicInclusion (J := J)) logRealLineCharacter_compact

end ClassicalFPP.SplitSymplecticEnd
