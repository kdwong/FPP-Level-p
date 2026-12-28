import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

open CategoryTheory

namespace ClassicalFPP

universe v u w

/-- Suppose every morphism from the projective object `T` to `X` factors through
`m ≫ a`, with its first factor parametrized by `f`. If a lift of `p ≫ i` has
zero parameter whenever `p ≫ q = 0`, then passage to the quotient by `q`
preserves the multiplicity space of `T`. -/
theorem postcompose_bijective_of_detected_lifts
    {C : Type u} [Category.{v} C] [Preadditive C]
    {T V W X Y N : C} [Projective T] (i : Y ⟶ X) (q : Y ⟶ N) [Epi q]
    (m : V ⟶ W) (a : W ⟶ X) {L : Type w} [Zero L] (f : L → (T ⟶ V))
    (hf : Function.Surjective f) (hf₀ : f 0 = 0)
    (hm : Function.Surjective (fun g : T ⟶ V ↦ g ≫ m))
    (ha : Function.Surjective (fun g : T ⟶ W ↦ g ≫ a))
    (hi : Function.Injective (fun g : T ⟶ Y ↦ g ≫ i))
    (hd : ∀ (l : L) (p : T ⟶ Y), f l ≫ m ≫ a = p ≫ i → p ≫ q = 0 → l = 0) :
    Function.Bijective (fun p : T ⟶ Y ↦ p ≫ q) := by
  have hzero (p : T ⟶ Y) (hp : p ≫ q = 0) : p = 0 := by
    obtain ⟨b, hb⟩ := ha (p ≫ i)
    obtain ⟨g, hg⟩ := hm b
    obtain ⟨l, hl⟩ := hf g
    have hh : f l ≫ m = b := (congrArg (fun t ↦ t ≫ m) hl).trans hg
    have he : f l ≫ m ≫ a = p ≫ i := (Category.assoc (f l) m a).symm.trans
      ((congrArg (fun t ↦ t ≫ a) hh).trans hb)
    have h₀ := (congrArg f (hd l p he hp)).trans hf₀
    have hp₀ : p ≫ i = 0 := he.symm.trans
      ((congrArg (fun t ↦ t ≫ m ≫ a) h₀).trans Limits.zero_comp)
    exact hi (hp₀.trans Limits.zero_comp.symm)
  refine ⟨?_, fun p ↦ Projective.factors p q⟩
  intro p p' e
  apply sub_eq_zero.mp
  apply hzero
  rw [Preadditive.sub_comp]
  exact sub_eq_zero.mpr e

end ClassicalFPP
