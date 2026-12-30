import AlgebraicFPP.Symplectic.FibreRealization
import ClassicalFPP.EnvelopingPolynomialConjugation
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Abel

/-! An elementary change of order within a matrix block fixes
the centre of the universal enveloping algebra. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction.Fibre
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type*} {w : I → ℝ} {u : J → ℝ}

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

def FixesCenter (e : L ≃ₗ⁅ℂ⁆ L) : Prop :=
  ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
    TauCeti.UniversalEnvelopingAlgebra.map ℂ e.toLieHom z.val = z.val

theorem FixesCenter.trans {e f : L ≃ₗ⁅ℂ⁆ L} (he : FixesCenter e) (hf : FixesCenter f) :
    FixesCenter (e.trans f) := by
  intro z
  change TauCeti.UniversalEnvelopingAlgebra.map ℂ
    (f.toLieHom.comp e.toLieHom) z.val = z.val
  rw [TauCeti.UniversalEnvelopingAlgebra.map_comp,AlgHom.comp_apply,he z,hf z]

variable [Fintype I] [DecidableEq I]
local notation "A" => Matrix I I ℂ

private theorem unit_product (i j k l : I) :
    single i j (1 : ℂ) * single k l 1 =
      if j = k then single i l 1 else 0 := by
  by_cases h : j = k
  · subst k
    simp
  · rw [if_neg h]
    apply single_mul_single_of_ne
    exact h

private def elementary (x y : A) := (1 + x) * y * (1 - x)

private theorem swap_units (i j : I) (h : i ≠ j) (k : I) :
    let U : A := single i j 1
    let V : A := single j i 1
    elementary U (elementary (-V) (elementary U (single k k 1))) =
      single (Equiv.swap i j k) (Equiv.swap i j k) 1 := by
  dsimp only [elementary]
  by_cases hi : k = i
  · subst k
    simp only [Equiv.swap_apply_left,add_mul,mul_add,sub_mul,mul_sub,
      neg_mul,mul_neg,one_mul,mul_one,mul_zero,zero_mul,unit_product,
      h,h.symm,↓reduceIte] <;> abel
  by_cases hj : k = j
  · subst k
    simp only [Equiv.swap_apply_right,add_mul,mul_add,sub_mul,mul_sub,
      neg_mul,mul_neg,one_mul,mul_one,mul_zero,zero_mul,unit_product,
      h,h.symm,↓reduceIte] <;> abel
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [add_mul,mul_add,sub_mul,mul_sub,neg_mul,mul_neg,one_mul,mul_one,
    mul_zero,zero_mul,unit_product,h,h.symm,hi,Ne.symm hi,hj,Ne.symm hj,↓reduceIte] <;> abel

namespace Realization
variable (D : Realization L w)

theorem transposition {i j : I} (h : i ≠ j) (hw : w i = w j) :
    ∃ e : L ≃ₗ⁅ℂ⁆ L, FixesCenter e ∧ ∀ (k : I) (x : L),
      D.matrix x = single k k 1 →
        D.matrix (e x) = single (Equiv.swap i j k) (Equiv.swap i j k) 1 := by
  have support (r s : I) (hr : w r = w s) : Supported w (single r s 1) := by
    intro a b hab
    apply single_apply_of_ne
    rintro ⟨rfl,rfl⟩
    exact hab hr
  obtain ⟨Y,hY⟩ := D.onto _ (support i j hw)
  obtain ⟨Z,hZ⟩ := D.onto _ (support j i hw.symm)
  let F : L →ₗ⁅ℂ⁆ (A) :=
    { toFun := fun x ↦ D.matrix x
      map_add' := fun x y ↦ map_add D.matrix x y
      map_smul' := fun z x ↦ map_smul D.matrix z x
      map_lie' := fun {x y} ↦ D.matrix.map_lie x y }
  have hin : Function.Injective F := D.inj
  change F Y = single i j 1 at hY
  change F Z = single j i 1 at hZ
  obtain ⟨e,he,hc⟩ := exists_squareZeroLieConjugation F hin Y (by
    rw [hY,unit_product,if_neg h.symm])
  obtain ⟨f,hf,hd⟩ := exists_squareZeroLieConjugation F hin (-Z) (by
    rw [map_neg,hZ,neg_mul_neg,unit_product,if_neg h])
  refine ⟨(e.trans f).trans e,FixesCenter.trans (FixesCenter.trans hc hd) hc,?_⟩
  intro k x hx
  change F x = single k k 1 at hx
  change F (e (f (e x))) = _
  rw [he,hf,he,hx,hY,map_neg,hZ]
  exact swap_units i j h k

end Realization
end ClassicalFPP.PolarRestriction.Fibre
