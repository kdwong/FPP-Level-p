import AlgebraicFPP.FibreBasisChange

/-! Conjugation of individual matrix summands under a change of basis. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace PolarRestriction.Fibre
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {w t z : I → ℝ} {x : ℝ}
  (e : J ≃ {i // w i = x}) (f : J ≃ {i // t i = x}) (g : J ≃ {i // z i = x})

local notation "M" => Matrix I I ℂ
local notation "N" => Matrix J J ℂ

variable (A B : Matrix I I ℂ)

/-- A change of basis preserving labels restricts to a change of
basis of each labelled eigenspace. -/
def blockUnit (ha : Respects w t A) (hb : Respects t w B)
    (hab : A * B = 1) (hba : B * A = 1) : GeneralLinearGroup J ℂ :=
  ⟨between e f A,between f e B,
    by rw [← between_mul e f e A B ha,hab,between_one],
    by rw [← between_mul f e f B A hb,hba,between_one]⟩

theorem sandwich_extend (ha : Respects w t A) (hb : Respects t w B) (X : N) :
    A * extend f X * B = extend e (between e f A * X * between f e B) := by
  have hx := extend_inside f X
  apply restrict_injective e (Inside.sandwich ha hx hb) (extend_inside e _)
  rw [restrict_extend]
  change between e e (A * extend f X * B) = _
  rw [between_mul e f e _ _ (ha.mul hx.supported),between_mul e f f A _ ha]
  change _ * restrict f (extend f X) * _ = _
  rw [restrict_extend]

theorem conjugate_extend (ha : Respects w t A) (hb : Respects t w B)
    (hab : A * B = 1) (hba : B * A = 1) (X : N) :
    let a := blockUnit e f A B ha hb hab hba
    B * extend e (a.val * X * (a⁻¹).val) * A = extend f X := by
  let a := blockUnit e f A B ha hb hab hba
  dsimp only
  rw [sandwich_extend f e B A hb ha]
  change extend f ((a⁻¹).val * (a.val * X * (a⁻¹).val) * a.val) = _
  rw [← mul_assoc,← mul_assoc,Units.inv_mul,one_mul,mul_assoc,Units.inv_mul,mul_one]

end PolarRestriction.Fibre

end ClassicalFPP
