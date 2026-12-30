import SharedGK.Modules.Basic
import ClassicalFPP.SectionTenRegularForm

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace CompactQuotient

open SectionTen
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (r : A →ₐc[ℂ] B)
  (I : Module.Dual ℂ B) (hI : ∀ p : Points B, ∀ x, I (leftTranslate p x) = I x)

/-- The coefficient of the left translates of a regular function. -/
def coefficient (l : Module.Dual ℂ B) (f : B) : B :=
  LinearMap.tensorComponent l (Coalgebra.comul f)

/-- The coefficient of the right translates of a regular function. -/
def oppositeCoefficient (l : Module.Dual ℂ B) (f : B) : B :=
  LinearMap.tensorComponent l (TensorProduct.comm ℂ B B (Coalgebra.comul f))

private theorem interchange (l m : Module.Dual ℂ B) (f : B) :
    l (coefficient m f) = m (oppositeCoefficient l f) := by
  unfold coefficient oppositeCoefficient
  generalize Coalgebra.comul (R := ℂ) f = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp [LinearMap.tensorComponent_tmul,mul_comm]

theorem coefficient_eval (l : Module.Dual ℂ B) (f : B) (p : Points B) :
    p.ofConv (coefficient l f) = l (leftTranslate p f) :=
  interchange p.ofConv.toLinearMap l f

theorem opposite_eval (l : Module.Dual ℂ B) (f : B) (p : Points B) :
    p.ofConv (oppositeCoefficient l f) = l (coefficient p.ofConv.toLinearMap f) :=
  (interchange l p.ofConv.toLinearMap f).symm

include hB in
theorem opposite_identity (l : Module.Dual ℂ B) (f : B) :
    (1 : Points B).ofConv (oppositeCoefficient l f) = l f := by
  rw [opposite_eval]
  congr 1
  apply hB
  intro x
  change (toConv x).ofConv _ = (toConv x).ofConv _
  rw [coefficient_eval]
  exact (leftTranslate_eval (toConv x) 1 f).trans (by rw [mul_one])

include hB in
theorem opposite_constant (l : Module.Dual ℂ B) (f : B)
    (hf : ∀ x y : Points B, pointPullback r y = (1 : Points A) →
      (x * y).ofConv f = x.ofConv f)
    (p q : Points B) (he : pointPullback r p = pointPullback r q) :
    p.ofConv (oppositeCoefficient l f) = q.ofConv (oppositeCoefficient l f) := by
  rw [opposite_eval,opposite_eval]
  congr 1
  apply hB
  intro z
  change (toConv z).ofConv _ = (toConv z).ofConv _
  rw [coefficient_eval,coefficient_eval]
  change p.ofConv (leftTranslate (toConv z) f) = q.ofConv (leftTranslate (toConv z) f)
  rw [leftTranslate_eval,leftTranslate_eval]
  have h := hf (toConv z * q) (q⁻¹ * p) (by rw [map_mul,map_inv,he,inv_mul_cancel])
  rwa [mul_assoc,mul_inv_cancel_left] at h

include hB hI in
theorem coefficient_descends (f : B) (a : A) :
    ∃ x : A, r x = coefficient (I.comp (LinearMap.mul ℂ B (r a))) f := by
  let m := (I.comp (LinearMap.mul ℂ B f)).comp r.toCoalgHom.toLinearMap
  refine ⟨HopfAlgebra.antipode ℂ (coefficient m a), ?_⟩
  apply hB
  intro z
  let p := toConv z
  change ((pointPullback (F := ℂ) r p)⁻¹).ofConv (coefficient m a) = p.ofConv _
  rw [coefficient_eval, coefficient_eval, ← map_inv]
  change I (f * r (leftTranslate (pointPullback r (p⁻¹)) a)) =
    I (r a * leftTranslate p f)
  rw [restriction_translate hB r, ← hI (p⁻¹) (r a * leftTranslate p f),
    translate_product hB,translate_twice hB,mul_inv_cancel,translate_one hB,mul_comm f]

include hB hI in
theorem coefficient_annihilator (l : Module.Dual ℂ B)
    (hl : ∀ a, l (r a) = 0) (f : B) (a : A) :
    I (r a * oppositeCoefficient l f) = 0 := by
  obtain ⟨x,hx⟩ := coefficient_descends hB r I hI f a
  change (I.comp (LinearMap.mul ℂ B (r a))) _ = 0
  rw [← interchange,← hx,hl]

end CompactQuotient
end ABPTV
end ClassicalFPP
