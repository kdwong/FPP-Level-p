import AlgebraicFPP.Symplectic.UnitaryRealRestrictions
import AlgebraicFPP.Symplectic.DualSlots
import AlgebraicFPP.Symplectic.PairAntiStable
import ClassicalFPP.SectionSixBorelCompactCharacter
import ClassicalFPP.SectionSixBorelCompactWeights

/-! Compact exponents in the conjugate principal series. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

open RationalComodule
namespace BlockInductionCoordinates
open ClassicalFPP.SectionSix

theorem negative_exponents {a : Fin (p+q) → ℤ} (ha : HasUnitaryCompactExponents Q.order a) :
    HasUnitaryCompactExponents (Q.order.trans d.dualSlots.symm) (fun i ↦ -a i) := by
  intro i
  have he := ha i
  have ht : (d.dual.block (d.dualSlots.symm (Q.order i)).1).topSize =
      (d.block (Q.order i).1).topSize := by
    change (d.block (Q.order i).1.rev.rev).topSize = _
    rw [Fin.rev_rev]
  have hb : (d.dual.block (d.dualSlots.symm (Q.order i)).1).bottomSize =
      (d.block (Q.order i).1).bottomSize := by
    change (d.block (Q.order i).1.rev.rev).bottomSize = _
    rw [Fin.rev_rev]
  simp only [Equiv.trans_apply,ht,hb,d.dualSlot_content,d.dualSlot_snd,Int.cast_neg,mul_neg,
    neg_inj,neg_eq_zero]
  exact he

private theorem inducing_inverse (k : WithConv (D →ₐ[ℂ] ℂ)) (i : Fin (p+q)) :
    unitaryInducingCartanCoordinate Q (k⁻¹).ofConv i =
      (unitaryInducingCartanCoordinate Q k.ofConv i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h := congrArg (fun T : M ↦ T i i)
    ((map_mul (unitaryBorelCompactPointMatrix Q) (k⁻¹) k).symm.trans
      ((congrArg (unitaryBorelCompactPointMatrix Q) (inv_mul_cancel k)).trans
        (map_one (unitaryBorelCompactPointMatrix Q))))
  simpa only [unitaryBorelCompactPointMatrix_diagonal,Matrix.diagonal_mul,
    Matrix.diagonal_apply_eq,Matrix.one_apply_eq] using h

theorem real_coordinate (k : WithConv (D →ₐ[ℂ] ℂ)) (i : Fin (p+q)) :
    conj (unitaryInducingCartanCoordinate Q (Q.realCartan.point k).ofConv i) =
      (unitaryInducingCartanCoordinate Q k.ofConv i)⁻¹ := by
  let r := Q.cartanRestriction.comp Q.restriction
  have hr (x) : Q.realCartan.equiv (r x) = r (F.conjugation.coordinate.equiv x) := by
    change Q.realCartan.equiv (Q.cartanRestriction (Q.restriction x)) = _
    rw [Q.realCartan_apply,Q.realLevi_apply]
    rfl
  have he := split_coordinate_star_apply Q (pointPullback r k) i i
  have hinv : pointPullback r (k⁻¹) = (pointPullback r k)⁻¹ :=
    map_inv (pointPullback (F := ℂ) r) k
  rw [← PairAntiEquiv.point_real hr,← hinv] at he
  change unitaryInducingCartanCoordinate Q (Q.realCartan.point k).ofConv i =
    conj (unitaryInducingCartanCoordinate Q (k⁻¹).ofConv i) at he
  rw [he,Complex.conj_conj,Q.inducing_inverse]

theorem real_character (k : WithConv (D →ₐ[ℂ] ℂ)) (a : Fin (p+q) → ℤ) :
    conj (∏ i, unitaryInducingCartanCoordinate Q (Q.realCartan.point k).ofConv i ^ a i) =
      ∏ i, unitaryInducingCartanCoordinate Q k.ofConv i ^ (-a i) := by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zpow₀,Q.real_coordinate,_root_.inv_zpow,_root_.zpow_neg]

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
