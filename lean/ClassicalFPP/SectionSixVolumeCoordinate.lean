import ClassicalFPP.SectionSixPolarStar
import ClassicalFPP.SectionSixAxisForms

/-! Polar and volume pairings on coordinate exterior tensors. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

open Set Set.powersetCard
variable {I : Type} [Fintype I] [LinearOrder I] {n : ℕ}

theorem axis_coordinate (S : powersetCard I n) :
    exteriorPower.ιMultiDual ℂ n (Pi.basisFun ℂ I) S = (axisExteriorBasis n).coord S := by
  apply (axisExteriorBasis n).ext
  intro T
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  rw [axisExteriorBasis, exteriorPower.basis_apply]
  by_cases h : S = T
  · subst T
    rw [if_pos rfl]
    exact exteriorPower.ιMultiDual_apply_diag ℂ n (Pi.basisFun ℂ I) S
  rw [if_neg (Ne.symm h)]
  exact exteriorPower.ιMultiDual_apply_nondiag ℂ n (Pi.basisFun ℂ I) S T h

theorem volume_top (h : Fintype.card I = 2 * n) (x : ⋀[ℂ]^(n+n) (I → ℂ)) :
    x = middleVolume h x • axisExteriorBasis _ (topColumn h) := by
  let b := axisExteriorBasis (I := I) (n+n)
  have he : ∀ S : powersetCard I (n+n), S = topColumn h := by
    intro S
    exact Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      exact ((show (topColumn h).val.card = n+n from (topColumn h).prop).trans
        (show S.val.card = n+n from S.prop).symm).le))
  have hx := (b.sum_repr x).symm
  rw [Finset.sum_eq_single (topColumn h) (fun i _ hn ↦ (hn (he i)).elim) (by simp)] at hx
  exact hx

theorem volume_coordinate (h : Fintype.card I = 2 * n) (S : powersetCard I n)
    (w : ⋀[ℂ]^n (I → ℂ)) :
    middleVolume h (wedgeProduct w (axisExteriorBasis _ (complementaryColumn S h))) =
      middleHodgeCoefficient h S * (axisExteriorBasis _).coord S w := by
  let b := axisExteriorBasis (I := I) n
  let C := complementaryColumn S h
  have he : (exteriorVolumePair (j := n) (k := n) (middleVolume h)).flip (b C) =
      middleHodgeCoefficient h S • b.coord S := by
    apply b.ext
    intro T
    change middleVolume h (wedgeProduct (b T) (b C)) =
      middleHodgeCoefficient h S • b.coord S (b T)
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    by_cases hT : T = S
    · subst T; rw [if_pos rfl, smul_eq_mul, mul_one]; rfl
    have hd : ¬ Disjoint T.val C.val := by
      intro hh
      exact hT (Subtype.ext (Finset.eq_of_subset_of_card_le (disjoint_compl_right_iff.mp hh)
        ((show S.val.card = n from S.prop).trans (show T.val.card = n from T.prop).symm).le))
    have hw : wedgeProduct (b T) (b C) = 0 := by
      apply Subtype.ext
      let e := Pi.basisFun ℂ I
      change (e.exteriorPower n T : ExteriorAlgebra ℂ (I → ℂ)) * (e.exteriorPower n C) = 0
      rw [← ExteriorAlgebra.basis_eq_coe_basis, ← ExteriorAlgebra.basis_eq_coe_basis]
      exact ExteriorAlgebra.basis_mul_of_not_disjoint e T C hd
    rw [hw, map_zero, if_neg hT, smul_zero]
  exact LinearMap.congr_fun he w

namespace IntegralDatum
variable (R : IntegralDatum)
attribute [local instance] IntegralDatum.axisOrder

def exchange : Module.End ℂ R.SmallSpace := LinearMap.funLeft ℂ ℂ R.dualAxis

theorem exchange_basis (x : R.Axis) :
    R.exchange (Pi.basisFun ℂ _ x) = Pi.basisFun ℂ _ (R.dualAxis x) := by
  ext i
  change Pi.basisFun ℂ _ x (R.dualAxis i) = _
  simp only [Pi.basisFun_apply, Pi.single_apply, R.dualAxis_involutive.eq_iff]

theorem polar_coordinate (S : powersetCard R.Axis n) (w : ⋀[ℂ]^n R.SmallSpace) :
    polarPair R.smallForm n w (exteriorPower.map n R.exchange (axisExteriorBasis n S)) =
      (axisExteriorBasis n).coord S w := by
  rw [← axis_coordinate]
  simp only [polarPair, LinearMap.flip_apply, LinearMap.comp_apply, axisExteriorBasis,
    exteriorPower.basis_apply, exteriorPower.ιMultiDual, exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti]
  congr 2
  apply congrArg (exteriorPower.ιMulti ℂ n)
  funext i
  simp only [Function.comp_apply, R.exchange_basis, R.smallForm_basis, R.dualAxis_involutive _]

end IntegralDatum
end ClassicalFPP.SectionSix
