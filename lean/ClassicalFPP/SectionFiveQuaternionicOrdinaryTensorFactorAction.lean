import ClassicalFPP.SectionFiveQuaternionicOrdinaryFactorDifferential

/-! The entire original coefficient carries the previously proved independent tensor action. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 940000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

namespace SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ) (lam : Weight s)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "C" => quaternionicResidualOrdinaryFullCoefficientCoordinates s m lam
local notation "a" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "W" => ⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)

/-- On the entire actual coefficient, a lifted line operator is the
corresponding factor of the old independent tensor representation. -/
theorem quaternionicOrdinaryCoefficientCoordinates_lineLift
    (i : Fin s) (X : a) (v : (Z).V) :
    (C) ((Z).action
      (quaternionicOrdinaryLineLift s m i (quaternionicCompactLineDefiningMatrix X)) v) =
        quaternionicSymmetricTensorFactorLieAction lam i X ((C) v) := by
  classical
  refine (quaternionicResidualOrdinarySymmetricCoefficientCoordinates_action s m lam
    (quaternionicOrdinaryLineLift s m i (quaternionicCompactLineDefiningMatrix X)) v).trans ?_
  have he : piTensorProductDifferential
      (fun j ↦ quaternionicResidualOrdinaryRawLineDifferential s m j (lam j))
      (quaternionicOrdinaryLineLift s m i (quaternionicCompactLineDefiningMatrix X)) =
        quaternionicSymmetricTensorFactorLieAction lam i X := by
    apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ)
      (s := fun j : Fin s ↦ Sym[ℂ]^(lam j) (ℂ × ℂ)))
    intro z
    rw [piTensorProductDifferential_tprod, quaternionicSymmetricTensorFactorLieAction_tprod]
    rw [Finset.sum_eq_single i]
    · rw [quaternionicOrdinaryLineLift_rawLineDifferential, if_pos rfl]
    · intro j _ hji
      rw [quaternionicOrdinaryLineLift_rawLineDifferential, if_neg hji]
      exact (PiTensorProduct.tprod ℂ).map_update_zero z j
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  exact LinearMap.congr_fun he ((C) v)

/-- For the normalized coefficient the same independent factor action
differs only by its prescribed scalar character. -/
theorem quaternionicOrdinaryNormalizedCoefficientCoordinates_lineLift
    (x : Fin s → ℝ) (i : Fin s) (X : a) (v : (Z).V) :
    let Y := quaternionicOrdinaryLineLift s m i (quaternionicCompactLineDefiningMatrix X)
    (C) ((quaternionicResidualOrdinaryNormalizedCoefficient s m lam x).action Y v) =
      quaternionicSymmetricTensorFactorLieAction lam i X ((C) v) +
        (quaternionicResidualOrdinaryLeviParameters s m lam x).differential Y • (C) v := by
  intro Y
  have he := quaternionicResidualOrdinaryNormalizedCoefficientCoordinates_action s m lam x Y v
  have hv := quaternionicResidualOrdinarySymmetricCoefficientCoordinates_action s m lam Y v
  exact he.trans (congrArg₂ (fun u w : W ↦ u + w)
    (hv.symm.trans (quaternionicOrdinaryCoefficientCoordinates_lineLift s m lam i X v))
    (congrArg (fun c : ℂ ↦ c • (C) v)
      (quaternionicResidualOrdinaryLeviParameters_differential s m lam x Y).symm))

end SectionFive
end ClassicalFPP
