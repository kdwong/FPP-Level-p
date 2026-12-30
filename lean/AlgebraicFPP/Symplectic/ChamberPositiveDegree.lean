import AlgebraicFPP.Symplectic.ChamberDefiningRealization

/-! For $X^3=X$ on the defining factor, every nonnegative integral eigenvalue is zero or one. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r q : ℕ}
    (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra r))
    (detectingNegative : CompactType (quaternionicCompactCoordinateAlgebra q))

theorem hEndPositiveDegreeZeroOrOne (i : Fin r) (hi : i.val = 0)
    (h : OriginalCompactFactorHighest r detectingPositive (minusculeSignedWeight (.inl i)))
    (X : LieAlgebra.Symplectic.sp (Fin r) ℂ) (hX : X.val * X.val * X.val = X.val) (d : ℕ)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ))
    (hw : w ≠ 0)
    (he : (quaternionicCompactMatrixAction r detectingPositive.action X).rTensor
          (Fin detectingNegative.dim → ℂ) w = (d : ℂ) • w) : d = 0 ∨ d = 1 := by
  obtain ⟨detectingPositiveDefining, hDetectingPositiveDefining⟩ :=
    Chamber.hDetectingPositiveDefining detectingPositive i hi h
  let A := quaternionicCompactMatrixAction r detectingPositive.action X
  let B := A.rTensor (Fin detectingNegative.dim → ℂ)
  have hA (v : Fin detectingPositive.dim → ℂ) : A (A (A v)) = A v := by
    apply detectingPositiveDefining.injective
    simp only [A, hDetectingPositiveDefining, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hX]
  have hB (v : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
      B (B (B v)) = B v := by
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul v z => simp only [B, LinearMap.rTensor_tmul, hA]
    | add u v hu hv => simp only [map_add, hu, hv]
  have hscalar : (((d : ℂ) * d * d) - d) • w = 0 := by
    change B w = (d : ℂ) • w at he
    have hd := hB w
    simp only [he, map_smul, smul_smul, ← mul_assoc] at hd
    exact (sub_smul ((d : ℂ) * d * d) (d : ℂ) w).trans (sub_eq_zero.mpr hd)
  have hcoefficient : ((d : ℂ) * d * d) - d = 0 :=
    (smul_eq_zero.mp hscalar).resolve_right hw
  have hproduct : (d : ℂ) * ((d : ℂ) - 1) * ((d : ℂ) + 1) = 0 := by
    calc
      _ = ((d : ℂ) * d * d) - d := by ring
      _ = 0 := hcoefficient
  rcases mul_eq_zero.mp hproduct with h | h
  · rcases mul_eq_zero.mp h with h | h
    · left
      exact_mod_cast h
    · right
      have hd : (d : ℂ) = 1 := sub_eq_zero.mp h
      exact_mod_cast hd
  · have hd : d + 1 = 0 := by exact_mod_cast h
    omega

end ClassicalFPP.SectionFive.Chamber
