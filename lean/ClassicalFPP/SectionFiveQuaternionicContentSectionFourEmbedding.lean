import ClassicalFPP.SectionFiveQuaternionicContentSectionFourQuotient
import ClassicalFPP.SectionFiveQuaternionicProductCoordinateExt
import ClassicalFPP.SectionFourCompactLeviLevelCoordinates

/-! An embedding of the actual content-centralizer algebra into the Section 4 compact Levi algebra. -/

noncomputable section

set_option maxHeartbeats 150000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

def quotientAlgHom {T S : Type*} [CommRing T] [HopfAlgebra ℂ T]
    [CommRing S] [Algebra ℂ S] (J : TauCeti.HopfIdeal ℂ T) (f : T →ₐ[ℂ] S)
    (hf : J.toIdeal ≤ RingHom.ker f.toRingHom) :
    CommHopfAlgCat.quotient (CommHopfAlgCat.of ℂ T) J →ₐ[ℂ] S :=
  Ideal.Quotient.liftₐ J.toIdeal f (fun _ hx ↦ hf hx)

theorem blockLevi_map {I R S : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [CommRing S] (f : R →+* S)
    (g : Matrix.GeneralLinearGroup I R) (k : Matrix.GeneralLinearGroup I S)
    (h : Matrix.GeneralLinearGroup.map f g = k) :
    (Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose).map f =
      Matrix.fromBlocks k.val 0 0 (k⁻¹).val.transpose := by
  subst k
  ext (i | i) (j | j) <;> first | rfl | exact map_zero f

variable {p q : ℕ} (α : Weight p) (β : Weight q)
  (hα : Antitone α) (hβ : Antitone β)

local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (p + q)
  (quaternionicContentSignedLevelsFin α β)
local notation "Q" => quaternionicContentCompactLeviCoordinateAlgebra α β
local notation "Idx" => (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)

attribute [local irreducible] quaternionicContentSectionFourProductEval
  quaternionicContentSectionFourCoordinateMap quaternionicContentCentralizerHopfIdeal
  compactLeviHopfIdeal quaternionicCompactHopfIdeal

include hα hβ

/-- Evaluation of the actual content-centralizer quotient on the Section 4 Levi. -/
def quaternionicContentSectionFourReverse : Q →ₐ[ℂ] B := by
  let r := quotientAlgHom
    (T := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) (S := B)
    (quaternionicContentCentralizerHopfIdeal α β)
    (quaternionicContentSectionFourProductEval α β hα hβ)
    (quaternionicContentCentralizerIdeal_le_sectionFourProductEval_ker α β hα hβ)
  exact r

/-- The descended evaluation agrees with the original product evaluation. -/
theorem quaternionicContentSectionFourReverse_comp_restriction :
    (quaternionicContentSectionFourReverse α β hα hβ).comp
      (quaternionicContentCompactLeviRestriction α β).hom.toAlgHom =
        quaternionicContentSectionFourProductEval α β hα hβ := by
  exact Ideal.Quotient.liftₐ_comp _ _ _

/-- The actual universal matrix evaluates to the Section 4 symplectic Levi matrix. -/
theorem quaternionicContentSectionFourReverse_matrix :
    (quaternionicContentLeviUniversalMatrix α β).map
      (quaternionicContentSectionFourReverse α β hα hβ) =
      Matrix.fromBlocks (quaternionicContentSectionFourUpperSum α β).val 0 0
        ((quaternionicContentSectionFourUpperSum α β)⁻¹).val.transpose := by
  rw [quaternionicContentLeviUniversalMatrix, Matrix.map_map,
    ← AlgHom.coe_comp, quaternionicContentSectionFourReverse_comp_restriction]
  exact quaternionicContentSectionFourProductEval_ambient α β hα hβ

attribute [local irreducible] quaternionicContentSectionFourReverse

/-- The forward comparison carries the Section 4 upper matrix to the actual upper matrix. -/
theorem quaternionicContentSectionFourForward_upper_unit :
    Matrix.GeneralLinearGroup.map
      (quaternionicContentSectionFourCoordinateMap α β hα hβ).toRingHom
      (quaternionicContentSectionFourUpperSum α β) =
        quaternionicContentLeviUniversalGL α β hα hβ := by
  apply Units.ext
  ext i j
  have h := congrArg (fun M ↦ M (finSumFinEquiv i) (finSumFinEquiv j))
    (quaternionicContentSectionFourCoordinateMap_upper α β hα hβ)
  simpa [quaternionicContentSectionFourUpperSum, compactFactorMatrixBlocks,
    quaternionicContentLeviUniversalFinGL, quaternionicContentLeviUniversalGL] using h

/-- The forward comparison carries the Section 4 symplectic matrix to the actual universal matrix. -/
theorem quaternionicContentSectionFourForward_matrix :
    (Matrix.fromBlocks (quaternionicContentSectionFourUpperSum α β).val 0 0
      ((quaternionicContentSectionFourUpperSum α β)⁻¹).val.transpose).map
        (quaternionicContentSectionFourCoordinateMap α β hα hβ) =
      quaternionicContentLeviUniversalMatrix α β := by
  exact (blockLevi_map
    (quaternionicContentSectionFourCoordinateMap α β hα hβ).toRingHom
    (quaternionicContentSectionFourUpperSum α β)
    (quaternionicContentLeviUniversalGL α β hα hβ)
    (quaternionicContentSectionFourForward_upper_unit α β hα hβ)).trans
      (quaternionicContentLeviUniversalMatrix_eq_scalarLevi α β hα hβ).symm

/-- The forward followed by the reverse fixes the actual content-centralizer coordinate algebra. -/
theorem quaternionicContentSectionFourForward_comp_reverse :
    (quaternionicContentSectionFourCoordinateMap α β hα hβ).comp
      (quaternionicContentSectionFourReverse α β hα hβ) = AlgHom.id ℂ Q := by
  apply Ideal.Quotient.algHom_ext ℂ
  apply quaternionicCompactProductCoordinate_ext p q
  change (quaternionicContentLeviUniversalMatrix α β).map
    ((quaternionicContentSectionFourCoordinateMap α β hα hβ).comp
      (quaternionicContentSectionFourReverse α β hα hβ)) =
        quaternionicContentLeviUniversalMatrix α β
  rw [AlgHom.coe_comp, ← Matrix.map_map,
    quaternionicContentSectionFourReverse_matrix,
    quaternionicContentSectionFourForward_matrix]

/-- Evaluation in the Section 4 coordinate algebra is injective on the actual quotient. -/
theorem quaternionicContentSectionFourReverse_injective :
    Function.Injective (quaternionicContentSectionFourReverse α β hα hβ) := by
  have hleft : Function.LeftInverse
      (quaternionicContentSectionFourCoordinateMap α β hα hβ)
      (quaternionicContentSectionFourReverse α β hα hβ) :=
    fun x ↦ AlgHom.congr_fun
      (quaternionicContentSectionFourForward_comp_reverse α β hα hβ) x
  exact hleft.injective

/-- The actual compact content-centralizer coordinate algebra is an integral domain. -/
theorem quaternionicContentCompactLeviCoordinate_isDomain : IsDomain Q := by
  let := compactLeviComplexCoordinate_isDomain (p + q)
    (quaternionicContentSignedLevelsFin α β)
  exact Function.Injective.isDomain
    (quaternionicContentSectionFourReverse α β hα hβ)
    (quaternionicContentSectionFourReverse_injective α β hα hβ)

/-- The actual compact content centralizer has no nontrivial idempotents. -/
theorem quaternionicContentCompactLeviCoordinate_connected (e : Q) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  let := quaternionicContentCompactLeviCoordinate_isDomain α β hα hβ
  have hz : e * (e - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
  exact (mul_eq_zero.mp hz).imp_right (fun h ↦ sub_eq_zero.mp h)

end ClassicalFPP.SectionFive
