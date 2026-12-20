import ClassicalFPP.SectionFourZeroGradeCoordinates
import ClassicalFPP.SectionFourOriginalProductHighestFactors

/-! Occurring compact highest types under the inverse zero-grading equivalence. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem inverse_compactType_with_property
    {A B W : Type} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℝ B] [AddCommGroup W] [Module ℂ W]
    (f : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B))
    (d : RationalRepresentation A W) (δ : CompactType B)
    (P : ∀ k : ℕ, RationalRepresentation A (Fin k → ℂ) → Prop)
    (hδ : δ.Occurs (corestrictRationalComodule f.toBialgHom.toCoalgHom d))
    (hP : P δ.dim (corestrictRationalComodule f.symm.toBialgHom.toCoalgHom δ.action)) :
    ∃ τ : CompactType A, τ.Occurs d ∧ P τ.dim τ.action := by
  let τ := corestrictCompactType f.symm.toBialgHom.toCoalgHom f.symm.injective δ
  have hτ : τ.Occurs d := by
    have he := (compactType_occurs_corestrict_iff f.symm.toBialgHom.toCoalgHom
      f.symm.injective δ (corestrictRationalComodule f.toBialgHom.toCoalgHom d)).mpr hδ
    have hcanc := corestrictRationalComodule_equiv_cancel
      (B := ℂ ⊗[ℝ] A) (C := ℂ ⊗[ℝ] B) (V := W) f d
    exact Eq.mp (congrArg (fun ρ : RationalRepresentation A W ↦ τ.Occurs ρ) hcanc) he
  exact ⟨τ, hτ, hP⟩

private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

/-- Every occurring original compact type on a zero-graded factor comes
from an occurring type on that actual factor, with a nonzero vector
satisfying the native Cartan and positive-root highest equations. -/
theorem zeroGrade_inverse_highest_type
    (m : ℕ) (c : Fin m → ℝ) (hc : c = 0)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : RationalRepresentation (compactLeviCoordinateAlgebra m c) W)
    (δ : CompactType (compactSymplecticCoordinateAlgebra m))
    (η : Module.Dual ℂ (originalNativeCompactCartan m))
    (hδ : δ.Occurs
      (corestrictRationalComodule (zeroGradeCoordinateEquiv c hc).toBialgHom.toCoalgHom d))
    (hη : (originalNativeCompactWeightData m).IsHighestWeight δ η) :
    ∃ τ : CompactType (compactLeviCoordinateAlgebra m c), τ.Occurs d ∧
      ∃ v : Fin τ.dim → ℂ, OriginalNativeMatrixHighestVector c τ.action
        (originalNativeCompactWeightCoordinates m η) v := by
  exact inverse_compactType_with_property (zeroGradeCoordinateEquiv c hc) d δ
    (fun k a ↦ ∃ v : Fin k → ℂ, OriginalNativeMatrixHighestVector c a
      (originalNativeCompactWeightCoordinates m η) v) hδ
    (zeroGradeCompact_native_of_highest c hc δ η hη)

end ClassicalFPP.SectionFour
