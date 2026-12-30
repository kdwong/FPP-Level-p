import ClassicalFPP.CompactTypeTransport
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.SectionFourOriginalProductHighestFactors

/-! Compact-type occurrence under an equivalence of coordinate algebras. -/

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ClassicalFPP

variable {A B W : Type*} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [AddCommGroup W] [Module ℂ W]

/-- Transporting the prescribed compact type forward is equivalent to
restricting the target representation along the inverse equivalence. -/
theorem compactType_occurs_equiv_inverse
    (E : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B))
    (sigma : CompactType A) (d : RationalRepresentation B W) :
    (corestrictCompactType E.toBialgHom.toCoalgHom E.injective sigma).Occurs d ↔
      sigma.Occurs (corestrictRationalComodule E.symm.toBialgHom.toCoalgHom d) := by
  have h := compactType_occurs_corestrict_iff E.toBialgHom.toCoalgHom E.injective sigma
    (corestrictRationalComodule E.symm.toBialgHom.toCoalgHom d)
  have hE : E.symm.symm = E := by
    ext x
    rfl
  have hc := corestrictRationalComodule_equiv_cancel E.symm d
  rw [hE] at hc
  rw [hc] at h
  exact h

end ClassicalFPP
