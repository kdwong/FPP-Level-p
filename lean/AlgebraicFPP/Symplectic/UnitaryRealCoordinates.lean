import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.UnitaryHCSeries
import ClassicalFPP.RationalPointSeparation

/-! The compact matrix coordinates and the complex Lie equivalence determine the real form. -/

noncomputable section
open WithConv Matrix Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
    {p q : ℕ}

namespace UnitaryMatrixCoordinates

variable {F G : UnitarySignatureContext P p q}

theorem equal_of_compact_lie {C D : UnitaryMatrixCoordinates F}
    (hk : C.compact = D.compact) (hl : C.lie = D.lie) : C = D := by
  cases C
  cases D
  rw [UnitaryMatrixCoordinates.mk.injEq]
  exact ⟨hk, hl⟩

/-- Two unitary matrix realizations of the same pair, with identical
compact and infinitesimal coordinates, have identical conjugations. -/
theorem conjugation_of_coordinates
    (C : UnitaryMatrixCoordinates F) (D : UnitaryMatrixCoordinates G)
    (hsep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hk : C.compact = D.compact) (hl : C.lie = D.lie) :
    F.conjugation = G.conjugation := by
  have hpt (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) :
      F.conjugation.coordinate.point k = G.conjugation.coordinate.point k := by
    have h := C.compactConjugation k
    rw [hk] at h
    apply D.compact.points.injective
    exact Prod.ext (Units.ext (h.1.trans (D.compactConjugation k).1.symm))
      (Units.ext (h.2.trans (D.compactConjugation k).2.symm))
  have hc : F.conjugation.coordinate.equiv = G.conjugation.coordinate.equiv := by
    apply LinearEquiv.ext
    intro x
    apply hsep
    intro k
    have e := congrArg (fun r : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) ↦ r.ofConv x) (hpt (toConv k))
    exact (starRingEnd ℂ).injective e
  have he : F.conjugation.lie = G.conjugation.lie := by
    apply LinearEquiv.ext
    intro Y
    apply D.lie.injective
    have h := C.lieConjugation Y
    rw [hl] at h
    exact h.trans (D.lieConjugation Y).symm
  have hcoord : F.conjugation.coordinate = G.conjugation.coordinate := by
    generalize F.conjugation.coordinate = a, G.conjugation.coordinate = b at hc ⊢
    cases a
    cases b
    rw [CoordinateConjugation.mk.injEq]
    exact hc
  generalize F.conjugation = a, G.conjugation = b at he hcoord ⊢
  cases a
  cases b
  rw [PairConjugation.mk.injEq]
  exact ⟨hcoord,he⟩

end UnitaryMatrixCoordinates
end ClassicalFPP
