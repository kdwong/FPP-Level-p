import AlgebraicFPP.Symplectic.DualInduction
import AlgebraicFPP.Symplectic.UnitaryConjugateSeries

/-! The induced-series premise for conjugation follows from the two
induction adjunctions and the matrix definitions. -/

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


namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

open RationalComodule


theorem InInducedSeries.conjugate (sep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    {X : Representations.{0} P} (h : C.InInducedSeries d X) :
    C.InInducedSeries d.dual (X.conjugateModule F.conjugation sep) := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := h
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  exact ⟨B,D,hB,hD,hBH,hDH,Q.dualCoordinates,Q.dual_selects sep hQ⟩

theorem conjugate_series (C : UnitaryMatrixCoordinates F)
    (sep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (std : C.IsStandard) :
    C.ConjugateSeries sep :=
  fun d hd _ ↦ InInducedSeries.conjugate (C := C) (d := d) sep (std.2.2 d hd).2.2

end UnitaryMatrixCoordinates
end ClassicalFPP
