import AlgebraicFPP.Symplectic.UnitaryInducingOrientations
import ClassicalFPP.SectionFourAmbientInductionCharacter

/-! Determinant translation of the entire two-stage induced series. -/

noncomputable section
open CategoryTheory ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}


open UnitaryBlockDatum RationalComodule Representations

namespace UnitaryMatrixCoordinates

variable {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}

theorem InInducedSeries.of_iso {X Y : Representations.{0} P}
    (h : C.InInducedSeries d X) (e : Y ≅ X) : C.InInducedSeries d Y := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,Z,U,N,i,j,hZ,hU,hi,hj,mi,sj⟩ := h
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  let f : N ⟶ Y := ofMap j hj ≫ e.inv
  have he : Function.Surjective (linearMap e.inv) :=
    (forgetLinear.mapIso e.symm).toLinearEquiv.surjective
  exact ⟨B,D,hB,hD,hBH,hDH,Q,Z,U,N,i,linearMap f,hZ,hU,hi,
    morphism_intertwines f,mi,he.comp sj⟩

private theorem translate_cancel (e : UnitaryBlockDatum p q) (n : ℤ) :
    translateUnitaryDatum (translateUnitaryDatum e (-n)) n = e := by
  cases e
  unfold translateUnitaryDatum
  congr 1
  funext i
  simp [translateUnitaryBlock,add_assoc]

theorem InInducedSeries.twist (n : ℕ) (χ : PairCharacter P)
    (htrace : ∀ x, χ.differential x = (n : ℂ) * (C.lie x).trace)
    (hpoint : ∀ f : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ,
      f (χ.value : ℂ ⊗[ℝ] A) = (C.compactCoordinateMatrix.map f).det ^ n)
    (hd : d.IsValid) {X : Representations.{0} P}
    (h : C.InInducedSeries (translateUnitaryDatum d (-(n : ℤ))) X) :
    C.InInducedSeries d (pairCharacterTwist χ X) := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := h
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  rw [← translate_cancel d (n : ℤ)]
  exact ⟨B,D,hB,hD,hBH,hDH,translateUnitaryInductionCoordinates Q (n : ℤ),
    unitaryAmbientDeterminant_selectedConstituent Q
      ((translateUnitaryDatum_valid_iff _ _).mpr hd) χ n htrace hpoint X hQ⟩

end UnitaryMatrixCoordinates
end ClassicalFPP
