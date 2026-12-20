import ClassicalFPP.SectionFourTrivialExchangeLieBlock

noncomputable section

open Matrix LieAlgebra

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- The signed plane-and-line matrix algebra embeds in the wall Levi
when the three active signed axes have the same wall grade. -/
def lemma47PlaneLineWallLie {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (e : Fin 3 ⊕ I ≃ Fin n) (ε : Fin n → Bool) (y : Fin n → ℝ)
    (hc : ∀ i j : Fin 3, OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
      (exchangeSignedAxes ε (.inl (e (.inl i)))) =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
      (exchangeSignedAxes ε (.inl (e (.inl j))))) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ⁅ℂ⁆ lemma47OriginalSplitLeviLie n y where
  toLinearMap := (signedExchangeSymplecticLieBlock e ε).toLinearMap.codRestrict
    (lemma47OriginalSplitLeviLie n y).toSubmodule
    (fun X ↦ signedExchangeSymplecticLieBlock_mem_levi e ε y hc X)
  map_lie' := fun {X Z} ↦ Subtype.ext ((signedExchangeSymplecticLieBlock e ε).map_lie X Z)

end ClassicalFPP.SectionFour
