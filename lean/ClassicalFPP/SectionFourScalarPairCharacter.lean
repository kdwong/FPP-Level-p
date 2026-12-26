import ClassicalFPP.SectionFourPairDeterminantCharacter

/-! Scalar multiples of infinitesimal characters over a finite compact group. -/

noncomputable section
open scoped TensorProduct
namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]

/-- When the compact tangent algebra is zero, a scalar multiple of an
invariant character differential extends with trivial compact character. -/
def pairCharacterDifferentialScale (P : PairCoordinates B g)
    (hD : ∀ D : AlgebraicGroupLieAlgebra ℂ B, D = 0) (χ : PairCharacter P) (z : ℂ) :
    PairCharacter P where
  value := 1
  differential :=
    { toLinearMap := z • χ.differential.toLinearMap
      map_lie' := by
        intro x y
        change z * χ.differential ⁅x, y⁆ = _
        rw [χ.differential.map_lie]
        simp only [Ring.lie_def]
        ring }
  adjoint := by
    intro x
    change (z • χ.differential.toLinearMap).rTensor B (P.adjoint.coact x) =
      (z * χ.differential x) ⊗ₜ[ℂ] (1 : B)
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, χ.adjoint]
    exact TensorProduct.smul_tmul' _ _ _
  tangent := by
    intro D
    have hi : P.inclusion D = 0 := (congrArg P.inclusion (hD D)).trans (map_zero P.inclusion)
    have hf : tangentFunctional B D = 0 := by
      rw [hD D]
      apply LinearMap.ext
      intro a
      change Coalgebra.counit (R := ℂ) (0 : B) = 0
      exact map_zero (Coalgebra.counit (R := ℂ))
    rw [hi, map_zero, hf]
    rfl

theorem pairCharacterDifferentialScale_differential (P : PairCoordinates B g)
    (hD : ∀ D : AlgebraicGroupLieAlgebra ℂ B, D = 0) (χ : PairCharacter P) (z : ℂ) (x : g) :
    (pairCharacterDifferentialScale P hD χ z).differential x = z * χ.differential x := rfl

end ClassicalFPP.SectionFour
