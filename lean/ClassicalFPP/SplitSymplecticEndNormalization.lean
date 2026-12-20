import ClassicalFPP.SplitSymplecticEndAdjointTrace
import ClassicalFPP.ParabolicNormalization

noncomputable section

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I] (i : I)

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "spR" => LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ

theorem endParabolicHalfTrace_eq :
    parabolicHalfTrace (endParabolicAdjointHom i) =
      (Fintype.card I : ℂ) • (endLineCharacter i).toLinearMap := by
  ext a
  exact half_endParabolicAdjoint_trace i a

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Inflation from the complementary symplectic factor, with the exponent on the active line
and the half-trace normalization. -/
def endNormalizedInducingAction (σ : spR →ₗ⁅ℂ⁆ Module.End ℂ W) (x : ℂ) :
    endLineStabilizer i →ₗ⁅ℂ⁆ Module.End ℂ W :=
  normalizedInducingAction (σ.comp (endResidualLieHom i)) (endParabolicAdjointHom i)
    (x • (endLineCharacter i).toLinearMap) (by
      intro a b
      change x • endLineCharacter i ⁅a, b⁆ = 0
      rw [(endLineCharacter i).map_lie]
      simp [Ring.lie_def, mul_comm])

theorem endNormalizedInducingAction_apply (σ : spR →ₗ⁅ℂ⁆ Module.End ℂ W) (x : ℂ)
    (a : endLineStabilizer i) (w : W) :
    endNormalizedInducingAction i σ x a w =
      σ (endResidualLieHom i a) w +
        ((x + (Fintype.card I : ℂ)) * endLineCharacter i a) • w := by
  change σ (endResidualLieHom i a) w +
    (x * endLineCharacter i a + (1 / 2 : ℂ) *
      LinearMap.trace ℂ (endNilpotentSpace i) (endParabolicAdjoint i a)) • w = _
  rw [half_endParabolicAdjoint_trace, add_mul]

theorem endNormalizedInducingAction_part (σ : spR →ₗ⁅ℂ⁆ Module.End ℂ W) (x : ℂ)
    (s : Matrix I I ℂ) (hs : s.IsSymm) (w : W) :
    endNormalizedInducingAction i σ x
      ⟨endParabolicPart i s, endParabolicPart_mem_stabilizer i s hs⟩ w =
      σ (endResidualLieHom i
        ⟨endParabolicPart i s, endParabolicPart_mem_stabilizer i s hs⟩) w +
        ((x + (Fintype.card I : ℂ)) * s i i) • w := by
  rw [endNormalizedInducingAction_apply, endParabolicPart_character i s hs]

end ClassicalFPP.SplitSymplecticEnd
