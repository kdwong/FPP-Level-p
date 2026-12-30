import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.FibreWeightVector
import AlgebraicFPP.Symplectic.CompactLeviCoefficient

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.PolarRestriction.Fibre.Realization
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing


variable {I L V : Type*} [Fintype I] [DecidableEq I] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] {w : I → ℝ}
  (D : Realization L w) (s : I → Bool) (W : I → ℂ)
  (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)

/-- On the compact block the diagonal units and the off-diagonal units
give the full weighted-trace character. -/
theorem eigen_of_compact_character {E : Type*} [AddCommGroup E] [Module ℂ E]
    (p : V →ₗ[ℂ] E) (K : L → Prop) (f : L →ₗ[ℂ] ℂ)
    (ho : ∀ Y, K Y → f Y = 0 → ScalarOn ρ v p Y 0)
    (hoff : ∀ i j, i ≠ j → s i = s j → ∀ Y, D.matrix Y = single i j 1 →
      K Y ∧ f Y = 0)
    (hd : ∀ i Y, D.matrix Y = single i i 1 → ρ Y v = W i • v)
    (X : L) (hx : ∀ i j, s i ≠ s j → D.matrix X i j = 0) :
    ρ X v = weightedTrace W (D.matrix X) • v := by
  refine D.eigen_of_units s W ρ v hd ?_ X hx
  intro i j hij hs Y hY
  obtain ⟨hk,hf⟩ := hoff i j hij hs Y hY
  exact (ho Y hk hf).1.trans (zero_smul ℂ v)

end ClassicalFPP.PolarRestriction.Fibre.Realization
