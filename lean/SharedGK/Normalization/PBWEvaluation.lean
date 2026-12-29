import SharedGK.Modules.Basic
import ClassicalFPP.EnvelopingAdjunction
import ClassicalFPP.ParabolicComparison

/-! Evaluation of the relative PBW comparison. -/

noncomputable section
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)

attribute [local instance 100] LieRing.ofAssociativeRing
local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- Evaluation at the enveloping unit is parabolic-linear and is the identity
on the opposite inducing space. -/
theorem exists_parabolic_evaluation {V : Type} [AddCommGroup V] [Module ℂ V]
    (a : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ f : compactLieInducedModule Q.oppositeParabolic
        (a.comp Q.oppositeLeviProjection) →ₗ[ℂ] V,
      (∀ (x : Q.q) v, f (UniversalEnvelopingAlgebra.ι ℂ (x : 𝔤) • v) =
        a (Q.projection x) (f v)) ∧
      ∀ v, f (compactLieInducedGenerator Q.oppositeParabolic
        (a.comp Q.oppositeLeviProjection) v) = v := by
  obtain ⟨F, he, _⟩ := Q.existsUnique_oppositeEnvelopingComparison a
  let d := a.comp Q.projection
  let e := EnvelopingCoinduction.counit Q.q d
  refine ⟨e.comp (F.restrictScalars ℂ), ?_, ?_⟩
  · intro x v
    change e (F (UniversalEnvelopingAlgebra.ι ℂ (x : 𝔤) • v)) = d x (e (F v))
    rw [map_smul]
    exact EnvelopingCoinduction.counit_intertwines Q.q d x (F v)
  · intro v
    have hv := he v 1
    rw [ParabolicPBW.projection_one, map_one, Module.End.one_apply] at hv
    exact hv

end ClassicalFPP.ABPTV
