import ClassicalFPP.SectionFourUnitaryHighestDifferential
import ClassicalFPP.UnitaryBlockInduction

/-! Every strictly upper-triangular pair is an actual compact tangent. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

open scoped ContDiff Manifold Matrix.Norms.Operator

theorem upper_tangent (C : UnitaryMatrixCoordinates F)
    (X : Matrix (Fin p) (Fin p) ℂ) (Y : Matrix (Fin q) (Fin q) ℂ)
    (ht : ∀ i j, ¬ i < j → X i j = 0) (hs : ∀ i j, ¬ i < j → Y i j = 0) :
    ∃ D, C.lie (P.inclusion D) = unitaryBlockDiagonal X Y := by
  let ε : ℝ → (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ := fun t ↦
    unitaryCompactMatrixPoint C.compact (compactUpperCurve X ht t, compactUpperCurve Y hs t)
  have hd : ∀ z, DifferentiableAt ℝ (fun t ↦ ε t z) 0 :=
    unitaryCompactMatrixPoint_curve_differentiable C.compact _ _
      (compactUpperCurve_smooth X ht) (compactUpperCurve_smooth Y hs)
  have h0 : ε 0 = (1 : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)).ofConv := by
    dsimp only [ε]
    rw [compactUpperCurve_zero,compactUpperCurve_zero,unitaryCompactMatrixPoint_one]
  refine ⟨coordinateCurveTangent ε hd h0,?_⟩
  rw [C.inclusion]
  apply congrArg₂ (unitaryBlockDiagonal (p := p) (q := q))
  · apply Matrix.ext
    intro i j
    have he : HasDerivAt (fun t : ℝ ↦ (compactUpperCurve X ht t).val i j)
        (tangentFunctional (ℂ ⊗[ℝ] A) (coordinateCurveTangent ε hd h0)
          (C.compact.topEntry i j)) 0 := by
      simpa only [ε,unitaryCompactMatrixPoint_top] using
        coordinateCurveTangent_hasDerivAt ε hd h0 (C.compact.topEntry i j)
    exact he.unique (compactUpperCurve_entry_derivative X ht i j)
  · apply Matrix.ext
    intro i j
    have he : HasDerivAt (fun t : ℝ ↦ (compactUpperCurve Y hs t).val i j)
        (tangentFunctional (ℂ ⊗[ℝ] A) (coordinateCurveTangent ε hd h0)
          (C.compact.bottomEntry i j)) 0 := by
      simpa only [ε,unitaryCompactMatrixPoint_bottom] using
        coordinateCurveTangent_hasDerivAt ε hd h0 (C.compact.bottomEntry i j)
    exact he.unique (compactUpperCurve_entry_derivative Y hs i j)

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
