import ClassicalFPP.SectionEightSymplecticCoordinates
import ClassicalFPP.SphericalMomentsQuaternionBasis

/-! The four tangent rotations and the polar coordinate. -/
noncomputable section
open Matrix
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Active
open Areas
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open SphericalMoments

theorem planeAdjoint_adjugate (E : Plane) : planeAdjoint E = E.adjugate := by
  rw [planeAdjoint_eq,adjugate_fin_two]

/-- The compact generators in the two adjacent planes. -/
def turn (i : Fin 4) : Block := generator (quaternionUnit i) (quaternionUnit i).adjugate

theorem planeAdjoint_smul (t : ℂ) (A : Plane) :
    planeAdjoint (t • A) = t • planeAdjoint A := by
  rw [planeAdjoint,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,planeAdjoint,smul_neg]

theorem planeAdjoint_neg (A : Plane) : planeAdjoint (-A) = -planeAdjoint A := by
  rw [planeAdjoint,transpose_neg,Matrix.mul_neg,Matrix.neg_mul,planeAdjoint]

theorem turn_skew (i : Fin 4) : symplecticAdjoint (turn i) = -turn i := by
  have hz : planeAdjoint 0 = 0 := by simp [planeAdjoint]
  rw [turn,generator,adjoint_blocks,fromBlocks_neg,← planeAdjoint_adjugate,hz,
    planeAdjoint_neg,planeAdjoint_smul,planeAdjoint_twice,planeAdjoint_smul,neg_neg,neg_zero]

theorem transverse_trace {X : Block} (h : X ∈ traceless) (E : Plane) :
    (X.toBlocks₁₂ * E.adjugate).trace = (E * X.toBlocks₂₁).trace := by
  have h₁ : planeAdjoint X.toBlocks₁₂ = X.toBlocks₂₁ :=
    congrArg Matrix.toBlocks₂₁ (coordinates_of_mem h)
  rw [trace_adjugate_two,← planeAdjoint_adjugate,h₁]

theorem transverse_expansion {X : Block} (h : X ∈ traceless) :
    ∑ i, transverse (quaternionUnit i) X • quaternionUnit i = X.toBlocks₁₂ := by
  simp only [transverse,← transverse_trace h]
  exact quaternionUnit_upper _

theorem transverse_identity {X : Block} (h : X ∈ traceless) (ht : (X*X).trace = 4) :
    ∑ i, transverse (quaternionUnit i) X * transverse (quaternionUnit i) X =
      (1-height X) * (2-(1-height X)) := by
  exact transverse_norm quaternionUnit X (transverse_expansion h)
    (congrArg Matrix.toBlocks₁₁ (coordinates_of_mem h)).symm (square_of_trace h ht)

theorem turn_height {X : Block} (h : X ∈ traceless) (i : Fin 4) :
    height (turn i * X - X * turn i) = transverse (quaternionUnit i) X :=
  height_bracket _ _ _ (transverse_trace h _)

theorem turn_transverse {X : Block} (h : X ∈ traceless) (i : Fin 4) :
    transverse (quaternionUnit i) (turn i * X - X * turn i) = -height X := by
  have he := trace_blocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂
  rw [Matrix.fromBlocks_toBlocks,show X.trace = 0 from h.2] at he
  exact transverse_bracket _ _ (quaternionUnit_right i) (quaternionUnit_left i) X
    (eq_neg_of_add_eq_zero_right he.symm)

end ClassicalFPP.SectionEight.Active
