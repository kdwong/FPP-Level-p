import ClassicalFPP.SplitSymplecticEndCompactMultiplicity
import ClassicalFPP.RealMatrixLogDet

/-! Compact multiplicities in the smooth locally finite unitary induction. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

private local instance compactSmoothMultiplicityReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance compactSmoothMultiplicityTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {J E F H : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  [AddCommGroup H] [Module ℂ H]
  (Iₖ : ModelWithCorners ℝ E F)
  [ChartedSpace F (Matrix.unitaryGroup (Unit ⊕ J) ℂ)]
  (hK : ContMDiff Iₖ 𝓘(ℝ, Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ) ∞
    (fun g : Matrix.unitaryGroup (Unit ⊕ J) ℂ ↦ g.val))

include hK in
theorem endSmoothCompactSourceMultiplicity_one (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0)
    (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h)
    (hline : ∀ v : H, (∀ B, ρ B v = B.val.det ^ (n + 1) • v) →
      ∃ a : ℂ, v = a • h) :
    Module.finrank ℂ ((endCompactSourceRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
      (smoothLocallyFinitePart Iₖ
        (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))).toRepresentation) = 1 := by
  let e := smoothLocallyFinitePartIntertwiningEquiv (I := Iₖ)
    (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ)) inferInstance
      (endCompactSourceRepresentation_smooth Iₖ hK (n + 1))
  calc
    _ = Module.finrank ℂ ((endCompactSourceRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
        (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))) := e.finrank_eq
    _ = 1 := endCompactSourceMultiplicity_one n ρ h hh hlow hline

include hK in
theorem endSmoothCompactTargetMultiplicity_one (n : ℕ)
    (ρ : Representation ℂ (Matrix.unitaryGroup J ℂ) H)
    (h : H) (hh : h ≠ 0)
    (hlow : ∀ B, ρ B h = B.val.det ^ (n + 1) • h)
    (hline : ∀ v : H, (∀ B, ρ B v = B.val.det ^ (n + 1) • v) →
      ∃ a : ℂ, v = a • h) :
    Module.finrank ℂ ((endCompactTargetRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
      (smoothLocallyFinitePart Iₖ
        (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))).toRepresentation) = 1 := by
  let e := smoothLocallyFinitePartIntertwiningEquiv (I := Iₖ)
    (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ)) inferInstance
      (endCompactTargetRepresentation_smooth Iₖ hK (n + 1))
  calc
    _ = Module.finrank ℂ ((endCompactTargetRepresentation (I := Unit ⊕ J) (n + 1)).IntertwiningMap
        (coind endCompactIntersectionInclusion (endCompactFibreRepresentation n ρ))) := e.finrank_eq
    _ = 1 := endCompactTargetMultiplicity_one n ρ h hh hlow hline

end ClassicalFPP.SplitSymplecticEnd
