import SharedGK.Modules.Subpairs
import ClassicalFPP.InvariantPairCoordinates
import ClassicalFPP.SectionFourContentStagesAmbient
import ClassicalFPP.SectionFourContentStagesLie
import ClassicalFPP.ParabolicDeterminantTwist

noncomputable section
open LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ) (c : Fin n → ℝ) (F : ℝ → ℝ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

instance (priority := 100) contentStagesAmbientPresentation (d : Fin n → ℝ)
    (hcd : ∀ i j, c i = c j → d i = d j) :
    (contentStagesAmbientPair n c d hcd).Presentation :=
  (originalCompactLeviAmbientPresentation n c).subalgebra (contentStagesAmbientPair n c d hcd)
    (contentStagesAmbient_inclusion n c d hcd) (contentStagesAmbient_adjoint n c d hcd)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "L" => originalGradedLevi n (F ∘ c)
local notation "S" => contentStagesParabolicLie n c F
local notation "A" => contentStagesAmbientPair n c (F ∘ c) (fun i j hij ↦ congrArg F hij)

private theorem relative_compact_inclusion (D : AlgebraicGroupLieAlgebra ℂ B) :
    (A).inclusion D ∈ S := by
  change (((A).inclusion D : L) : g) ∈ originalGradedParabolic n c
  rw [show (((A).inclusion D : L) : g) = (originalCompactLeviAmbientPair n c).inclusion D from
    DFunLike.congr_fun (contentStagesAmbient_inclusion n c (F ∘ c)
      (fun i j hij ↦ congrArg F hij)) D]
  exact originalGradedLevi_le_parabolic n c (originalCompactLevi_inclusion_mem_gradedLevi n c D)

private theorem relative_parabolic_stable (p : B →ₐ[ℂ] ℂ) (x : L) (hx : x ∈ S) :
    atPoint p (A).adjoint x ∈ S := by
  let y : originalGradedParabolic n c := ⟨x.val, hx⟩
  have hL := atPoint_natural p (L).incl.toLinearMap
    (contentStagesAmbient_adjoint n c (F ∘ c) (fun i j hij ↦ congrArg F hij)) x
  have hQ := atPoint_natural p (originalGradedParabolic n c).incl.toLinearMap
    (originalGradedParabolicPair_adjoint n c) y
  change ((atPoint p (A).adjoint x : L) : g) ∈ originalGradedParabolic n c
  have he : ((atPoint p (A).adjoint x : L) : g) =
      (atPoint p (originalGradedParabolicPair n c).adjoint y : g) := hL.symm.trans hQ
  exact he.symm ▸ (atPoint p (originalGradedParabolicPair n c).adjoint y).property

/-- The actual relative parabolic carries the restricted original fine
compact action, with no additional rationality assumption. -/
def contentStagesParabolicPair : GKCoordinates B S :=
  invariantSubalgebraPair (A) (S) (compactLeviComplexAlgebraicPointsSeparate n c)
    (relative_compact_inclusion n c F) (relative_parabolic_stable n c F)

theorem contentStagesParabolicPair_inclusion :
    (S).incl.comp (contentStagesParabolicPair n c F).inclusion = (A).inclusion := rfl

theorem contentStagesParabolicPair_adjoint :
    ((S).incl.toLinearMap.rTensor B).comp (contentStagesParabolicPair n c F).adjoint.coact =
      (A).adjoint.coact.comp (S).incl.toLinearMap :=
  invariantSubalgebraPair_adjoint (A) (S) (compactLeviComplexAlgebraicPointsSeparate n c)
    (relative_compact_inclusion n c F) (relative_parabolic_stable n c F)

/-- The inclusion into the fine parabolic intertwines its actual
compact coaction. -/
theorem contentStagesParabolicLieMap_rational :
    ((contentStagesParabolicLieMap n c F).toLinearMap.rTensor B).comp
      (contentStagesParabolicPair n c F).adjoint.coact =
      (originalGradedParabolicPair n c).adjoint.coact.comp
        (contentStagesParabolicLieMap n c F).toLinearMap := by
  apply colinear_of_algebraicPoints (compactLeviComplexAlgebraicPointsSeparate n c)
  intro p x
  apply Subtype.val_injective
  have hS := atPoint_natural p (S).incl.toLinearMap
    (contentStagesParabolicPair_adjoint n c F) x
  have hL := atPoint_natural p (L).incl.toLinearMap
    (contentStagesAmbient_adjoint n c (F ∘ c) (fun i j hij ↦ congrArg F hij)) (x : L)
  have hQ := atPoint_natural p (originalGradedParabolic n c).incl.toLinearMap
    (originalGradedParabolicPair_adjoint n c) (contentStagesParabolicLieMap n c F x)
  exact ((congrArg (fun y : L ↦ (y : g)) hS).symm.trans hL.symm).trans hQ

instance (priority := 100) contentStagesParabolicPresentation :
    (contentStagesParabolicPair n c F).Presentation :=
  (contentStagesAmbientPresentation n c (F ∘ c) (fun i j hij ↦ congrArg F hij)).subalgebra
    (contentStagesParabolicPair n c F) (contentStagesParabolicPair_inclusion n c F)
    (contentStagesParabolicPair_adjoint n c F)

end ClassicalFPP.SectionFour
