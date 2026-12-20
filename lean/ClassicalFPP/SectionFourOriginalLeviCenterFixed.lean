import ClassicalFPP.SectionFourCompactLeviTangentFixed
import ClassicalFPP.SectionFourZuckermanCentralAction

noncomputable section
open LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ) (c : Fin n → ℝ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "L" => originalGradedLevi n c
local notation "P" => originalGradedLeviPair n c

/-- The actual original graded Levi adjoint action preserves brackets. -/
theorem originalGradedLevi_preservesBracket : EnvelopingCoaction.PreservesBracket (P).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ (originalCompactLeviAdjoint_bracket n c)
    (L).incl Subtype.val_injective (originalGradedLeviPair_adjoint n c)

/-- The differential of the actual original graded compact Levi action
is the inner adjoint action of its actual tangent inclusion. -/
theorem originalGradedLevi_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ B) (x : L) :
    LinearMap.tensorComponent (tangentFunctional B D) ((P).adjoint.coact x) =
      ⁅(P).inclusion D, x⁆ := by
  apply Subtype.val_injective
  letI := (P).adjoint
  letI := (originalCompactLeviAmbientPair n c).adjoint
  let j : TauCeti.Comodule.Hom ℂ B L g :=
    ⟨(L).incl.toLinearMap, originalGradedLeviPair_adjoint n c⟩
  have he := differential_natural D j x
  have hx := LinearMap.congr_fun ((originalCompactLeviAdjointModule n c).differential D) (x : g)
  exact he.symm.trans hx.symm

/-- Every element of the full enveloping centre of the actual original
graded Levi is fixed by its actual compact adjoint coaction. -/
theorem originalGradedLevi_envelopingCenter_fixed
    (hp : EnvelopingCoaction.PreservesBracket (P).adjoint)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
    (EnvelopingCoaction.comodule (P).adjoint hp).coact z.val = z.val ⊗ₜ[ℂ] 1 :=
  compactLevi_envelopingCenter_fixed n c (P).adjoint hp
    (fun D ↦ ⟨(P).inclusion D, originalGradedLevi_adjoint_differential n c D⟩) z

end ClassicalFPP.SectionFour
