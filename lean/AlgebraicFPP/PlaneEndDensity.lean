import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndAxes
import AlgebraicFPP.PlaneRootEvaluation

/-! Half the trace on the short-end nilradical. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneEnd
open PlaneInduction

variable {ι Ω : Type} [Fintype Ω] {d h : ι → ℝ} {b : ℕ}

theorem half_density (F₀ : NormalizedData A₀ L₀)
    (H : F₀.parabolicData.parabolic)
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
    (C : SkewChart d h H.val) (Z : EndAxes d h Ω)
    (hb : Fintype.card Ω + 1 = 2*b) :
    F₀.halfDensity.differential H = 2*(b:ℂ) := by
  have he := C.radical_trace Z.pairs F₀.parabolicData.radicalEmbedding
    F₀.parabolicData.radical_injective hr (F₀.parabolicData.radical.action H)
    (F₀.parabolicData.radical_action H)
  rw [F₀.halfTrace,he,Z.sum,show (2:ℂ)*(b:ℂ) = Fintype.card Ω + (1:ℂ)
    by exact_mod_cast hb.symm]
  ring

#print axioms half_density
end PlaneEnd
end ClassicalFPP.SectionSeven
