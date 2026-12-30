import SharedGK.Modules.Basic
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.RationalFirstLevel

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactWeightData
open TauCeti.Comodule
open ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}

/-- A simple compact type embedded into a second compact type carries
its highest weight to the second type. -/
theorem highest_of_simple_occurrence {δ τ : CompactType A₀}
    {μ : Module.Dual ℂ D.h} (ho : δ.Occurs τ.action) (hμ : D.IsHighestWeight δ μ) :
    D.IsHighestWeight τ μ := by
  letI := δ.action
  letI := τ.action
  obtain ⟨f,hf⟩ := ho
  have hi := simple_hom_injective δ.action τ.action δ.simple.2 f hf
  have eq (r : Module.Dual ℂ (ℂ ⊗[ℝ] A₀)) (v : Fin δ.dim → ℂ) :
      coactComponent r (f v) = f.toLinearMap (coactComponent r v) := by
    simpa only [coactComponent_apply, LinearMap.tensorComponent_map, LinearMap.comp_id]
      using (congrArg (LinearMap.tensorComponent r) (f.map_coact_apply v)).symm
  obtain ⟨v,hv,h₁,h₂⟩ := hμ
  refine ⟨f v,fun he ↦ hv (hi (he.trans (map_zero f).symm)),?_,?_⟩
  · intro X
    exact (eq _ v).trans ((congrArg f (h₁ X)).trans (map_smul f _ v))
  · intro X
    exact (eq _ v).trans ((congrArg f (h₂ X)).trans (map_zero f))

end ClassicalFPP.CompactWeightData
