import ClassicalFPP.SectionSixAxisFibre

/-! The middle-degree sign follows from nonzero compact occurrence. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

namespace IntegralDatum
variable {R : IntegralDatum} {z : ℂ}

/-- Squaring Hodge duality on a nonzero vector determines its
eigenvalue up to the orientation. -/
theorem hodge_sign_of_mem {u : R.AxisWedge} (hu : u ∈ R.axisFibre z) (hn : u ≠ 0) :
    R.HodgeSign z := by
  intro hm
  rw [axisFibre, dif_pos hm] at hu
  have he := Module.End.mem_eigenspace_iff.mp hu.2
  have hs := LinearMap.congr_fun (middleHodge_square hm) u
  rw [LinearMap.comp_apply, he, map_smul, he, smul_smul, LinearMap.smul_apply,
    LinearMap.id_apply] at hs
  rw [pow_two]
  exact smul_left_injective ℂ hn hs

end IntegralDatum
end ClassicalFPP.SectionSix
