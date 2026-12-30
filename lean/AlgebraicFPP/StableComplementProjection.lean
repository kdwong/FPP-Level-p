import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Homology.ShortComplex.Exact

noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : GK.{0} P)
  (S T : Subrepresentation X.obj.ρ)
  (h : IsCompl S.toSubmodule T.toSubmodule)

/-- The projection onto a stable summand commutes with the joint action. -/
def stableProjection (h : IsCompl S.toSubmodule T.toSubmodule) :
    X ⟶ GK.submodule (X := X) S := by
  let f := S.toSubmodule.projectionOnto T.toSubmodule h
  have hf : ∀ a, f.comp (X.obj.ρ a) = (S.toRepresentation a).comp f := by
    intro a
    apply LinearMap.ext
    intro x
    obtain ⟨u,v,e,_⟩ := Submodule.existsUnique_add_of_isCompl h x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← e, map_add, map_add, map_add]
    simp only [f, Submodule.projectionOnto_apply_left,
      Submodule.projectionOnto_apply_right, add_zero,
      Submodule.projectionOnto_apply_of_mem_left h (S.apply_mem_toSubmodule a u.2),
      Submodule.projectionOnto_apply_of_mem_right h (T.apply_mem_toSubmodule a v.2)]
    rfl
  let g : X.obj ⟶ Rep.of S.toRepresentation := Rep.ofHom ⟨f,hf⟩
  exact ObjectProperty.homMk g

theorem stableProjection_retraction (h : IsCompl S.toSubmodule T.toSubmodule) :
    GK.inclusion (X := X) S ≫ stableProjection X S T h = 𝟙 _ := by
  apply GK.hom_ext
  exact LinearMap.ext (Submodule.projectionOnto_apply_left h)

theorem stableProjection_zero (h : IsCompl S.toSubmodule T.toSubmodule) :
    GK.inclusion (X := X) T ≫ stableProjection X S T h = 0 := by
  apply GK.hom_ext
  exact LinearMap.ext (Submodule.projectionOnto_apply_right h)

end ClassicalFPP.ABPTV
