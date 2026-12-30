import SharedGK.Modules.Basic
import AlgebraicFPP.StableComplementProjection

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

/-- Every additive functor carries a decomposition into complementary
stable subspaces to an exact sequence of the two corresponding images. -/
theorem additive_stable_decomposition (h : IsCompl S.toSubmodule T.toSubmodule)
    {D : Type*} [Category D] [Preadditive D] [Limits.HasZeroObject D]
    (F : GK.{0} P ⥤ D) [F.Additive] :
    ∃ E : ShortComplex D, E.Exact ∧
      E.X₁ = F.obj (GK.submodule (X := X) S) ∧ E.X₂ = F.obj X ∧
      E.X₃ = F.obj (GK.submodule (X := X) T) := by
  let E := ShortComplex.mk (GK.inclusion (X := X) S) (stableProjection X T S h.symm)
    (stableProjection_zero X T S h.symm)
  let L : E.Splitting := by
    refine ⟨stableProjection X S T h, GK.inclusion (X := X) T,
      stableProjection_retraction X S T h, stableProjection_retraction X T S h.symm, ?_⟩
    apply GK.hom_ext
    exact Submodule.projection_add_projection_eq_id h
  exact ⟨E.map F, (L.map F).exact, rfl, rfl, rfl⟩

end ClassicalFPP.ABPTV
