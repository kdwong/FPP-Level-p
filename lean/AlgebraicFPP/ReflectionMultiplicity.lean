import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionPair
import AlgebraicFPP.ExtensionMultiplicities

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J : Type} [Group K] [Group J]

namespace ReflectionPair
variable {A g l : Type} [CommRing A] [Bialgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [R : P.Presentation] {Q : HarishChandraPair J l}
  (C : ReflectionPair R.pair Q) (X : HC.{0} R.pair) (Y : GK.{0} Q)

/-- For any simple constituent in the two-coset construction, projection
to the first copy embeds the compact multiplicity spaces in those of the
given module. The two coordinates of a vector are recovered by projecting
the vector and its reflection. -/
theorem finite (f : Representation.IntertwiningMap
    (Y.compactAction.comp C.i) X.obj.compactAction)
    (hf : Function.Injective fun v ↦ (f v,f (Y.compactAction C.cosets.r v))) :
    Q.group.FiniteMultiplicities Y.compactAction := by
  intro U _ _ _ τ ht _
  have hr : R.pair.group.IsRational (τ.comp C.i) := by
    refine ⟨fun v ↦ ⟨⊤,by trivial,?_⟩,?_⟩
    · change Module.Finite ℂ (⊤ : Submodule ℂ U)
      infer_instance
    intro v a
    obtain ⟨b,hb⟩ := ht.2 v a
    exact ⟨C.coord b,fun k ↦ (C.point k b).trans (hb (C.i k))⟩
  letI := finite_intertwiners (P := P) (R := R) X.obj.compactAction X.obj.isGK.1
    (X.obj.isHC_iff.mp X.property).2.1 (τ.comp C.i) hr
  let F : τ.IntertwiningMap Y.compactAction →ₗ[ℂ]
      Representation.IntertwiningMap (τ.comp C.i) X.obj.compactAction :=
    { toFun := fun h ↦ ⟨f.toLinearMap.comp h.toLinearMap,fun k ↦ LinearMap.ext fun v ↦ by
        have he : h (τ (C.i k) v) = Y.compactAction (C.i k) (h v) :=
          LinearMap.congr_fun (h.isIntertwining' (C.i k)) v
        change f (h (τ (C.i k) v)) = X.obj.compactAction k (f (h v))
        rw [he]
        exact LinearMap.congr_fun (f.isIntertwining' k) (h v)⟩
      map_add' := fun h g ↦ by ext v; exact map_add f _ _
      map_smul' := fun c h ↦ by ext v; exact map_smul f _ _ }
  apply Module.Finite.of_injective F
  intro h g e
  have he (v : U) : f (h v) = f (g v) :=
    congrArg (fun a : Representation.IntertwiningMap (τ.comp C.i) X.obj.compactAction ↦ a v) e
  ext v
  apply hf
  refine Prod.ext (he v) ?_
  change f (Y.compactAction C.cosets.r (h v)) = f (Y.compactAction C.cosets.r (g v))
  exact (congrArg f (LinearMap.congr_fun (h.isIntertwining' C.cosets.r) v)).symm.trans
    ((he (τ C.cosets.r v)).trans (congrArg f
      (LinearMap.congr_fun (g.isIntertwining' C.cosets.r) v)))

end ReflectionPair
end ABPTV
end ClassicalFPP
