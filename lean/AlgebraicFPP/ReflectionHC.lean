import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionAlternative
import AlgebraicFPP.ReflectionMultiplicity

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
  (C : ReflectionPair R.pair Q) (X : HC.{0} R.pair)

/-- On extending from the identity component, there exists a simple
Harish–Chandra module with a simultaneous intertwiner onto the given
module. Either that intertwiner is an isomorphism of vector spaces or
its translates by the two coset representatives give an isomorphism
onto the direct sum of two copies of the given space. -/
theorem exists_simple (hX : Simple X) :
    ∃ (Z : HC.{0} Q) (f : Representation.IntertwiningMap
        (Z.obj.compactAction.comp C.i) X.obj.compactAction),
      Simple Z ∧ (∀ x v, f (Z.obj.lieAction x v) = X.obj.lieAction (C.p x) (f v)) ∧
      (Function.Bijective f ∨
        Function.Bijective fun v ↦ (f v,f (Z.obj.compactAction C.cosets.r v))) := by
  have hs := (GK.simple_iff X.obj).mp ((HC.simple_iff X).mp hX)
  letI : Nontrivial X.obj.V :=
    IsSimpleModule.nontrivial (jointActionAlgebra X.obj.compactAction X.obj.lieAction) X.obj.V
  obtain ⟨Y,f,hY,hf,he⟩ := C.alternative X.obj.compactAction X.obj.lieAction X.obj.isGK hs
  have hi : Function.Injective fun v ↦ (f v,f (Y.compactAction C.cosets.r v)) := by
    rcases he with h|h
    · exact fun _ _ e ↦ h.1 (congrArg Prod.fst e)
    · exact h.1
  have hm := finite (P := P) (R := R) C X Y f hi
  have hhc := (isHarishChandraModule_iff_of_simple Q _ _ ((GK.simple_iff Y).mp hY)).mpr
    ⟨Y.isGK,hm⟩
  let Z : HC.{0} Q := ⟨Y,Y.isHC_iff.mpr hhc⟩
  exact ⟨Z,f,(HC.simple_iff Z).mpr hY,hf,he⟩

end ReflectionPair
end ABPTV
end ClassicalFPP
