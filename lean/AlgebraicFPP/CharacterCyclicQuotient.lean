import AlgebraicFPP.CharacterCyclicModule
import AlgebraicFPP.CharacterSubquotient

/-! The simple quotient determined by a separating normalized coefficient. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {M : HC.{0} R.pair}
namespace CharacterCoefficient
variable (F : CharacterCoefficient R M)
local notation "Y" => F.cyclicModule
local notation "i₀" => GK.linear F.cyclicInclusion.hom
local notation "w" => F.generator
variable (hs : ∀ v u, (∀ k, F.value (M.obj.compactAction k v) =
      F.value (M.obj.compactAction k u)) → v = u)

include hs in
theorem generator_line (v : (Y).obj.V)
    (hv : ∀ k, (Y).obj.compactAction k v = F.character k • v) :
    v = F.value ((i₀) v) • w := by
  apply F.inclusion_injective
  rw [map_smul,F.inclusion_generator]
  apply F.eigenline hs
  intro k
  rw [← GK.group,hv,map_smul]

include hs in
theorem cyclic_quotient :
    ∃ (J : HC.{0} R.pair) (q : (Y) ⟶ J), Simple J ∧ Function.Surjective (GK.linear q.hom) ∧
      GK.linear q.hom w ≠ 0 ∧
      (∀ k, J.obj.compactAction k (GK.linear q.hom w) =
        F.character k • GK.linear q.hom w) ∧
      (∀ L : Submodule (jointActionAlgebra (Y).obj.compactAction (Y).obj.lieAction) (Y).obj.V,
        IsCoatom L → L.restrictScalars ℂ = LinearMap.ker (GK.linear q.hom)) ∧
      J.obj.IsSubquotient M.obj :=
  character_simple_subquotient M.obj F.character F.vector F.eigen
    ((GK.isHC_iff _).mp M.property).2.1 F.vector_ne_zero (fun v hv ↦ ⟨_,F.eigenline hs v hv⟩)

end CharacterCoefficient

end ClassicalFPP.ABPTV
