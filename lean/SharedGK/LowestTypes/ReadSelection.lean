import SharedGK.Modules.Basic
import SharedGK.BottomLayer.IntrinsicBottomLayer

/-! Recovering the subquotient of the induced object with its bottom-layer image. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

set_option autoImplicit false

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree

local notation "j" => rightInductionIso Q C.ambient_isLinearlyReductive
  C.levi_isLinearlyReductive Q.degree

private theorem injective_restricted_inclusion
    {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {P₀ : HarishChandraPair K g} {U V W : GK.{0} P₀}
    (i : U ⟶ W) [Mono i] (e : V ≅ W) :
    Function.Injective (GK.linear (i ≫ e.inv)) := by
  letI : Mono (i ≫ e.inv) := mono_comp _ _
  exact GK.injective _

/-- The given subobject and quotient, with the inclusion expressed through
the natural isomorphism of the two right inductions. -/
def readSelection (Y : HC.{0} H) (W : HC.{0} J) {S : GK.{0} H}
    (i : S ⟶ (A).obj W.obj) (q : S ⟶ Y.obj) [Mono i] [Epi q] :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    BottomLayerSubquotient Q W.obj Y := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  exact
    { source := S
      inclusion := i ≫ (j W.obj).inv
      quotient := q
      injective := injective_restricted_inclusion i (j W.obj)
      surjective := GK.surjective q }

private theorem recover_inclusion {𝒟 : Type*} [Category 𝒟] {U V W : 𝒟}
    (i : U ⟶ W) (e : V ≅ W) : (i ≫ e.inv) ≫ e.hom = i := by
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option maxHeartbeats 400000 in
theorem readSelection_image (Y : HC.{0} H) (W : HC.{0} J) {S : GK.{0} H}
    (i : S ⟶ (A).obj W.obj) (q : S ⟶ Y.obj) [Mono i] [Epi q] :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    (readSelection C Y W i q).bottomLayerImage C.ambientPoints C.leviPoints =
      imageInQuotient C W.obj i q := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  let T := readSelection C Y W i q
  exact (selectedImage_eq C (X := Y) (Z := W.obj) T).symm.trans
    ((imageInQuotient_eq C Y (Z := W.obj) T).symm.trans
      (congrArg (fun f : S ⟶ (A).obj W.obj ↦ imageInQuotient C W.obj f q)
        (recover_inclusion i (j W.obj))))

end ClassicalFPP.ABPTV
