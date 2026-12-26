import SharedGK.LeviCoordinates
import SharedGK.FromEvaluation
import SharedGK.IntrinsicBottomLayer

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
local notation "E" => ambientIdentity C.ambient_isLinearlyReductive P
local notation "F" => leviIdentity Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree


local notation "G" => GKModule.writeCoordinates (P := P.pairCoordinates) R
local notation "j" => rightInductionIso Q C.ambient_isLinearlyReductive
  C.levi_isLinearlyReductive Q.degree

private def forgetRecovered (V : GKModule.{0} P.pairCoordinates) :
    (G).obj ((E).functor.obj V) ⟶ V :=
  GKModule.ofMap LinearMap.id ((GKModule.intertwines_iff R _ _ _).mpr (by
    exact ⟨fun k v ↦ LinearMap.congr_fun (DFunLike.congr_fun
      (GKModule.coordinates_action (P := P.pairCoordinates) R ((E).functor.obj V)) k) v,
      fun _ _ ↦ rfl⟩))

private theorem rangeAlong (Z : GKModule.{0} Q.leviPair) {W : GK.{0} J}
    (e : (F).functor.obj Z = W) :
    LinearMap.range (GK.linear (bottomLayerOnGK C W)) =
      LinearMap.range (GK.linear ((GKModule.evaluation (compactPresentation C)).map
        (Q.rightCohomologicalInductionBottomLayerMap C.ambientPoints Z C.leviPoints) ≫
        (compactStable C).restrict.map ((j Z).hom ≫ (A).map (eqToHom e)))) := by
  subst W
  erw [eqToHom_refl, (A).map_id, Category.comp_id]
  exact bottomLayerOnGK_range C Z

/-- The comparison of right inductions for the original Levi object. -/
def readInductionIso (W : HC.{0} J) :
    (E).functor.obj (Q.rightCohomologicalInduction Q.degree (writeLevi C W)) ≅ (A).obj W.obj :=
  (j (writeLevi C W)) ≪≫ (A).mapIso (GKModule.fromCoordinates (P := Q.leviPair) L W.obj)

set_option maxHeartbeats 400000 in
/-- Read the two given morphisms in the coefficient coalgebras. -/
def readSelection (Y : HC.{0} H) (W : HC.{0} J) {S : GK.{0} H}
    (i : S ⟶ (A).obj W.obj) (q : S ⟶ Y.obj) [Mono i] [Epi q] :
    BottomLayerSubquotient Q (writeLevi C W) (ambientAction C Y) where
  source := (G).obj S
  inclusion := (G).map (i ≫ (readInductionIso C W).inv) ≫
    forgetRecovered C (Q.rightCohomologicalInduction Q.degree (writeLevi C W))
  quotient := (G).map q
  injective := GK.injective (i ≫ (readInductionIso C W).inv)
  surjective := GK.surjective q

private theorem bottomLayerOnGK_read (W : HC.{0} J) :
    LinearMap.range (GK.linear (bottomLayerOnGK C W.obj)) =
      LinearMap.range (GK.linear ((GKModule.evaluation (compactPresentation C)).map
        (Q.rightCohomologicalInductionBottomLayerMap C.ambientPoints
          (writeLevi C W) C.leviPoints) ≫
        (compactStable C).restrict.map (readInductionIso C W).hom)) := by
  obtain ⟨e, he⟩ := GKModule.fromCoordinates_eqToHom (P := Q.leviPair) L W.obj
  have h := rangeAlong C (writeLevi C W) (W := W.obj) e
  erw [← he] at h
  exact h

private theorem iso_eval {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {P₀ : HarishChandraPair K g} {M N : GK.{0} P₀} (e : M ≅ N) (v : M.V) :
    GK.linear e.inv (GK.linear e.hom v) = v :=
  congrArg (fun p : M ⟶ M ↦ GK.linear p v) e.hom_inv_id

set_option maxHeartbeats 400000 in
theorem readSelection_image (Y : HC.{0} H) (W : HC.{0} J) {S : GK.{0} H}
    (i : S ⟶ (A).obj W.obj) (q : S ⟶ Y.obj) [Mono i] [Epi q] :
    (readSelection C Y W i q).bottomLayerImage C.ambientPoints C.leviPoints =
      imageInQuotient C W.obj i q := by
  let e := readInductionIso C W
  let f := GKModule.linearMap (Q.rightCohomologicalInductionBottomLayerMap
    C.ambientPoints (writeLevi C W) C.leviPoints)
  unfold imageInQuotient
  rw [bottomLayerOnGK_read]
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨v, ⟨u, hu⟩, hv⟩
    refine ⟨v, ⟨u, ?_⟩, hv⟩
    change f u = GK.linear e.inv (GK.linear i v) at hu
    change GK.linear e.hom (f u) = GK.linear i v
    exact (congrArg (GK.linear e.hom) hu).trans (iso_eval e.symm _)
  · rintro ⟨v, ⟨u, hu⟩, hv⟩
    refine ⟨v, ⟨u, ?_⟩, hv⟩
    change GK.linear e.hom (f u) = GK.linear i v at hu
    change f u = GK.linear e.inv (GK.linear i v)
    exact (iso_eval e _).symm.trans (congrArg (GK.linear e.inv) hu)

end ClassicalFPP.ABPTV
