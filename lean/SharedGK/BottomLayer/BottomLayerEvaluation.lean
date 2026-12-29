import SharedGK.Modules.Basic
import SharedGK.Comparison.CompactNaturality
import SharedGK.BottomLayer.CompactSource
import SharedGK.BottomLayer.BottomLayerMap

/-! Evaluation identifies the compact morphisms defining the bottom layer. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

private theorem associateTarget {𝒟 : Type*} [Category 𝒟] {A B D E F G : 𝒟}
    {u : A ⟶ G} {v : A ⟶ B} {w : B ⟶ D} {x : D ⟶ E} {y : E ⟶ F} {z : F ⟶ G}
    (p : u = v ≫ w ≫ (x ≫ y) ≫ z) : u = v ≫ w ≫ x ≫ y ≫ z := by
  rw [p, Category.assoc x y z]

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "ha" => C.ambient_isLinearlyReductive
local notation "hb" => C.levi_isLinearlyReductive
local notation "r" => compactMap Q ha hb
local notation "h" => compactStable C

local notation "b" => compactAtLevi C
local notation "s" => HarishChandraPair.CompactMap.subpair (compactMap Q ha hb) h b

open Representations

set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 65000
set_option Elab.async false

local notation "Γ₂" => HarishChandraPair.CompactMap.rightZuckerman r Q.degree
local notation "Γ₃" => HarishChandraPair.CompactMap.rightZuckerman s Q.degree
local notation "δ" => normalizedCoinductionIdentity Q hb
local notation "ζ" => zuckermanIdentity Q ha hb Q.degree

/-- The canonical isomorphism on the sources of the bottom-layer morphisms. -/
def compactDerivedIso (Z : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) : compactDerived C Z ≅ compactInduced C Z := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  exact (Γ₃).mapIso (compactSourceIso C Z) ≪≫ (compactEvaluation C Q.degree).symm.app
    (Q.oppositeInducedCompactSubmodule C.ambientPoints Z).asGK

private theorem comparison_target (Z : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    (h).restrict.map (rightInductionIso Q ha hb Q.degree Z).hom =
      (h).restrict.map ((ζ).hom.app (Q.normalizedCoinductionFunctor.obj Z)) ≫
        (h).restrict.map ((Γ₂).map ((δ).hom.app Z)) := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  exact (h).restrict.map_comp ((ζ).hom.app (Q.normalizedCoinductionFunctor.obj Z))
    ((Γ₂).map ((δ).hom.app Z))

/-- Both constructions give the same morphism after the canonical identification
of their sources. -/
theorem bottomLayer_evaluation (Z : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) :
    bottomLayerOnGK C Z = (compactDerivedIso C Z).hom ≫ bottomLayerMap C Z := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  unfold bottomLayerOnGK bottomLayerMap
  rw [compactComparison_evaluation C Z, comparison_target C Z]
  have e := compactNaturality C Q.degree (Q.normalizedCoinductionFunctor.obj Z) (compactSourceIso C Z).hom
    (compactCoefficientMap C Z) ((δ).hom.app Z)
  have he := associateTarget e
  exact he

private theorem surjectiveIsoHom {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {G : HarishChandraPair K g} {M N : GK.{0} G} (e : M ≅ N) :
    Function.Surjective (GK.linear e.hom) :=
  fun v ↦ ⟨GK.linear e.inv v, congrArg (fun f : N ⟶ N ↦ GK.linear f v) e.inv_hom_id⟩

/-- The two constructions have the same image as subspaces of the
right cohomologically induced module. -/
theorem bottomLayerOnGK_range (Z : GK.{0} (leviStable Q C.levi_isLinearlyReductive).pair) :
    LinearMap.range (GK.linear (bottomLayerOnGK C Z)) =
    LinearMap.range (GK.linear (bottomLayerMap C Z)) := by
  rw [bottomLayer_evaluation C Z]
  exact LinearMap.range_comp_of_range_eq_top (GK.linear (bottomLayerMap C Z))
    (LinearMap.range_eq_top.mpr (surjectiveIsoHom (compactDerivedIso C Z)))

end ClassicalFPP.ABPTV
