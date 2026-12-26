import SharedGK.CanonicalCoordinates
import ClassicalFPP.ZuckermanDerived

/-! Agreement of ordinary restriction and derived Zuckerman induction. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)

open GKModule
local notation "E" => ambientIdentity ha P
local notation "F" => restrictedIdentity Q hb
local notation "r" => compactMap Q ha hb

/-- The compact restriction functors agree, including on their morphisms. -/
def restrictionIdentity :
    (E).inverse ⋙ restrictCompactFunctor Q.compactPairRestriction ≅
      (r).restrict ⋙ (F).inverse :=
  NatIso.ofComponents (fun X ↦
    GKModule.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
      ((GKModule.intertwines_iff (restrictedPresentation Q hb) _ _ _).mpr (by
        refine ⟨fun k v ↦ ?_, fun _ _ ↦ rfl⟩
        let Z := GKModule.coordinates (P := P.pairCoordinates) (ambientPresentation P ha) X
        let T := GKModule.restrictCompact Q.compactPairRestriction Z
        refine ((restrictedPresentation Q hb).action_apply T.coaction k v).trans ?_
        refine Eq.trans ?_ (LinearMap.congr_fun (DFunLike.congr_fun
          (GKModule.coordinates_action (P := Q.ambientPair) (restrictedPresentation Q hb)
            ((r).restrict.obj X)) k) v).symm
        refine Eq.trans ?_ (LinearMap.congr_fun (DFunLike.congr_fun
          (GKModule.coordinates_action (P := P.pairCoordinates) (ambientPresentation P ha) X)
            ((r).hom k)) v)
        refine Eq.trans ?_ ((ambientPresentation P ha).action_apply Z.coaction ((r).hom k) v).symm
        change LinearMap.tensorComponent k.ofConv.toLinearMap
            (Q.restriction.toCoalgHom.toLinearMap.lTensor _ (Z.coact v)) =
          LinearMap.tensorComponent (k.ofConv.comp Q.restriction.toAlgHom).toLinearMap (Z.coact v)
        rw [LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
        rfl)))
    (fun _ ↦ hom_ext rfl)

/-- The right adjoints agree in every degree. -/
def zuckermanIdentity (n : ℕ) :
    zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
        Q.restriction.toCoalgHom.toLinearMap n ⋙ (E).functor ≅
      (F).functor ⋙ (r).rightZuckerman n := by
  letI := enoughInjectives Q.ambient_preservesBracket
  letI : (E).functor.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  letI : (F).functor.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  letI : (E).functor.PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  letI : (F).functor.PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact RightDerived.projectionIsoOfLeftAdjoints (A := (E).functor) (B := (F).functor)
    (T := (E).inverse) (S := (F).inverse) (r).zuckermanAdjunction
    (restrictCompactZuckermanAdjunction Q.compactPairRestriction P.preservesBracket)
    (E).symm.toAdjunction (F).symm.toAdjunction (restrictionIdentity Q ha hb) n

end ClassicalFPP.ABPTV
