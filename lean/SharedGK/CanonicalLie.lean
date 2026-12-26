import SharedGK.CanonicalTwist
import Mathlib.CategoryTheory.Adjunction.Unique

/-! The Lie adjoints and the two normalized functors in the canonical coordinates. -/

noncomputable section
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
local notation "L" => Equivalence.functor (leviIdentity Q hb)
local notation "E" => restrictedIdentity Q hb
local notation "U" => parabolicIdentity Q hb
local notation "W" => oppositeIdentity Q hb
local notation "p" => parabolicStable Q hb
local notation "q" => oppositeStable Q hb

/-- Compose natural identifications for two successive functors. -/
def composeIdentity {C D F₀ C' D' E' : Type*}
    [Category* C] [Category* D] [Category* F₀] [Category* C'] [Category* D'] [Category* E']
    {A : C ⥤ C'} {B : D ⥤ D'} {T : F₀ ⥤ E'}
    {F : C ⥤ D} {G : D ⥤ F₀} {F' : C' ⥤ D'} {G' : D' ⥤ E'}
    (f : F ⋙ B ≅ A ⋙ F') (g : G ⋙ T ≅ B ⋙ G') :
    (F ⋙ G) ⋙ T ≅ A ⋙ F' ⋙ G' :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F g ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight f G' ≪≫
    Functor.associator _ _ _

/-- The comparison for rational coinduction is the isomorphism of right
adjoints determined by the identity on Lie restriction. -/
def coinductionIdentity :
    Q.lieCoinductionFunctor ⋙ (E).functor ≅ (U).functor ⋙ (p).coinduce := by
  let a := RationalCoinduction.lieCoinductionAdjunction Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion
  let f : (E).inverse ⋙ restrictLieFunctor Q.q.incl Q.parabolic_inclusion Q.parabolic_adjoint ≅
      (p).restrict ⋙ (U).inverse :=
    NatIso.ofComponents (fun X ↦
      GKModule.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
        ((GKModule.intertwines_iff (parabolicPresentation Q hb) _ _ _).mpr (by
          refine ⟨fun k v ↦ ?_, fun _ _ ↦ rfl⟩
          exact (LinearMap.congr_fun (DFunLike.congr_fun
            (GKModule.coordinates_action (P := Q.ambientPair) (restrictedPresentation Q hb) X) k) v).trans
            (LinearMap.congr_fun (DFunLike.congr_fun
              (GKModule.coordinates_action (P := Q.parabolicPair) (parabolicPresentation Q hb)
                ((p).restrict.obj X)) k) v).symm)))
      (fun _ ↦ hom_ext rfl)
  exact Adjunction.rightAdjointUniq (((E).symm.toAdjunction.comp a).ofNatIsoLeft f)
    ((p).coinductionAdjunction.comp (U).symm.toAdjunction)

/-- Lie induction on the opposite side is determined by the same identity
on restriction, this time by uniqueness of the left adjoint. -/
def inductionIdentity :
    Q.oppositeInductionFunctor ⋙ (E).functor ≅ (W).functor ⋙ (q).induce := by
  let a := RationalInduction.lieInductionAdjunction Q.oppositeParabolic Q.ambientPair Q.oppositePair
    Q.ambient_preservesBracket Q.oppositePair_adjoint Q.opposite_inclusion
    Q.ambient_adjoint_differential
  let f : (E).inverse ⋙ restrictLieFunctor Q.oppositeParabolic.incl
      Q.opposite_inclusion Q.oppositePair_adjoint ≅ (q).restrict ⋙ (W).inverse :=
    NatIso.ofComponents (fun X ↦
      GKModule.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
        ((GKModule.intertwines_iff (oppositePresentation Q hb) _ _ _).mpr (by
          refine ⟨fun k v ↦ ?_, fun _ _ ↦ rfl⟩
          exact (LinearMap.congr_fun (DFunLike.congr_fun
            (GKModule.coordinates_action (P := Q.ambientPair) (restrictedPresentation Q hb) X) k) v).trans
            (LinearMap.congr_fun (DFunLike.congr_fun
              (GKModule.coordinates_action (P := Q.oppositePair) (oppositePresentation Q hb)
                ((q).restrict.obj X)) k) v).symm)))
      (fun _ ↦ hom_ext rfl)
  exact Adjunction.leftAdjointUniq ((a.comp (E).toAdjunction).ofNatIsoRight f)
    ((W).toAdjunction.comp (q).inductionAdjunction)

def normalizedCoinductionIdentity :
    Q.normalizedCoinductionFunctor ⋙ (E).functor ≅
      L ⋙ (positiveProjection Q hb).normalizedCoinduction :=
  by
    let e := composeIdentity (inflationIdentity Q hb) (coinductionIdentity Q hb)
    let f := composeIdentity (determinantIdentity Q hb) e
    let a := Functor.associator (positiveProjection Q hb).twist
      (positiveProjection Q hb).inflate (p).coinduce
    exact f ≪≫ Functor.isoWhiskerLeft L a.symm

def normalizedInductionIdentity :
    Q.normalizedInductionFunctor ⋙ (E).functor ≅
      L ⋙ (opposed Q hb).normalizedInduction :=
  by
    let e := composeIdentity (oppositeInflationIdentity Q hb) (inductionIdentity Q hb)
    let f := composeIdentity (determinantIdentity Q hb) e
    let a := Functor.associator (positiveProjection Q hb).twist
      (negativeProjection Q hb).inflate (q).induce
    exact f ≪≫ Functor.isoWhiskerLeft L a.symm

end ClassicalFPP.ABPTV
