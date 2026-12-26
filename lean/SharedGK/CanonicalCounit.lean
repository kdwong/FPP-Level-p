import SharedGK.AdjunctionCounit
import SharedGK.CanonicalLie

/-! The parabolic adjunction has the same evaluation in the two presentations. -/

noncomputable section
open Langlands.HarishChandra CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (hb : IsLinearlyReductive.{0} B)

open GKModule
local notation "L" => Equivalence.functor (leviIdentity Q hb)
local notation "E" => restrictedIdentity Q hb
local notation "U" => parabolicIdentity Q hb
local notation "W" => oppositeIdentity Q hb
local notation "p" => parabolicStable Q hb
local notation "q" => oppositeStable Q hb


local notation "R" => restrictLieFunctor Q.q.incl Q.parabolic_inclusion Q.parabolic_adjoint

set_option maxHeartbeats 180000 in
/-- The canonical isomorphism for Lie coinduction preserves evaluation at the unit. -/
theorem coinductionIdentity_evaluation (Z : GKModule.{0} Q.parabolicPair)
    (v : (Q.lieCoinductionFunctor.obj Z).V) :
    GK.linear ((p).coinductionAdjunction.counit.app ((U).functor.obj Z))
        (GK.linear ((coinductionIdentity Q hb).hom.app Z) v) =
      RationalCoinduction.evaluation.{0, 0, 0} Q.q Z Q.ambient_preservesBracket v := by
  unfold coinductionIdentity
  extract_lets d e
  have he := comparison_counit_of_equivalences d (p).coinductionAdjunction E U e Z
  exact congrArg (fun f : (R).obj (Q.lieCoinductionFunctor.obj Z) ⟶
    (U).inverse.obj ((U).functor.obj Z) ↦ linearMap f v) he

theorem composeIdentity_hom_app {C D F₀ C' D' E' : Type*}
    [Category* C] [Category* D] [Category* F₀] [Category* C'] [Category* D'] [Category* E']
    {A : C ⥤ C'} {B : D ⥤ D'} {T : F₀ ⥤ E'}
    {F : C ⥤ D} {G : D ⥤ F₀} {F' : C' ⥤ D'} {G' : D' ⥤ E'}

    (f : F ⋙ B ≅ A ⋙ F') (g : G ⋙ T ≅ B ⋙ G') (X : C) :
    (composeIdentity f g).hom.app X =
      g.hom.app (F.obj X) ≫ G'.map (f.hom.app X) := by
  simp [composeIdentity]

local notation "π" => positiveProjection Q hb
local notation "T" => determinantIdentity Q hb

/-- Evaluation also agrees after determinant normalization and inflation. -/
theorem normalizedCoinductionIdentity_evaluation (Z : GKModule.{0} Q.leviPair)
    (v : (Q.normalizedCoinductionFunctor.obj Z).V) :
    GK.linear ((p).coinductionAdjunction.counit.app ((π).normalizedInflation.obj ((L).obj Z)))
        (GK.linear ((normalizedCoinductionIdentity Q hb).hom.app Z) v) =
      Q.normalizedCoinductionCounit Z v := by
  let f := (π).inflate.map ((T).hom.app Z)
  have hn := (p).coinductionAdjunction.counit.naturality f
  have hv := congrArg (fun k : (p).restrict.obj ((p).coinduce.obj
      ((π).inflate.obj ((L).obj (Q.normalizedLevi Z)))) ⟶
        (π).normalizedInflation.obj ((L).obj Z) ↦
      GK.linear k (GK.linear ((coinductionIdentity Q hb).hom.app (Q.normalizedParabolic Z)) v)) hn
  simp only [normalizedCoinductionIdentity, Iso.trans_hom, NatTrans.comp_app,
    composeIdentity_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Iso.symm_hom, Functor.associator_inv_app, Category.comp_id, inflationIdentity,
    NatIso.ofComponents_hom_app, Iso.refl_hom, Functor.map_id]
  exact hv.trans (coinductionIdentity_evaluation Q hb (Q.normalizedParabolic Z) v)

end ClassicalFPP.ABPTV
