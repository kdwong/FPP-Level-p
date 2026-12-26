import SharedGK.CompactEvaluation
import SharedGK.DerivedSquare
import SharedGK.DerivedCoefficient

/-! Evaluation on complex points commutes with compact restriction after derivation. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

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

local notation "ha" => C.ambient_isLinearlyReductive
local notation "hb" => C.levi_isLinearlyReductive
local notation "r" => compactMap Q ha hb
local notation "h" => compactStable C
local notation "p" => parabolicStable Q hb
local notation "q" => oppositeStable Q hb
local notation "π" => positiveProjection Q hb
local notation "o" => opposed Q hb

local notation "b" => compactAtLevi C
local notation "s" => HarishChandraPair.CompactMap.subpair (compactMap Q ha hb) h b

open GKModule

local notation "P₀" => P.compactLiePair C.ambientPoints
local notation "Q₀" => Q.compactLieAtLeviGroup C.ambientPoints
local notation "T" => compactPresentation C
local notation "U" => compactAtLeviPresentation C
local notation "E" => ambientIdentity ha P
local notation "F" => restrictedIdentity Q hb
local notation "E₀" => GKModule.presentation (P := P₀) T
local notation "F₀" => GKModule.presentation (P := Q₀) U
local notation "u" => Q.compactPairRestriction
local notation "u₀" => Q.compactLiePairRestriction C.ambientPoints
local notation "c" => Q.restriction.toCoalgHom.toLinearMap
local notation "dP" => P.compactLiePair_preservesBracket C.ambientPoints
local notation "dQ" => Q.compactLieAtLeviGroup_preservesBracket C.ambientPoints
local notation "iP" => P.compactLiePair_inclusion C.ambientPoints
local notation "iQ" => Q.compactLieAtLeviGroup_inclusion C.ambientPoints
local notation "aP" => P.compactLiePair_adjoint C.ambientPoints
local notation "aQ" => Q.compactLieAtLeviGroup_adjoint C.ambientPoints
local notation "K₁" => restrictLieFunctor P.k.incl iP aP
local notation "K₂" => restrictLieFunctor P.k.incl iQ aQ
local notation "Γ" => zuckermanFunctor (Q := Q.ambientPair) P.preservesBracket c
local notation "Γ₀" => zuckermanFunctor (Q := Q₀) dP c
local notation "β" => RationalInduction.zuckermanLieRestrictionIso P.k u u₀ rfl C.leviPoints
  P.preservesBracket Q.ambient_preservesBracket aP aQ iP iQ
  P.adjoint_differential Q.ambient_adjoint_differential dP
local notation "ζ" => coefficientZuckerman R (restrictedPresentation Q hb) u r
  (fun _ ↦ rfl) P.preservesBracket
local notation "ζ₀" => coefficientZuckerman T U u₀ s (fun _ ↦ rfl) dP

local notation "Γ₁" => zuckermanDerived dP dQ c
local notation "Γ₂" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket c

set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 350000 in
/-- The evaluation isomorphism in every derived degree for the compact Lie algebra. -/
def compactEvaluation (n : ℕ) :
    Γ₁ n ⋙ (E₀).functor ≅ (F₀).functor ⋙ (s).rightZuckerman n :=
  coefficientRightZuckerman T U u₀ s (fun _ ↦ rfl) dP dQ n

open RationalInduction

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting after evaluation or evaluating after restriction gives the
same compact comparison in each derived degree. -/
theorem compactEvaluation_derived_square (X : GKModule.{0} Q.ambientPair) (n : ℕ) :
    (E₀).functor.map ((Q.zuckermanDerived_compactLieIso C.ambientPoints C.leviPoints n).hom.app X) ≫
        (compactEvaluation C n).hom.app ((K₂).obj X) =
      (h).restrict.map ((zuckermanIdentity Q ha hb n).hom.app X) ≫
        ((r).changeRightZuckerman h b n).hom.app ((F).functor.obj X) := by
  let _ := enoughInjectives Q.ambient_preservesBracket
  let _ := enoughInjectives dQ
  let _ : (K₁).PreservesHomology :=
    restrictLie_preservesHomology P.k P.pairCoordinates P₀ P.preservesBracket aP iP
      P.adjoint_differential
  let _ : (K₂).PreservesHomology :=
    restrictLie_preservesHomology P.k Q.ambientPair Q₀ Q.ambient_preservesBracket aQ iQ
      Q.ambient_adjoint_differential
  let _ : (K₂).PreservesInjectiveObjects :=
    restrictLie_preservesInjectiveObjects P.k Q.ambientPair Q₀ Q.ambient_preservesBracket aQ iQ
      Q.ambient_adjoint_differential
  let _ := (h).exact_restriction
  let _ := (b).exact_restriction
  let _ := (b).restriction_preservesInjectives
  let _ : (E).functor.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  let _ : (E).functor.PreservesHomology :=
    evaluation_exact (P := P.pairCoordinates) R
  let _ : (F).functor.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  let _ : (F).functor.PreservesHomology :=
    evaluation_exact (P := Q.ambientPair) (restrictedPresentation Q hb)
  let _ : (E₀).functor.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  let _ : (E₀).functor.PreservesHomology :=
    evaluation_exact (P := P₀) T
  let _ : (F₀).functor.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  let _ : (F₀).functor.PreservesHomology :=
    evaluation_exact (P := Q₀) U
  let _ : (F).functor.PreservesInjectiveObjects :=
    evaluation_preservesInjectives (P := Q.ambientPair) (restrictedPresentation Q hb)
  let _ : (F₀).functor.PreservesInjectiveObjects :=
    evaluation_preservesInjectives (P := Q₀) U
  let _ : (s).zuckerman.Additive := (s).zuckerman_additive
  let _ : (r).zuckerman.Additive := (r).zuckerman_additive
  let e : (K₁) ⋙ (E₀).functor ⟶ (E).functor ⋙ (h).restrict :=
    { app Y := 𝟙 _
      naturality _ _ _ := GK.hom_ext rfl }
  let k : (K₂) ⋙ (F₀).functor ⟶ (F).functor ⋙ (b).restrict :=
    { app Y := 𝟙 ((b).restrict.obj ((F).functor.obj Y))
      naturality _ _ _ := GK.hom_ext rfl }
  have he := RightDerived.projectionIso_square («Γ» := Γ) («Γ₁» := Γ₀)
    («Γ₂» := (r).zuckerman) (Γ' := (s).zuckerman)
    β ζ ζ₀ ((r).changeZuckerman h b) e k
    (by
      intro Y
      simp only [e, k, Category.id_comp]
      exact (compactEvaluation_square C Y).symm) X n
  simp only [e, k, Category.id_comp] at he
  erw [((s).zuckerman.rightDerived n).map_id ((b).restrict.obj ((F).functor.obj X)),
    Category.comp_id] at he
  exact he

end ClassicalFPP.ABPTV
