import SharedGK.BottomLayerSquare
import SharedGK.DerivedEvaluation

/-! Naturality of the derived comparison in the compact and ambient coefficients. -/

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


set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 60000
variable (n : ℕ) (X : GKModule.{0} Q.ambientPair)
local notation "Γ₁" => zuckermanDerived dP dQ c n
local notation "Γ₂" => HarishChandraPair.CompactMap.rightZuckerman r n
local notation "Γ₃" => HarishChandraPair.CompactMap.rightZuckerman s n
local notation "δ" => Q.zuckermanDerived_compactLieIso C.ambientPoints C.leviPoints n
local notation "ζ" => zuckermanIdentity Q ha hb n
local notation "j" => HarishChandraPair.CompactMap.changeRightZuckerman r h b n

set_option backward.isDefEq.respectTransparency false in
theorem compactNaturality {M : GKModule.{0} Q₀} {Y : GK.{0} (b).pair}
    {Z : GK.{0} (restricted Q hb)}
    (f : Y ⟶ (F₀).functor.obj M) (i : M ⟶ (K₂).obj X) (d : (F).functor.obj X ⟶ Z) :
    (Γ₃).map (f ≫ (F₀).functor.map i ≫ (b).restrict.map d) ≫ (j).inv.app Z =
      ((Γ₃).map f ≫ (compactEvaluation C n).inv.app M) ≫
        (E₀).functor.map ((Γ₁).map i ≫ (δ).inv.app X) ≫
        (h).restrict.map ((ζ).hom.app X) ≫ (h).restrict.map ((Γ₂).map d) := by
  have he := bottomLayerSquare («E» := (E₀).functor) («F» := (F₀).functor)
    («H» := (h).restrict) (B := (b).restrict) («L» := Γ₁) (K := Γ₃) («A» := Γ₂)
    (compactEvaluation C n) j
    (M := M) (M' := (K₂).obj X) (Z := (F).functor.obj X)
    ((δ).app X).symm (𝟙 ((F₀).functor.obj ((K₂).obj X))) ((h).restrict.map ((ζ).hom.app X))
    (by
      erw [(Γ₃).map_id, Category.comp_id]
      exact compactEvaluation_derived_square C X n)
    f i d
  erw [Category.id_comp] at he
  exact he

end ClassicalFPP.ABPTV
