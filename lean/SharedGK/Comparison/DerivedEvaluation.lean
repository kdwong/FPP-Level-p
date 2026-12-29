import SharedGK.Modules.Basic
import SharedGK.Comparison.CompactEvaluation
import SharedGK.DerivedFunctors.DerivedSquare
import SharedGK.DerivedFunctors.DerivedCoefficient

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

open Representations

local notation "P₀" => P.compactLiePair C.ambientPoints
local notation "Q₀" => Q.compactLieAtLeviGroup C.ambientPoints
local notation "T" => compactPresentation C
local notation "U" => compactAtLeviPresentation C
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
local notation "ξ" => lieRestrictionIso (G := P.pairCoordinates) P₀ iP aP
local notation "χ" => lieRestrictionIso (G := Q.ambientPair) Q₀ iQ aQ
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
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    Γ₁ n ≅ (s).rightZuckerman n := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  exact coefficientRightZuckerman T U u₀ s (fun _ ↦ rfl) dP dQ n

open RationalInduction

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compact restriction commutes with the comparison in each derived degree. -/
theorem compactEvaluation_derived_square (X : GK.{0} (restricted Q hb)) (n : ℕ) :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    (Q.zuckermanDerived_compactLieIso C.ambientPoints C.leviPoints n).hom.app X ≫
        (compactEvaluation C n).hom.app ((K₂).obj X) ≫
        ((s).rightZuckerman n).map ((χ).hom.app X) =
      (ξ).hom.app ((Γ₂ n).obj X) ≫ (h).restrict.map ((zuckermanIdentity Q ha hb n).hom.app X) ≫
        ((r).changeRightZuckerman h b n).hom.app X := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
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
  let _ : (s).zuckerman.Additive := (s).zuckerman_additive
  let _ : (r).zuckerman.Additive := (r).zuckerman_additive
  exact RightDerived.projectionIso_square («Γ» := Γ) («Γ₁» := Γ₀)
    («Γ₂» := (r).zuckerman) (Γ' := (s).zuckerman)
    (A₁ := K₁) (A₂ := 𝟭 _) (B₁ := 𝟭 _) (B₂ := (h).restrict)
    (F₁ := K₂) (F₂ := 𝟭 _) (G₁ := 𝟭 _) (G₂ := (b).restrict)
    β ζ ζ₀ ((r).changeZuckerman h b) (ξ).hom (χ).hom
    (fun Y ↦ (compactEvaluation_square C Y).symm) X n

end ClassicalFPP.ABPTV
