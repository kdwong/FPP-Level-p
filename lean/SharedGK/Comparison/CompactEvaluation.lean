import SharedGK.Modules.Basic
import SharedGK.CompactFunctors.CoefficientRestriction
import SharedGK.DerivedFunctors.CompactBaseCounit
import SharedGK.ParabolicPairs.CompactPairs
import SharedGK.Comparison.CanonicalZuckerman
import SharedGK.Comparison.CanonicalLie

/-! Coherence of compact restriction with evaluation on the group of complex points. -/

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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 480000 in
/-- The two ordinary comparisons agree by naturality of the compact counit
and the equality of their evaluations on every vector. -/
theorem compactEvaluation_square (X : GK.{0} (restricted Q hb)) :
    letI := ambientPresentation P C.ambient_isLinearlyReductive
    letI := restrictedPresentation Q C.levi_isLinearlyReductive
    (β).hom.app X ≫ (ζ₀).hom.app ((K₂).obj X) ≫ (s).zuckerman.map ((χ).hom.app X) =
      (ξ).hom.app ((Γ).obj X) ≫ (h).restrict.map ((ζ).hom.app X) ≫
        ((r).changeZuckerman h b).hom.app X := by
  letI := ambientPresentation P C.ambient_isLinearlyReductive
  letI := restrictedPresentation Q C.levi_isLinearlyReductive
  apply ((s).zuckermanAdjunction.homEquiv ((K₁).obj ((Γ).obj X))
    ((b).restrict.obj X)).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  have hn := (s).zuckermanAdjunction.counit.naturality ((χ).hom.app X)
  apply GK.hom_ext
  apply LinearMap.ext
  intro v
  have h₀ := congrArg (fun f : (s).restrict.obj ((s).zuckerman.obj ((K₂).obj X)) ⟶
    (b).restrict.obj X ↦ GK.linear f (GK.linear ((ζ₀).hom.app ((K₂).obj X))
      (GK.linear ((β).hom.app X) v))) hn
  have h₁ := coefficientZuckerman_counit T U u₀ s (fun _ ↦ rfl) dP
    ((K₂).obj X) (GK.linear ((β).hom.app X) v)
  have h₂ := RationalInduction.zuckermanLieRestrictionIso_counit P.k u u₀ rfl C.leviPoints
    P.preservesBracket Q.ambient_preservesBracket aP aQ iP iQ
    P.adjoint_differential Q.ambient_adjoint_differential dP X v
  have h₃ := (r).changeZuckerman_counit h b X (GK.linear ((ζ).hom.app X) v)
  have h₄ := coefficientZuckerman_counit R (restrictedPresentation Q hb) u r
    (fun _ ↦ rfl) P.preservesBracket X v
  exact h₀.trans ((h₁.trans h₂).trans (h₃.trans h₄).symm)

end ClassicalFPP.ABPTV
