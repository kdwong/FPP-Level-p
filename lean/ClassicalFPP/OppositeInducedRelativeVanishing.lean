import ClassicalFPP.CompactRelativeFreeCohomology
import ClassicalFPP.OppositeInducedCompactTensor
import ClassicalFPP.RelativePairCoefficients
import ClassicalFPP.CompactFiniteHom

noncomputable section

open CategoryTheory CategoryTheory.Limits ClassicalFPP.LieCochain
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "H" => Q.compactLeviTangent hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "hbr" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hadj" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hFull" => Q.compactLeviTangentPair_full hC hB
local notation "Γₖ" => Representations.zuckermanDerived (P.compactLiePair_preservesBracket hC) hbr
  Q.restriction.toCoalgHom.toLinearMap

private abbrev oppositeCompactCoefficient (Z : Representations.{u} Q.leviPair) :
    Representations.{u} (Q.compactLieAtLeviGroup hC) :=
  (Representations.restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC)).obj (Q.oppositeInducedPair (Q.normalizedLevi Z))

include hB in
set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- All compact multiplicities of normalized opposite induction vanish below the induction degree. -/
theorem normalizedOppositeCompactMultiplicity_isZero
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral)
    (h₁ : integral (1 : B) = 1) (Z : Representations.{u} Q.leviPair)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (n : ℕ) (hn : n < Q.degree) :
    IsZero (ModuleCat.of ℂ (T ⟶ (Γₖ n).obj (oppositeCompactCoefficient Q hC Z))) := by
  let hBred := CompactHecke.isLinearlyReductive_of_normalizedIntegral hB integral hIntegral h₁
  letI := Representations.enoughInjectives hbr
  let V := oppositeCompactCoefficient Q hC Z
  let I := CategoryTheory.InjectiveResolution.of V
  let e := zuckermanCompactHomIsoRelativeCohomology H MPair HPair hbr hadj hB hinc hder
    hFull hBred (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
    (P.compactLiePair_full hC) hCred T V I n
  apply IsZero.of_iso (Y := _) _ e
  exact Q.compactRelativeCohomology_isZero_of_free hC hB
    (Q.normalizedOppositeCompactMultiplicityCoefficient hC hB Z T)
    (Q.normalizedOppositeCompactMultiplicityCoefficient_free hC hB Z T)
    integral hIntegral h₁ n hn

include hB in
set_option maxHeartbeats 500000 in
/-- The compact derived Zuckerman module of normalized opposite induction vanishes below the induction degree. -/
theorem normalizedOppositeCompactZuckerman_isZero
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral)
    (h₁ : integral (1 : B) = 1) (Z : Representations.{u} Q.leviPair)
    (n : ℕ) (hn : n < Q.degree) :
    IsZero ((Γₖ n).obj (oppositeCompactCoefficient Q hC Z)) := by
  apply Representations.isZero_of_finiteCompactHom (P.compactLiePair_full hC)
  intro T _ f
  have hz := Q.normalizedOppositeCompactMultiplicity_isZero hC hB hCred
    integral hIntegral h₁ Z T n hn
  letI := ModuleCat.subsingleton_of_isZero hz
  exact Subsingleton.elim f 0

include hC hB in
set_option maxHeartbeats 500000 in
/-- Derived Zuckerman induction of normalized opposite induction vanishes below the induction degree. -/
theorem normalizedOppositeZuckerman_isZero
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀))
    (integral : WithConv (B →ₗ[ℂ] ℂ)) (hIntegral : CompactHecke.IsLeftIntegral integral)
    (h₁ : integral (1 : B) = 1) (Z : Representations.{u} Q.leviPair)
    (n : ℕ) (hn : n < Q.degree) :
    IsZero ((Representations.zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
      Q.restriction.toCoalgHom.toLinearMap n).obj (Q.oppositeInducedPair (Q.normalizedLevi Z))) := by
  let e := (Q.zuckermanDerived_compactLieIso hC hB n).app
    (Q.oppositeInducedPair (Q.normalizedLevi Z))
  have hz := (Q.normalizedOppositeCompactZuckerman_isZero hC hB hCred
    integral hIntegral h₁ Z n hn).of_iso e
  have hid := (IsZero.iff_id_eq_zero _).mp hz
  have hlin := congrArg Representations.linearMap hid
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Representations.hom_ext
  exact hlin

end ClassicalFPP.ProperThetaStableParabolic
