import ClassicalFPP.PointTangentConjugation
import ClassicalFPP.LieInductionCompactBaseChange
import ClassicalFPP.ParabolicInductionComparison
import ClassicalFPP.PairHeckeRestriction
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open CategoryTheory TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.CartanPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀)

local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

private def compactTangentInclusion : AlgebraicGroupLieAlgebra ℂ Coord →ₗ⁅ℂ⁆ P.k :=
  (LieEquiv.ofEq P.inclusion.range P.k (congrArg SetLike.coe P.range_eq_fixed)).toLieHom.comp
    P.inclusion.rangeRestrict

private theorem compactLie_atPoint_mem (p : Coord →ₐ[ℂ] ℂ) {x : 𝔤} (hx : x ∈ P.k) :
    atPoint p P.adjoint x ∈ P.k := by
  have hx' : x ∈ P.inclusion.range := P.range_eq_fixed.symm ▸ hx
  obtain ⟨D, rfl⟩ := hx'
  have he := P.algebraicPair.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential
    (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤)) (toConv p) D
  have h : P.inclusion (conjugateTangent (toConv p) D) ∈ P.inclusion.range :=
    P.inclusion.mem_range_self _
  have hk : P.inclusion (conjugateTangent (toConv p) D) ∈ P.k := by
    rw [← show P.inclusion.range = P.k from P.range_eq_fixed]
    exact h
  exact he.symm ▸ hk

private def compactAdjointSubcomodule (hC : AlgebraicPointsSeparate Coord) :
    letI := P.adjoint
    TauCeti.Subcomodule ℂ Coord 𝔤 :=
  subcomoduleOfAlgebraicPoints hC P.adjoint P.k.toSubmodule
    (fun p _ hx ↦ P.compactLie_atPoint_mem p hx)

/-- The compact Lie algebra and the original compact group form an algebraic pair. -/
def compactLiePair (hC : AlgebraicPointsSeparate Coord) : AlgebraicPair Coord P.k where
  inclusion := P.compactTangentInclusion
  adjoint :=
    let _ := P.adjoint
    TauCeti.Subcomodule.instComodule (P.compactAdjointSubcomodule hC)

theorem compactLiePair_inclusion (hC : AlgebraicPointsSeparate Coord) :
    P.k.incl.comp (P.compactLiePair hC).inclusion = P.inclusion := by
  apply LieHom.ext
  intro D
  rfl

theorem compactLiePair_full (hC : AlgebraicPointsSeparate Coord) :
    Function.Surjective (P.compactLiePair hC).inclusion :=
  (LieEquiv.ofEq P.inclusion.range P.k (congrArg SetLike.coe P.range_eq_fixed)).surjective.comp
    P.inclusion.surjective_rangeRestrict

theorem compactLiePair_adjoint (hC : AlgebraicPointsSeparate Coord) :
    (P.k.incl.toLinearMap.rTensor Coord).comp (P.compactLiePair hC).adjoint.coact =
      P.algebraicPair.adjoint.coact.comp P.k.incl.toLinearMap :=
  let _ := P.adjoint
  (TauCeti.Subcomodule.subtype (P.compactAdjointSubcomodule hC)).map_coact

theorem compactLiePair_preservesBracket (hC : AlgebraicPointsSeparate Coord) :
    EnvelopingCoaction.PreservesBracket (P.compactLiePair hC).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ P.preservesBracket P.k.incl
    Subtype.val_injective (P.compactLiePair_adjoint hC)

end ClassicalFPP.CartanPair

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "Coord" => ℂ ⊗[ℝ] A₀

/-- The ambient compact Lie algebra with the compact Levi group. -/
def compactLieAtLeviGroup (hC : AlgebraicPointsSeparate Coord) : AlgebraicPair B P.k where
  inclusion := (P.compactLiePair hC).inclusion.comp Q.compactInclusion
  adjoint :=
    let _ := (P.compactLiePair hC).adjoint
    Corestrict Q.restriction.toCoalgHom

/-- Changing the compact group commutes with passing to the ambient compact Lie algebra. -/
def compactLiePairRestriction (hC : AlgebraicPointsSeparate Coord) :
    AlgebraicPair.CompactRestriction (P.compactLiePair hC) (Q.compactLieAtLeviGroup hC) where
  coordinate := Q.restriction
  tangent := Q.compactInclusion
  inclusion_eq := rfl
  tangent_eq D := (Q.compact_differential D).symm
  adjoint_eq := rfl

theorem compactLieAtLeviGroup_inclusion (hC : AlgebraicPointsSeparate Coord) :
    P.k.incl.comp (Q.compactLieAtLeviGroup hC).inclusion = Q.ambientPair.inclusion := by
  apply LieHom.ext
  intro D
  change (P.k.incl.comp (P.compactLiePair hC).inclusion) (Q.compactInclusion D) =
    Q.ambientPair.inclusion D
  exact (DFunLike.congr_fun (P.compactLiePair_inclusion hC) (Q.compactInclusion D)).trans
    (DFunLike.congr_fun Q.ambient_inclusion D).symm

theorem compactLieAtLeviGroup_adjoint (hC : AlgebraicPointsSeparate Coord) :
    (P.k.incl.toLinearMap.rTensor B).comp (Q.compactLieAtLeviGroup hC).adjoint.coact =
      Q.ambientPair.adjoint.coact.comp P.k.incl.toLinearMap := by
  apply LinearMap.ext
  intro x
  let c := Q.restriction.toCoalgHom.toLinearMap
  let j := P.k.incl.toLinearMap
  let v := (P.compactLiePair hC).adjoint.coact x
  change (j.rTensor B) (c.lTensor P.k v) = Q.ambientPair.adjoint.coact (j x)
  exact (LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor P.k j c).trans
    (LinearMap.lTensor_comp_rTensor P.k j c).symm) v).trans
    ((congrArg (c.lTensor (ℂ ⊗[ℝ] g₀))
      (LinearMap.congr_fun (P.compactLiePair_adjoint hC) x)).trans
      (LinearMap.congr_fun Q.compactPairRestriction.adjoint_eq (j x)).symm)

theorem compactLieAtLeviGroup_preservesBracket (hC : AlgebraicPointsSeparate Coord) :
    EnvelopingCoaction.PreservesBracket (Q.compactLieAtLeviGroup hC).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ Q.ambient_preservesBracket P.k.incl
    Subtype.val_injective (Q.compactLieAtLeviGroup_adjoint hC)

open PairModule

private abbrev restrictAmbToCompactLie (P : CartanPair A₀ g₀)
    (hC : AlgebraicPointsSeparate Coord) :
    PairModule.{u} P.algebraicPair ⥤ PairModule.{u} (P.compactLiePair hC) :=
  restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

private abbrev restrictLeviToCompactLie (hC : AlgebraicPointsSeparate Coord) :
    PairModule.{u} Q.ambientPair ⥤ PairModule.{u} (Q.compactLieAtLeviGroup hC) :=
  restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC)

private abbrev derivedZuckermanAtCompactLie (hC : AlgebraicPointsSeparate Coord) (n : ℕ) :
    PairModule.{u} (Q.compactLieAtLeviGroup hC) ⥤ PairModule.{u} (P.compactLiePair hC) :=
  zuckermanDerived (P.compactLiePair_preservesBracket hC)
    (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap n

set_option maxHeartbeats 700000 in
/-- The derived Zuckerman functors for a parabolic restrict to the compact Lie algebra. -/
def zuckermanDerived_compactLieIso (hC : AlgebraicPointsSeparate Coord)
    (hB : AlgebraicPointsSeparate B) (n : ℕ) :
    zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
        Q.restriction.toCoalgHom.toLinearMap n ⋙ restrictAmbToCompactLie P hC ≅
      restrictLeviToCompactLie Q hC ⋙ derivedZuckermanAtCompactLie Q hC n :=
  RationalInduction.zuckermanDerivedLieRestrictionIso (C := ℂ ⊗[ℝ] A₀) (B := B)
    (g := ℂ ⊗[ℝ] g₀) P.k
    Q.compactPairRestriction (Q.compactLiePairRestriction hC) rfl hB
    P.preservesBracket Q.ambient_preservesBracket
    (P.compactLiePair_adjoint hC) (Q.compactLieAtLeviGroup_adjoint hC)
    (P.compactLiePair_inclusion hC) (Q.compactLieAtLeviGroup_inclusion hC)
    P.adjoint_differential Q.ambient_adjoint_differential
    (P.compactLiePair_preservesBracket hC) (Q.compactLieAtLeviGroup_preservesBracket hC) n

private abbrev normalizedCoefficient (Z : PairModule.{u} Q.leviPair) : PairModule.{u} Q.ambientPair :=
  Q.normalizedCoinduced.{u, u, u} Z

set_option maxHeartbeats 600000 in
/-- The compact Lie restriction of normalized right cohomological induction
is derived Zuckerman induction for the compact Lie algebra. -/
def rightCohomologicalInduction_compactLieIso (hC : AlgebraicPointsSeparate Coord)
    (hB : AlgebraicPointsSeparate B) (n : ℕ) (Z : PairModule.{u} Q.leviPair) :
    (restrictAmbToCompactLie P hC).obj (Q.rightCohomologicalInduction n Z) ≅
      (derivedZuckermanAtCompactLie Q hC n).obj
        ((restrictLeviToCompactLie Q hC).obj (normalizedCoefficient Q Z)) :=
  (Q.zuckermanDerived_compactLieIso hC hB n).app (normalizedCoefficient Q Z)

end ClassicalFPP.ProperThetaStableParabolic

