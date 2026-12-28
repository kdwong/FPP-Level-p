import ClassicalFPP.RightBottomLayerMultiplicity
import ClassicalFPP.CompactLeviOppositeVolume
import ClassicalFPP.BernsteinZuckermanHermitianCocycles

/-! The compact comparison on a prescribed shifted type, independently of invariant forms. -/

noncomputable section

set_option quotPrecheck false
set_option autoImplicit false

open CategoryTheory Opposite Langlands.RealCoveringGroups ClassicalFPP.PairHecke
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  (Z : Representations.{u} Q.leviPair)
  [pA : EnoughProjectives (Representations.{u} Q.ambientPair)]
  [pO : EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [pL : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local notation "BP" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  Q.compactPairRestriction P.preservesBracket Q.ambient_preservesBracket Q.degree
local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
local notation "RP" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC)
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "bD" => Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB
  (CompactHecke.localUnit S hS (Singleton.singleton j₀))
  (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
  (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
local notation "ℓB" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "W" => (BP).obj (I)
local notation "X" => Q.rightCohomologicalInduction Q.degree Z
local notation "bottom" => Q.rightCohomologicalInductionBottomLayerMap hC Z hB
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)

local notation "compactInclusion" => ofMap (Q.oppositeInducedCompactSubmodule hC Z).inclusion
  (Q.oppositeInducedCompactSubmodule hC Z).inclusion_intertwines
local notation "m" => (BK).map (compactInclusion) ≫ ((bD) Q.degree).inv.app (I)

include i₀ h₀ in
/-- The canonical parabolic comparison identifies the multiplicities of
each pair of compact types related by the determinant shift. Both
coefficient maps are isomorphisms on the relative chains for that type. -/
theorem comparison_compactHom_maps_isIso
    {d : CompactWeightData P} (C : BottomLayerCartan d Q)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : d.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra d.h d.positiveElement, T.action (Y : P.k) v = 0)
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (P.k ⧸ (Q.compactLeviTangent hC).toSubmodule))
      (P.k ⧸ (Q.compactLeviTangent hC).toSubmodule)) ≃ₗ[ℂ] ℂ)
    (E₀ : BK ≅ RK) (a : (W) ⟶ (X))
    (hmap : E₀.hom.app (UM) ≫ bottom = (m) ≫ (ResK).map a) :
    let F := (linearCoyoneda ℂ _).obj (op T)
    IsIso (F.map (m)) ∧ IsIso (F.map ((ResK).map a)) := by
  let F := (linearCoyoneda ℂ _).obj (op T)
  let H := Q.compactLeviTangent hC
  let M := Q.compactLeviTangentPair hC hB
  let hK := P.compactLiePair_preservesBracket hC
  let hM := Q.compactLieAtLeviGroup_preservesBracket hC
  haveI : IsIso (F.map ((BK).map (compactInclusion))) :=
    bernsteinCompactHom_map_isIso_of_relativeChainMap D hD hDfin S hS hSfin
      (Q.compactLiePairRestriction hC) hK hM hC hB T
      (P.compactLiePair_full hC) i₀ h₀ H M (Q.compactLeviTangentPair_adjoint hC hB)
      (Q.compactLeviTangentPair_inclusion hC hB) (Q.compactLieAtLeviGroup_adjoint_differential hC)
      (Q.compactLeviTangentPair_full hC hB) ℓB
      (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
      (CompactHecke.integralAtTrivial_one S hS j₀ hj₀) (compactInclusion) Q.degree
      (C.compactBottomLayer_relativeTensorChainMap_isIso S hS j₀ hj₀ Z param hχ τ ξ hξ hocc
        T hT v hv hcart hpos)
  haveI : IsIso (F.map (m)) := by
    rw [Functor.map_comp]
    infer_instance
  haveI : IsIso (F.map bottom) :=
    C.rightBottomLayer_compactHom_map_isIso D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ ε
      Z param hχ τ ξ hξ hocc T hT v hv hcart hpos
  haveI : IsIso (F.map (m) ≫ F.map ((ResK).map a)) := by
    rw [← Functor.map_comp, ← hmap, Functor.map_comp]
    infer_instance
  exact ⟨inferInstance, IsIso.of_isIso_comp_left (F.map (m)) (F.map ((ResK).map a))⟩

variable (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
local notation "a[" E "]" => (E).hom.app (I) ≫ (RP).map (Q.normalizedOppositeToCoinduced Z)

/-- The compact bottom-layer map factors through the restriction of the
normalized parabolic comparison. -/
theorem compactComparison_leftBottomLayer_map
    (E₀ : BK ≅ RK)
    (hE₀ : Q.IsMiddleCompactComparison D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀)
    (E : BP ≅ RP)
    (hmatch : ∀ Y : Representations.{u} Q.ambientPair,
      (ResK).map (E.hom.app Y) =
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ (Q.compactLeviOppositeDualDeterminant hC hB φ)).hom.app Y)
    : E₀.hom.app (UM) ≫ bottom = m ≫ (ResK).map (a[E]) := by
  have hm := Q.bernsteinZuckermanMiddle_compactCoefficient_bottomLayer
    D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
    (Q.compactLeviOppositeDualDeterminant hC hB φ) E₀ hE₀ Z
  dsimp only at hm
  rw [← hmatch (I)] at hm
  simpa only [Functor.map_comp, Category.assoc] using hm

end ClassicalFPP.ProperThetaStableParabolic
