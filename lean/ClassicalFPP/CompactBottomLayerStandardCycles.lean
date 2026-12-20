import ClassicalFPP.BernsteinCompactStandardCycles
import ClassicalFPP.CompactBottomLayerExtPairing

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.PairModule ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

set_option allowUnsafeReducibility true in
attribute [local irreducible] PairHecke.bernsteinFunctor

universe u
variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (T : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (Z : PairModule.{u} Q.leviPair)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  [EnoughProjectives (PairModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC))]

local notation "MP" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "HP" => Q.compactLeviTangentPair hC hB
local notation "N" => Q.compactOppositeNilradical
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "r" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "l" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hl" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "h₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "UM" => StableSubmodule.asPairModule (Q.oppositeInducedCompactSubmodule hC Z)

local instance bottomCycleRestrictedFinite :
    FiniteDimensional ℂ (restrictCompact (r) T).V := inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "TD" => finiteDualModule hB (restrictCompact (r) T)
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "A" => Q.compactOppositeNilradicalChainComplex hC hB (CY)
local notation "FU" => Q.compactBottomLayerNilradicalChainMap hC hB T Z (l) (hl) (h₁)
local notation "Y" => tensorProduct (UM) (TD) hB
local notation "Rel" => compactPairRelativeChainComplex (H) (MP) (HP) (hM) (hi) hB (Y)
local notation "StdJ" => relativePairProjectiveResolutionArbitrary
  (H) (MP) (HP) (hM) (hi) hB (hinc) (hder) (hH) (UM) (l) (hl) (h₁)
local notation "Ind" => PairHecke.bernsteinFunctor D hD hDfin S hS hSfin (r) (hK) (hM)
local notation "StdC" => Functor.obj (Functor.mapHomologicalComplex (Ind) (ComplexShape.down ℕ))
  (ProjectiveResolution.complex (StdJ))
local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin (r) (hK) (hM)
local notation "StdA" => PairHecke.bernsteinDerived_isoResolution D hD hDfin S hS hSfin
  (r) (hK) (hM) (UM) (StdJ)
local notation "bU" => Q.compactBottomLayer_compactHomIsoNilradicalHomology hC hB
  D hD hDfin S hS hSfin i₀ h₀ T (l) (hl) (h₁) Z
local notation "E" => PairHecke.bernsteinCompactStandardChainIso D hD hDfin S hS hSfin
  (r) (hK) (hM) hC hB (P.compactLiePair_full hC) i₀ h₀ T
  (H) (HP) (hi) (hinc) (hder) (hH) (l) (hl) (h₁) (UM)
local notation "c" => compactCoinvariantHomIso hC (P.compactLiePair_full hC) D hD i₀ h₀ T
local notation "τ" => PairHecke.bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin
  (r) (hK) (hM) hC hB T

/-- The actual prescribed nilradical cycle determines an equivariant cycle
in the standard Bernstein complex of the original compact coefficient. -/
def compactBottomLayerStandardCycleLift (n : ℕ) (ξ : (A).cycles n) : T ⟶ (StdC).cycles n :=
  PairHecke.bernsteinCompactStandardCycleLift D hD hDfin S hS hSfin (r) (hK) (hM)
    hC hB (P.compactLiePair_full hC) i₀ h₀ T (H) (HP) (hi) (hinc) (hder) (hH)
    (l) (hl) (h₁) (UM) n (HomologicalComplex.cyclesMap (FU) n ξ)

local notation "lift" => Q.compactBottomLayerStandardCycleLift hC hB T Z
  D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀

/-- The term of the constructed lift is the inverse actual chain comparison
of the original nilradical chain image. -/
theorem compactBottomLayerStandardCycleLift_i (n : ℕ) (ξ : (A).cycles n) :
    (lift n ξ) ≫ (StdC).iCycles n = (E).inv.f n ((FU).f n ((A).iCycles n ξ)) := by
  have h := PairHecke.bernsteinCompactStandardCycleLift_i D hD hDfin S hS hSfin
    (r) (hK) (hM) hC hB (P.compactLiePair_full hC) i₀ h₀ T
    (H) (HP) (hi) (hinc) (hder) (hH) (l) (hl) (h₁) (UM) n
    (HomologicalComplex.cyclesMap (FU) n ξ)
  have hc := congrArg (fun f ↦ f ξ) (HomologicalComplex.cyclesMap_i (FU) n)
  exact h.trans (congrArg ((E).inv.f n) hc)

/-- This is an actual cycle lift of the original bottom-layer multiplicity
morphism, independent of the resolution used in its existing definition. -/
theorem compactBottomLayerStandardCycleLift_lifts (n : ℕ)
    (f : T ⟶ ((BK) n).obj (UM)) (ξ : (A).cycles n)
    (hξ : ((bU) n).hom f = (A).homologyπ n ξ) :
    (lift n ξ) ≫ (StdC).homologyπ n = f ≫ ((StdA) n).hom := by
  have hrelative := Q.compactBottomLayerNilradicalChainMap_apply_cycle hC hB T Z
    (l) (hl) (h₁) D hD hDfin S hS hSfin i₀ h₀ n f ξ hξ
  have hres := PairHecke.bernsteinCompactHomIsoRelativeHomology_resolution
    D hD hDfin S hS hSfin (r) (hK) (hM) hC hB (P.compactLiePair_full hC)
    i₀ h₀ (H) (HP) (hi) (hinc) (hder) (hH) (l) (hl) (h₁) T
    (UM) (StdJ) (ProjectiveResolution.of (UM)) n
  have hclass := (congrArg (fun e ↦ e f) hres).trans hrelative
  exact PairHecke.bernsteinCompactStandardCycleLift_lifts D hD hDfin S hS hSfin
    (r) (hK) (hM) hC hB (P.compactLiePair_full hC) i₀ h₀ T
    (H) (HP) (hi) (hinc) (hder) (hH) (l) (hl) (h₁) (UM) n f
    (HomologicalComplex.cyclesMap (FU) n ξ) hclass

/-- The actual standard lift retains the entire finite nilradical coefficient
representative. Closedness is required only of the total cycle. -/
theorem compactBottomLayerStandardCycleLift_sum (n : ℕ) {α : Type u}
    (s : Finset α) (w : α → ⋀[ℂ]^n (N)) (z : α → Z.V) (t₀ : α → (TD).V)
    (ξ : (A).cycles n)
    (hξ : (A).iCycles n ξ = ∑ a ∈ s, compactAbsoluteChainProjection (cN) (CY).coaction n
      (w a ⊗ₜ[ℂ] (z a ⊗ₜ[ℂ] t₀ a))) :
    (lift n ξ) ≫ (StdC).iCycles n = ∑ a ∈ s,
      (c).hom.app ((StdC).X n) ((τ).inv.app ((StdJ).complex.X n)
        ((coinvariantRelations (tensorProduct ((StdJ).complex.X n) (TD) hB)).mkQ
          ((compactLieInducedGenerator (H)
            (relativeExteriorPairModule (H) (MP) (HP) (hM) (hi) hB (hinc) (hder) n).action
              (exteriorPower.map n (LieSubalgebra.toSubmodule (H)).mkQ
                (exteriorPower.map n (LieSubalgebra.incl (J)).toLinearMap
                  (exteriorPower.map n (LieSubalgebra.incl (N)).toLinearMap (w a)))) ⊗ₜ[ℂ]
            Q.compactBottomLayerGeneratorComoduleHom hC hB Z (z a)) ⊗ₜ[ℂ] t₀ a))) := by
  have hc := Q.compactBottomLayerStandardCycleLift_i hC hB T Z
    D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ n ξ
  have hs := congrArg (fun v ↦ (E).inv.f n ((FU).f n v)) hξ
  simp only [map_sum] at hs
  apply hc.trans
  apply hs.trans
  apply Finset.sum_congr rfl
  intro a ha
  have ht := Q.compactBottomLayerNilradicalChainMap_tmul hC hB T Z
    (l) (hl) (h₁) n (w a) (z a) (t₀ a)
  have hp := PairHecke.bernsteinCompactStandardChainIso_inv_projection
    D hD hDfin S hS hSfin (r) (hK) (hM) hC hB (P.compactLiePair_full hC) i₀ h₀ T
    (H) (HP) (hi) (hinc) (hder) (hH) (l) (hl) (h₁) (UM) n
    (exteriorPower.map n (LieSubalgebra.incl (J)).toLinearMap
      (exteriorPower.map n (LieSubalgebra.incl (N)).toLinearMap (w a)))
    (Q.compactBottomLayerGeneratorComoduleHom hC hB Z (z a)) (t₀ a)
  exact (congrArg ((E).inv.f n) ht).trans hp

end ClassicalFPP.ProperThetaStableParabolic

