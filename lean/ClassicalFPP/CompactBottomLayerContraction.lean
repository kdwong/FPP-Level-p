import ClassicalFPP.CompactLeviUntwistedContraction

noncomputable section

set_option maxHeartbeats 480000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.LieCochain ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "H" => Q.compactLeviTangent hC
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "N" => Q.compactOppositeNilradical
variable {ι : Type u} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))
  (ε : Module.Dual ℂ
    (⋀[ℂ]^(Module.finrank ℂ (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)))
      (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC))) ≃ₗ[ℂ] ℂ)

local notation "MP" => Q.compactLieAtLeviGroup hC
local notation "HP" => Q.compactLeviTangentPair hC hB
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB

section BottomLayer

variable (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (Z : Representations.{u} Q.leviPair)
  [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]
  (ℓ : WithConv (B →ₗ[ℂ] ℂ)) (hℓ : CompactHecke.IsLeftIntegral ℓ) (hℓ₁ : ℓ (1 : B) = 1)
  (Y₀ : Representations.{u} (Q.compactLieAtLeviGroup hC))
  (bX : StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z) ⟶ Y₀)

local instance contractionRestrictedFinite :
    FiniteDimensional ℂ (restrictCompact (Q.compactLiePairRestriction hC) T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "TD" => finiteDualModule hB (restrictCompact (Q.compactLiePairRestriction hC) T)
local notation "VZ" => Q.compactOppositeLeviCoefficient hC hB Z
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)
local notation "I" => Q.compactOppositeInducedPair hC Z hB

private def contractionBottomLayerRealization : (I) ≅ (UM) :=
  Classical.choose (Q.exists_compactOppositeInducedPair_iso hC Z hB)

local notation "EU" => Q.contractionBottomLayerRealization hC hB Z
local notation "FU" => Q.compactBottomLayerNilradicalChainMap hC hB T Z ℓ hℓ hℓ₁
local notation "cX" => compactPairRelativeCoefficientChainMap (H) (MP) (HP) (hM) (hi) hB
  (CategoryTheory.Functor.map (tensorRight (TD) hB) bX)
local notation "G" => (FU) ≫ (cX)
local notation "AX" => Q.compactOppositeNilradicalChainComplex hC hB (CY)
local notation "YX" => tensorProduct Y₀ (TD) hB
local notation "KX" => compactPairRelativeChainComplex (H) (MP) (HP) (hM) (hi) hB (YX)

private abbrev contractionRelativeMap : (AX) ⟶ (KX) := (G)

private abbrev contractionCoefficient (z : (VZ).V) (t₀ : (TD).V) : (YX).V :=
  linearMap bX (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action z)) ⊗ₜ[ℂ] t₀

private abbrev contractionChain (n : ℕ) (w : ⋀[ℂ]^n (N)) (z : (VZ).V) (t₀ : (TD).V) :
    (AX).X n :=
  compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
    (CY).coaction n (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀))

/-- Applying the prescribed coefficient morphism to the actual bottom-layer
chain retains its original exterior and contragredient factors. -/
theorem compactBottomLayerCoefficientNilradicalChainMap_tmul
    (n : ℕ) (w : ⋀[ℂ]^n (N)) (z : (VZ).V) (t₀ : (TD).V) :
    (G).f n (compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
      (CY).coaction n (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀))) =
      compactPairRelativeChainProjection (H) (MP) (HP) (hM) (hi) hB (YX) n
        (exteriorPower.map n (J).incl.toLinearMap (exteriorPower.map n (N).incl.toLinearMap w) ⊗ₜ[ℂ]
          (linearMap bX (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action z)) ⊗ₜ[ℂ] t₀)) := by
  let w' := exteriorPower.map n (J).incl.toLinearMap (exteriorPower.map n (N).incl.toLinearMap w)
  let z' := linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action z)
  have hF : (FU).f n
      (compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
        (CY).coaction n (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀))) =
      compactPairRelativeChainProjection (H) (MP) (HP) (hM) (hi) hB
        (tensorProduct (UM) (TD) hB) n (w' ⊗ₜ[ℂ] (z' ⊗ₜ[ℂ] t₀)) := by
    with_unfolding_all exact Q.compactBottomLayerNilradicalChainMap_tmul hC hB T Z ℓ hℓ hℓ₁ n w z t₀
  have hp := compactPairRelativeCoefficientChainMap_projection (H) (MP) (HP) (hM) (hi) hB
    ((tensorRight (TD) hB).map bX) n (w' ⊗ₜ[ℂ] (z' ⊗ₜ[ℂ] t₀))
  have ht : exteriorChainMap LinearMap.id (linearMap ((tensorRight (TD) hB).map bX)) n
      (w' ⊗ₜ[ℂ] (z' ⊗ₜ[ℂ] t₀)) = w' ⊗ₜ[ℂ] (linearMap bX z' ⊗ₜ[ℂ] t₀) := by
    simp only [exteriorChainMap, TensorProduct.map_tmul, exteriorPower.map_id, LinearMap.id_apply]
    rfl
  exact (congrArg (fun x ↦ (cX).f n x) hF).trans
    (hp.trans (congrArg (compactPairRelativeChainProjection (H) (MP) (HP) (hM) (hi) hB (YX) n) ht))

set_option maxHeartbeats 140000 in
private theorem contraction_on_generators :
    Q.MapsCompactTensorGenerators hC hB (YX)
      (C₁ := AX) (E := (VZ).V) (F := (TD).V)
      (Q.contractionRelativeMap hC hB T Z ℓ hℓ hℓ₁ Y₀ bX)
      (Q.contractionCoefficient hC hB T Z Y₀ bX) (Q.contractionChain hC hB T Z) := by
  intro n w z t₀ g' a b hg ha hb
  change g' = (G) at hg
  change a = compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
    (CY).coaction n (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀)) at ha
  change b = linearMap bX (linearMap (EU).hom (compactLieInducedGenerator (J)
    (VZ).action z)) ⊗ₜ[ℂ] t₀ at hb
  subst g' a b
  exact Q.compactBottomLayerCoefficientNilradicalChainMap_tmul hC hB T Z ℓ hℓ hℓ₁ Y₀ bX n w z t₀

set_option maxHeartbeats 135000 in
/-- The actual coefficient cycle used by the derived Hermitian comparison
has this explicit averaged contraction. Only the total finite nilradical
representative is required to be closed. -/
theorem compactBottomLayerCoefficientDualityCyclesMap_sum
    {α : Type*} (s : Finset α) (w : α → ⋀[ℂ]^Q.degree (N))
    (z : α → (VZ).V) (t₀ : α → (TD).V) :
    Q.HasCompactContractionOnTensors hC hB D hD i₀ h₀ (YX) ε
      (C₁ := AX) (E := (VZ).V) (F := (TD).V)
      (Q.contractionRelativeMap hC hB T Z ℓ hℓ hℓ₁ Y₀ bX)
      (Q.contractionCoefficient hC hB T Z Y₀ bX) (Q.contractionChain hC hB T Z)
      s w z t₀ :=
  Q.compactContraction_of_tensors hC hB D hD i₀ h₀ (YX) ε
      (C₁ := AX) (E := (VZ).V) (F := (TD).V)
      (Q.contractionRelativeMap hC hB T Z ℓ hℓ hℓ₁ Y₀ bX)
      (Q.contractionCoefficient hC hB T Z Y₀ bX) (Q.contractionChain hC hB T Z)
      (Q.contraction_on_generators hC hB T Z ℓ hℓ hℓ₁ Y₀ bX)
      s w z t₀

end BottomLayer

end ClassicalFPP.ProperThetaStableParabolic
