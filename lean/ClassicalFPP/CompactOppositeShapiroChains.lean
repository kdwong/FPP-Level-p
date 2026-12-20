import ClassicalFPP.CompactOppositeNilradicalHomology
import ClassicalFPP.LieInductionStandardComparison

noncomputable section

set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.PairModule ClassicalFPP.RationalComodule
open ClassicalFPP.RationalInduction ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "H" => Q.compactOppositeLeviTangent hC hB
local notation "HPair" => Q.compactOppositeLeviTangentPair hC hB
local notation "N" => Q.compactLeviTangent hC
local notation "NPair" => Q.compactLeviTangentPair hC hB
local notation "U" => Q.compactOppositeNilradical
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hO" => Q.compactOppositeParabolicPair_preservesBracket hC hB
local notation "hj" => Q.compactOppositeParabolicPair_adjoint hC hB
local notation "ij" => Q.compactOppositeParabolicPair_inclusion hC hB
local notation "dM" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "dO" => Q.compactOppositeParabolicPair_adjoint_differential hC hB
local notation "hH" => Q.compactOppositeLeviTangentPair_adjoint hC hB
local notation "iH" => Q.compactOppositeLeviTangentPair_inclusion hC hB
local notation "fH" => Q.compactOppositeLeviTangentPair_full hC hB
local notation "hN" => Q.compactLeviTangentPair_adjoint hC hB
local notation "iN" => Q.compactLeviTangentPair_inclusion hC hB
local notation "fN" => Q.compactLeviTangentPair_full hC hB

private theorem oppositeTangent_le_comap :
    (H).toSubmodule ≤ (N).toSubmodule.comap (J).incl.toLinearMap := by
  intro x hx
  obtain ⟨d, hd⟩ := hx
  exact ⟨d, (DFunLike.congr_fun (ij) d).symm.trans (congrArg (J).incl hd)⟩

local notation "hHN" => Q.oppositeTangent_le_comap hC hB

variable [EnoughProjectives (PairModule.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (PairModule.{u} (Q.compactLieAtLeviGroup hC))]
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (Y : PairModule.{u} (Q.compactOppositeParabolicPair hC hB))

local notation "Ind" => lieInductionFunctor (J) (M) (O) (hM) (hj) (ij) (dM)
local notation "R" => relativePairProjectiveResolutionArbitrary (H) (O) (HPair)
  (hO) (hH) hB (iH) (dO) (fH) Y l hl h₁
local notation "E" => relativePairTensorCoinvariantChainIso (H) (O) (HPair)
  (hO) (hH) hB (iH) (dO) (fH) Y
local notation "ν" => Q.compactOppositeNilradicalChainIso hC hB Y
local notation "A" => Q.compactOppositeNilradicalChainComplex hC hB Y
local notation "C" => compactPairRelativeChainComplex (N) (M) (NPair) (hM) (hN) hB (Functor.obj (Ind) Y)
local notation "χ" => lieInductionStandardRelativeMap (J) (M) (O) (hM) (hj) (ij) (dM) (hO) (dO)
  (H) (HPair) (hH) (iH) (fH) (N) (NPair) (hN) (iN) (fN) (hHN) hB l hl h₁ Y
local notation "DR" => lieInductionDerivedRelativeHomologyIso (J) (M) (O) (hM) (hj) (ij) (dM) Y
  (N) (NPair) (hN) (iN) (fN) hB l hl h₁

/-- The actual compact opposite-nilradical representative of Shapiro,
through the established standard resolutions and the actual induction unit. -/
def compactOppositeNilradicalShapiroChainMap : (A) ⟶ (C) :=
  ((ν).hom ≫ (E).hom) ≫ (χ)

local notation "F" => Q.compactOppositeNilradicalShapiroChainMap hC hB l hl h₁ Y

/-- The canonical compact nilradical comparison has its original exterior
inclusion and original inducing-vector coefficient on all representatives. -/
theorem compactOppositeNilradicalShapiroChainMap_tmul (n : ℕ) (w : ⋀[ℂ]^n (U)) (y : Y.V) :
    (F).f n (compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
      Y.coaction n (w ⊗ₜ[ℂ] y)) =
    compactPairRelativeChainProjection (N) (M) (NPair) (hM) (hN) hB ((Ind).obj Y) n
      (exteriorPower.map n (J).incl.toLinearMap
        (exteriorPower.map n (U).incl.toLinearMap w) ⊗ₜ[ℂ] compactLieInducedGenerator (J) Y.action y) := by
  let v := exteriorPower.map n (U).incl.toLinearMap w ⊗ₜ[ℂ] y
  have hv : exteriorChainMap (U).incl.toLinearMap LinearMap.id n (w ⊗ₜ[ℂ] y) = v := by
    simp only [exteriorChainMap, TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  have ho := (Q.compactOppositeNilradicalChainIso_projection hC hB Y n (w ⊗ₜ[ℂ] y)).trans
    (congrArg (compactPairRelativeChainProjection (H) (O) (HPair) (hO) (hH) hB Y n) hv)
  have he := (relativePairTensorCoinvariantChainIso_projection (H) (O) (HPair)
    (hO) (hH) hB (iH) (dO) (fH) Y n v).trans
      (relativePairTensorCoinvariantMap_tmul (H) (O) (HPair) (hO) (hH) hB (iH) (dO)
        Y n (exteriorPower.map n (U).incl.toLinearMap w) y)
  have hg := lieInductionStandardRelativeMap_generator (J) (M) (O) (hM) (hj) (ij) (dM)
    (hO) (dO) (H) (HPair) (hH) (iH) (fH) (N) (NPair) (hN) (iN) (fN) (hHN)
    hB l hl h₁ Y n (exteriorPower.map n (U).incl.toLinearMap w) y
  exact (congrArg (fun x ↦ (χ).f n ((E).hom.f n x)) ho).trans
    ((congrArg (fun x ↦ (χ).f n x) he).trans hg)

/-- The standard comparison identifies actual nilradical homology with
the existing derived simultaneous coinvariants, with fixed normalization. -/
def compactOppositeNilradicalDerivedIso (n : ℕ) :
    (A).homology n ≅ ((coinvariantFunctor (O)).leftDerived n).obj Y :=
  HomologicalComplex.homologyMapIso ((ν) ≪≫ (E)) n ≪≫ ((R).isoLeftDerivedObj (coinvariantFunctor (O)) n).symm

local notation "e" => Q.compactOppositeNilradicalDerivedIso hC hB l hl h₁ Y

/-- The explicit nilradical chain representative induces the actual
derived Shapiro map, with no additional comparison hypothesis. -/
theorem compactOppositeNilradicalShapiroChainMap_homology (n : ℕ) :
    HomologicalComplex.homologyMap (F) n = ((e) n).hom ≫ ((DR) n).hom := by
  have hχ := lieInductionStandardRelativeMap_homology (J) (M) (O) (hM) (hj) (ij) (dM)
    (hO) (dO) (H) (HPair) (hH) (iH) (fH) (N) (NPair) (hN) (iN) (fN) (hHN) hB l hl h₁ Y n
  change HomologicalComplex.homologyMap (((ν).hom ≫ (E).hom) ≫ (χ)) n =
    (HomologicalComplex.homologyMap ((ν).hom ≫ (E).hom) n ≫
      ((R).isoLeftDerivedObj (coinvariantFunctor (O)) n).inv) ≫ ((DR) n).hom
  rw [HomologicalComplex.homologyMap_comp]
  exact (congrArg (HomologicalComplex.homologyMap ((ν).hom ≫ (E).hom) n ≫ ·) hχ.symm).trans
    (Category.assoc _ _ _).symm

/-- Each prescribed compact nilradical cycle computes its actual Shapiro image. -/
theorem compactOppositeNilradicalShapiroChainMap_apply_cycle (n : ℕ) (ξ : (A).cycles n) :
    ((DR) n).hom (((e) n).hom ((A).homologyπ n ξ)) =
      (C).homologyπ n (HomologicalComplex.cyclesMap (F) n ξ) := by
  have he := congrArg (fun f ↦ f ((A).homologyπ n ξ))
    (Q.compactOppositeNilradicalShapiroChainMap_homology hC hB l hl h₁ Y n).symm
  exact he.trans (congrArg (fun f ↦ f ξ) (HomologicalComplex.homologyπ_naturality (F) n))

section Multiplicities

variable {ι κ : Type u} [DecidableEq ι] [DecidableEq κ]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (T : PairModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (Z : PairModule.{u} Q.leviPair)

local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "d" => Q.compactBottomLayer_compactHomIsoDerivedCoinvariant hC hB
  D hD hDfin S hS hSfin i₀ h₀ T Z
local notation "b" => Q.compactBottomLayer_compactHomIsoNilradicalHomology hC hB
  D hD hDfin S hS hSfin i₀ h₀ T l hl h₁ Z
local notation "eY" => Q.compactOppositeNilradicalDerivedIso hC hB l hl h₁ (CY)
local notation "FY" => Q.compactOppositeNilradicalShapiroChainMap hC hB l hl h₁ (CY)
local notation "DRY" => lieInductionDerivedRelativeHomologyIso (J) (M) (O) (hM) (hj) (ij) (dM)
  (CY) (N) (NPair) (hN) (iN) (fN) hB l hl h₁

/-- The existing bottom-layer multiplicity isomorphism agrees with the
standard-resolution comparison; its arbitrary resolution choice cancels. -/
theorem compactBottomLayer_compactHomIsoNilradicalHomology_eq_standard (n : ℕ) :
    (b) n = (d) n ≪≫ ((eY) n).symm := by
  let Ares := ProjectiveResolution.of (CY)
  let R₀ := relativePairProjectiveResolutionArbitrary (H) (O) (HPair)
    (hO) (hH) hB (iH) (dO) (fH) (CY) l hl h₁
  let a := Ares.isoLeftDerivedObj (coinvariantFunctor (O)) n
  let r₀ := R₀.isoLeftDerivedObj (coinvariantFunctor (O)) n
  let e₀ := relativePairTensorCoinvariantChainIso (H) (O) (HPair)
    (hO) (hH) hB (iH) (dO) (fH) (CY)
  let ν₀ := Q.compactOppositeNilradicalChainIso hC hB (CY)
  apply Iso.ext
  change ((((d) n).hom ≫ a.hom) ≫
      (a.inv ≫ r₀.hom ≫ HomologicalComplex.homologyMap e₀.inv n)) ≫
        HomologicalComplex.homologyMap ν₀.inv n =
    ((d) n).hom ≫ (r₀.hom ≫ HomologicalComplex.homologyMap (e₀.inv ≫ ν₀.inv) n)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, HomologicalComplex.homologyMap_comp]

/-- The established bottom-layer multiplicity comparison, followed by the
explicit nilradical map, is the existing derived Shapiro comparison. -/
theorem compactBottomLayer_compactHomIsoNilradicalHomology_shapiro (n : ℕ) :
    ((b) n).hom ≫ HomologicalComplex.homologyMap (FY) n = ((d) n).hom ≫ ((DRY) n).hom := by
  have hb := congrArg (fun eta ↦ eta.hom)
    (Q.compactBottomLayer_compactHomIsoNilradicalHomology_eq_standard hC hB
      l hl h₁ D hD hDfin S hS hSfin i₀ h₀ T Z n)
  have hF := Q.compactOppositeNilradicalShapiroChainMap_homology hC hB l hl h₁ (CY) n
  calc
    _ = (((d) n).hom ≫ ((eY) n).inv) ≫ HomologicalComplex.homologyMap (FY) n :=
      congrArg (· ≫ HomologicalComplex.homologyMap (FY) n) hb
    _ = (((d) n).hom ≫ ((eY) n).inv) ≫ (((eY) n).hom ≫ ((DRY) n).hom) :=
      congrArg ((((d) n).hom ≫ ((eY) n).inv) ≫ ·) hF
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id_assoc]

end Multiplicities

end ClassicalFPP.ProperThetaStableParabolic

