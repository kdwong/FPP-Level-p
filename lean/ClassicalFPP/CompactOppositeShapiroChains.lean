import ClassicalFPP.CompactOppositeNilradicalHomology
import ClassicalFPP.LieInductionStandardComparison

noncomputable section

set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open ClassicalFPP.RationalInduction ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

private theorem mapTensor {V V' W : Type u} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] V') (n : ℕ) (x : ⋀[ℂ]^n V) (y : W) :
    exteriorChainMap f (LinearMap.id : Module.End ℂ W) n (x ⊗ₜ[ℂ] y) =
      exteriorPower.map n f x ⊗ₜ[ℂ] y := by
  rw [exteriorChainMap, TensorProduct.map_tmul, LinearMap.id_apply]

private theorem projectThroughIsos {X₁ X₂ X₃ X₄ : ChainComplex (ModuleCat.{u} ℂ) ℕ}
    (a : X₁ ≅ X₂) (b : X₂ ≅ X₃) (c : X₃ ⟶ X₄) (n : ℕ)
    {x : X₁.X n} {y : X₂.X n} {z : X₃.X n} {w : X₄.X n}
    (ha : a.hom.f n x = y) (hb : b.hom.f n y = z) (hc : c.f n z = w) :
    ((a.hom ≫ b.hom) ≫ c).f n x = w := by
  change c.f n (b.hom.f n (a.hom.f n x)) = w
  rw [ha, hb, hc]

section RelativeProjection

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hQder : letI := Q.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : H),
      coactComponent (tangentFunctional B d) x = ⁅Q.inclusion d, x⁆)
  (M : LieSubalgebra ℂ H) (L : GKCoordinates B M) [L.Presentation]
  (hM : (M.incl.toLinearMap.rTensor B).comp L.adjoint.coact = Q.adjoint.coact.comp M.incl.toLinearMap)
  (hMinc : M.incl.comp L.inclusion = Q.inclusion)
  (hL : Function.Surjective L.inclusion)
  (N : LieSubalgebra ℂ g) (L' : GKCoordinates B N) [L'.Presentation]
  (hN : (N.incl.toLinearMap.rTensor B).comp L'.adjoint.coact = P.adjoint.coact.comp N.incl.toLinearMap)
  (hNinc : N.incl.comp L'.inclusion = P.inclusion)
  (hL' : Function.Surjective L'.inclusion)
  (hMN : M.toSubmodule ≤ N.toSubmodule.comap H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (Z : Representations.{u} Q)

local notation "Ind" => lieInductionFunctor H P Q hP hi hinc hder
local notation "J" => relativePairProjectiveResolutionArbitrary
  M Q L hQ hM hB hMinc hQder hL Z l hl h₁
variable [EnoughProjectives (Representations.{u} Q)] [EnoughProjectives (Representations.{u} P)]

local notation "χ" => lieInductionStandardRelativeMap H P Q hP hi hinc hder hQ hQder
  M L hM hMinc hL N L' hN hNinc hL' hMN hB l hl h₁ Z

local notation "E" => relativePairTensorCoinvariantChainIso M Q L hQ hM hB hMinc hQder hL Z

attribute [local irreducible] relativePairTensorCoinvariantChainIso lieInductionStandardRelativeMap
  relativePairTensorCoinvariantMap

/-- The relative class of the included exterior vector with coefficient
given by the induction unit. -/
abbrev projectedInductionTensor (n : ℕ) (w : ⋀[ℂ]^n H) (z : Z.V) :
    (compactPairRelativeChainComplex N P L' hP hN hB ((Ind).obj Z)).X n :=
  compactPairRelativeChainProjection N P L' hP hN hB ((Ind).obj Z) n
    (exteriorPower.map n H.incl.toLinearMap w ⊗ₜ[ℂ] compactLieInducedGenerator H Z.action z)

set_option maxHeartbeats 540000 in
private theorem throughRelativeProjection
    {X : ChainComplex (ModuleCat.{u} ℂ) ℕ}
    (a : X ≅ compactPairRelativeChainComplex M Q L hQ hM hB Z)
    (T : X ⟶ compactPairRelativeChainComplex N P L' hP hN hB ((Ind).obj Z))
    (hT : T = (a.hom ≫ (E).hom) ≫ (χ))
    (n : ℕ) (x : X.X n) (w : ⋀[ℂ]^n H) (z : Z.V)
    (hx : a.hom.f n x = compactPairRelativeChainProjection M Q L hQ hM hB Z n
      (w ⊗ₜ[ℂ] z)) :
    T.f n x = projectedInductionTensor H P Q hP hi hinc hder N L' hN hB Z n w z := by
  have he := (relativePairTensorCoinvariantChainIso_projection M Q L hQ hM hB hMinc hQder
      hL Z n (w ⊗ₜ[ℂ] z)).trans
    (relativePairTensorCoinvariantMap_tmul M Q L hQ hM hB hMinc hQder Z n w z)
  have hg := lieInductionStandardRelativeMap_generator H P Q hP hi hinc hder hQ hQder
    M L hM hMinc hL N L' hN hNinc hL' hMN hB l hl h₁ Z n w z
  exact (congrArg (fun d ↦ d.f n x) hT).trans (projectThroughIsos a (E) (χ) n hx he hg)

end RelativeProjection

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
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

variable [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (Y : Representations.{u} (Q.compactOppositeParabolicPair hC hB))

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

section
attribute [local irreducible] compactOppositeNilradicalChainIso
  relativePairTensorCoinvariantChainIso lieInductionStandardRelativeMap
  relativePairTensorCoinvariantMap

private theorem nilradicalProjectionTensor (n : ℕ) (w : ⋀[ℂ]^n (U)) (y : Y.V) :
    (ν).hom.f n (compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
      Y.coaction n (w ⊗ₜ[ℂ] y)) =
    compactPairRelativeChainProjection (H) (O) (HPair) (hO) (hH) hB Y n
      (exteriorPower.map n (U).incl.toLinearMap w ⊗ₜ[ℂ] y) :=
  (Q.compactOppositeNilradicalChainIso_projection hC hB Y n (w ⊗ₜ[ℂ] y)).trans
    (congrArg (compactPairRelativeChainProjection (H) (O) (HPair) (hO) (hH) hB Y n)
      (mapTensor (U).incl.toLinearMap n w y))

set_option maxHeartbeats 530000 in
/-- The canonical compact nilradical comparison has its original exterior
inclusion and original inducing-vector coefficient on all representatives. -/
theorem compactOppositeNilradicalShapiroChainMap_tmul (n : ℕ) (w : ⋀[ℂ]^n (U)) (y : Y.V) :
    (F).f n (compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
      Y.coaction n (w ⊗ₜ[ℂ] y)) =
    projectedInductionTensor (J) (M) (O) (hM) (hj) (ij) (dM) (N) (NPair) (hN) hB Y n
      (exteriorPower.map n (U).incl.toLinearMap w) y :=
  throughRelativeProjection (J) (M) (O) (hM) (hj) (ij) (dM)
    (hO) (dO) (H) (HPair) (hH) (iH) (fH) (N) (NPair) (hN) (iN) (fN) (hHN)
    hB l hl h₁ Y (X := (A)) (ν) (F) rfl n
    (compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
      Y.coaction n (w ⊗ₜ[ℂ] y))
    (exteriorPower.map n (U).incl.toLinearMap w) y
    (Q.nilradicalProjectionTensor hC hB Y n w y)

end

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
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (Z : Representations.{u} Q.leviPair)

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
