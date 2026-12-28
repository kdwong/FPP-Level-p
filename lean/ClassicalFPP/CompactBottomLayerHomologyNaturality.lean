import ClassicalFPP.BernsteinCompactShapiroNaturality
import ClassicalFPP.CompactOppositeNilradicalHomology
import ClassicalFPP.RelativeDerivedCoinvariants

noncomputable section

set_option quotPrecheck false

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "H" => Q.compactOppositeLeviTangent hC hB
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "HP" => Q.compactOppositeLeviTangentPair hC hB
local notation "hO" => Q.compactOppositeParabolicPair_preservesBracket hC hB
local notation "aH" => Q.compactOppositeLeviTangentPair_adjoint hC hB
local notation "N" => Q.compactOppositeNilradical
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation:max "K" Y:arg => Q.compactOppositeNilradicalChainComplex hC hB Y
local notation:max "E" Y:arg => Q.compactOppositeNilradicalChainIso hC hB Y
local notation:max "RelMap" p:arg => compactPairRelativeCoefficientChainMap H O HP hO aH hB p
local notation:max "π" Y:arg n:arg => compactAbsoluteChainProjection (cN) (Representations.coaction Y) n

/-- A map of normalized coefficients acts on compact opposite
nilradical chains by postcomposition on the coefficient. -/
def compactOppositeNilradicalCoefficientChainMap
    {Y Y' : Representations.{u} O} (p : Y ⟶ Y') : (K Y) ⟶ (K Y') :=
  (E Y).hom ≫ RelMap p ≫ (E Y').inv

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
theorem compactOppositeNilradicalCoefficientChainMap_projection
    {Y Y' : Representations.{u} O} (p : Y ⟶ Y') (n : ℕ) (v : Chains (N) Y.V n) :
    (Q.compactOppositeNilradicalCoefficientChainMap hC hB p).f n (π Y n v) =
      π Y' n (exteriorChainMap LinearMap.id (linearMap p) n v) := by
  have hcancel : Q.compactOppositeNilradicalCoefficientChainMap hC hB p ≫ (E Y').hom =
      (E Y).hom ≫ RelMap p := by
    simp only [compactOppositeNilradicalCoefficientChainMap, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have happ := congrArg (fun f ↦ f.f n (π Y n v)) hcancel
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at happ
  have hcomp :
      (exteriorChainMap LinearMap.id (linearMap p) n).comp
          (exteriorChainMap (N).incl.toLinearMap LinearMap.id n) =
        (exteriorChainMap (N).incl.toLinearMap LinearMap.id n).comp
          (exteriorChainMap LinearMap.id (linearMap p) n) := by
    simp only [exteriorChainMap, ← TensorProduct.map_comp, exteriorPower.map_id,
      LinearMap.id_comp, LinearMap.comp_id]
  let w := exteriorChainMap (N).incl.toLinearMap LinearMap.id n v
  let v' := exteriorChainMap LinearMap.id (linearMap p) n v
  let project := compactPairRelativeChainProjection H O HP hO aH hB Y' n
  apply (ModuleCat.mono_iff_injective ((E Y').hom.f n)).mp inferInstance
  calc
    _ = (RelMap p).f n ((E Y).hom.f n (π Y n v)) := happ
    _ = (RelMap p).f n (compactPairRelativeChainProjection H O HP hO aH hB Y n w) :=
      congrArg ((RelMap p).f n) (Q.compactOppositeNilradicalChainIso_projection hC hB Y n v)
    _ = project (exteriorChainMap LinearMap.id (linearMap p) n w) :=
      compactPairRelativeCoefficientChainMap_projection H O HP hO aH hB p n w
    _ = project (exteriorChainMap (N).incl.toLinearMap LinearMap.id n v') :=
      congrArg project (LinearMap.congr_fun hcomp v)
    _ = _ := (Q.compactOppositeNilradicalChainIso_projection hC hB Y' n v').symm

variable (Z : Representations.{u} Q.leviPair)

local notation "V" => Q.compactOppositeLeviCoefficient hC hB Z
local notation "C₀" => Q.compactOppositeInducedPair hC Z hB
local notation "S₀" => (Q.oppositeInducedCompactSubmodule hC Z).asGK
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "aJ" => Q.compactOppositeParabolicPair_adjoint hC hB
local notation "iJ" => Q.compactOppositeParabolicPair_inclusion hC hB
local notation "dM" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "Ind" => RationalInduction.lieInductionFunctor J M O hM aJ iJ dM

/-- The comparison used in the compact bottom-layer multiplicity calculation. -/
abbrev compactBottomLayerSourceIso : C₀ ≅ S₀ :=
  Classical.choose (Q.exists_compactOppositeInducedPair_iso hC Z hB)

/-- Transport an endomorphism of the normalized compact inducing
representation to the canonical bottom-layer coefficient. -/
abbrev compactBottomLayerSourceEnd (p : V ⟶ V) : S₀ ⟶ S₀ :=
  (Q.compactBottomLayerSourceIso hC hB Z).inv ≫ (Ind).map p ≫
    (Q.compactBottomLayerSourceIso hC hB Z).hom

variable [DecidableEq ι] [DecidableEq κ]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "r" => Q.compactLiePairRestriction hC
local notation "eM" => PairHecke.enoughProjectives S hS hSfin hM
local notation "eO" => PairHecke.enoughProjectives S hS hSfin hO
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "DB" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin r hK hM
local notation "Y" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "TR" => restrictCompact r T
local instance finiteRestrictedType : FiniteDimensional ℂ (TR).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "Tᵛ" => finiteDualModule hB (TR)
local notation "R" => restrictLieFunctor (J).incl iJ aJ
local notation "Tᵒ" => (R).obj (Tᵛ)
local notation "F" => (linearCoyoneda ℂ _).obj (Opposite.op T)
local notation "bU" n => Q.compactBottomLayer_compactHomIsoNilradicalHomology
  hC hB D hD hDfin S hS hSfin i₀ h₀ T l hl h₁ Z n
local notation "DRel" => relativePairDerivedCoinvariantIso H O HP hO aH hB
  (Q.compactOppositeLeviTangentPair_inclusion hC hB)
  (Q.compactOppositeParabolicPair_adjoint_differential hC hB)
  (Q.compactOppositeLeviTangentPair_full hC hB) l hl h₁

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original compact bottom-layer homology comparison transports
coefficient endomorphisms to the actual nilradical coefficient map. -/
theorem compactBottomLayer_compactHomIsoNilradicalHomology_naturality
    (p : V ⟶ V) (n : ℕ) :
    letI := eM
    letI := eO
    (F).map ((DB n).map (Q.compactBottomLayerSourceEnd hC hB Z p)) ≫ (bU n).hom =
      (bU n).hom ≫ HomologicalComplex.homologyMap
        (Q.compactOppositeNilradicalCoefficientChainMap hC hB ((tensorRight Tᵒ hB).map p)) n := by
  letI := eM
  letI := eO
  let q : (Y) ⟶ (Y) := (tensorRight Tᵒ hB).map p
  let A := Q.compactOppositeInduced_compactHomIsoDerivedCoinvariant
    hC hB D hD hDfin S hS hSfin i₀ h₀ T Z n
  let e := Q.compactBottomLayerSourceIso hC hB Z
  let eF := (F).mapIso ((DB n).mapIso e)
  let KHom := HomologicalComplex.homologyMapIso (E Y).symm n
  let G := (DB n) ⋙ (F)
  have hConj : (F).map ((DB n).map (Q.compactBottomLayerSourceEnd hC hB Z p)) ≫ eF.inv =
      eF.inv ≫ (F).map ((DB n).map ((Ind).map p)) := by
    change G.map (e.inv ≫ (Ind).map p ≫ e.hom) ≫ eF.inv =
      eF.inv ≫ G.map ((Ind).map p)
    let p' : C₀ ⟶ C₀ := (Ind).map p
    have hmap : G.map (e.inv ≫ p' ≫ e.hom) = G.map e.inv ≫ G.map p' ≫ G.map e.hom :=
      (G.map_comp e.inv (p' ≫ e.hom)).trans
        (congrArg (fun u ↦ G.map e.inv ≫ u) (G.map_comp p' e.hom))
    refine (congrArg (fun u ↦ u ≫ eF.inv) hmap).trans ?_
    change (eF.inv ≫ G.map p' ≫ eF.hom) ≫ eF.inv = eF.inv ≫ G.map p'
    exact (Category.assoc _ _ _).trans
      (congrArg (fun u ↦ eF.inv ≫ u) ((Category.assoc (G.map p') eF.hom eF.inv).trans
        ((congrArg (fun u ↦ G.map p' ≫ u) eF.hom_inv_id).trans (Category.comp_id _))))
  have h₂ : (F).map ((DB n).map ((Ind).map p)) ≫ A.hom =
      A.hom ≫ ((coinvariantFunctor O).leftDerived n).map q :=
    PairHecke.bernsteinCompactHomIsoInducedDerivedCoinvariant_naturality
      D hD hDfin S hS hSfin r hK hM hC hB (P.compactLiePair_full hC) i₀ h₀ T
      J O aJ iJ dM p n
  have h₃ := relativePairDerivedCoinvariantIso_naturality H O HP hO aH hB
    (Q.compactOppositeLeviTangentPair_inclusion hC hB)
    (Q.compactOppositeParabolicPair_adjoint_differential hC hB)
    (Q.compactOppositeLeviTangentPair_full hC hB) l hl h₁ q n
  have h₄ : HomologicalComplex.homologyMap (RelMap q) n ≫ KHom.hom =
      KHom.hom ≫ HomologicalComplex.homologyMap
        (Q.compactOppositeNilradicalCoefficientChainMap hC hB q) n := by
    change HomologicalComplex.homologyMap (RelMap q) n ≫
        HomologicalComplex.homologyMap (E Y).inv n =
      HomologicalComplex.homologyMap (E Y).inv n ≫
        HomologicalComplex.homologyMap ((E Y).hom ≫ RelMap q ≫ (E Y).inv) n
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun u ↦ HomologicalComplex.homologyMap u n)
      ((E Y).inv_hom_id_assoc _).symm
  let P₀ := ProjectiveResolution.of (Y)
  let I₀ := P₀.isoLeftDerivedObj (coinvariantFunctor O) n
  let I₁ := relativePairCoinvariantHomologyIso H O HP hO aH hB
    (Q.compactOppositeLeviTangentPair_inclusion hC hB)
    (Q.compactOppositeParabolicPair_adjoint_differential hC hB)
    (Q.compactOppositeLeviTangentPair_full hC hB) l hl h₁ (Y) P₀ n
  have hRel : I₀ ≪≫ I₁ = DRel Y n :=
    relativePairCoinvariantHomologyIso_factor H O HP hO aH hB
      (Q.compactOppositeLeviTangentPair_inclusion hC hB)
      (Q.compactOppositeParabolicPair_adjoint_differential hC hB)
      (Q.compactOppositeLeviTangentPair_full hC hB) l hl h₁ (Y) P₀ n
  have he : (bU n).hom = eF.inv ≫ A.hom ≫ (DRel Y n).hom ≫ KHom.hom := by
    change (((eF.symm ≪≫ A) ≪≫ (I₀ ≪≫ I₁)) ≪≫ KHom).hom = _
    have hRelHom := congrArg Iso.hom hRel
    change ((eF.inv ≫ A.hom) ≫ (I₀ ≪≫ I₁).hom) ≫ KHom.hom = _
    exact (congrArg (fun u ↦ ((eF.inv ≫ A.hom) ≫ u) ≫ KHom.hom) hRelHom).trans
      ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
  rw [he]
  exact ((CommSq.mk hConj).vert_comp ((CommSq.mk h₂).vert_comp
    ((CommSq.mk h₃).vert_comp (CommSq.mk h₄)))).w

end ClassicalFPP.ProperThetaStableParabolic
