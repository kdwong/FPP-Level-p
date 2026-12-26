import ClassicalFPP.BernsteinZuckermanCompactMultiplicity
import ClassicalFPP.BernsteinCompactTensorAction
import ClassicalFPP.CohomologicalCompactAdjointTransport
import ClassicalFPP.ZuckermanRelativeTensorProjection

noncomputable section

open CategoryTheory WithConv Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.PairHecke ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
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
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (H)
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "U" => CategoryTheory.Functor.obj (ResK)
  (adjointModule P.pairCoordinates P.preservesBracket P.adjoint_differential)
local notation "act" => compactHom_adjointAction (P.compactLiePair_full hC)
  P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
  P.preservesBracket P.adjoint_differential hC

local instance middleCompactAdjointFinite : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] g₀))

private abbrev middleAmbientBernstein :
    GKModule.{u} Q.ambientPair ⥤ GKModule.{u} P.pairCoordinates :=
  let _ := PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  bernsteinDerived D hD hDfin S hS hSfin Q.compactPairRestriction
    P.preservesBracket Q.ambient_preservesBracket Q.degree

local notation "BΓ" => middleAmbientBernstein Q D hD hDfin S hS hSfin
local notation "RΓ" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "MB" => Q.bernsteinZuckermanMiddle_compactHomIso D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀
local notation "RD" => Q.compactLeviRelativeHomologyIsoCohomologyUntwisted hC hB S hS j₀ hj₀
local notation "CH" => LieCochain.relativePairCoefficientCochainFunctor (H) (MPair) (HPair)
  hM hi hB hinc hder hH ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) Q.degree
local notation "RH" => LieCochain.compactPairRelativeCoefficientFunctor (H) (MPair) (HPair)
  hM hi hB ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.down ℕ) Q.degree

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8500 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact middle-degree comparison preserves ambient Lie evaluation
on every finite-dimensional compact multiplicity space. -/
theorem bernsteinZuckermanMiddle_compactHomIso_adjointAction
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ)
    (X : GKModule.{u} Q.ambientPair)
    (T : GKModule.{u} (KPair)) [FiniteDimensional ℂ T.V]
    (f : T ⟶ (ResK).obj ((BΓ).obj X)) :
    let _ : FiniteDimensional ℂ (tensorProduct T (U) hC).V :=
      inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] (U).V))
    ((MB) (tensorProduct T (U) hC) X ε).hom ((act) f) =
      (act) (((MB) T X ε).hom f) := by
  intro _
  let _ : EnoughProjectives (GKModule.{u} Q.ambientPair) :=
    PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  let _ : EnoughProjectives (GKModule.{u} (MPair)) := PairHecke.enoughProjectives S hS hSfin (hM)
  let _ := enoughInjectives Q.ambient_preservesBracket
  let _ := enoughInjectives (hM)
  let hCred := CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
  let hBred := CompactHecke.isLinearlyReductive_of_coalgebra_decomposition S hS j₀ hj₀ hB
  let eB := (Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB (l) (hl) (h₁) Q.degree).app X
  let eR := (Q.zuckermanDerived_compactLieIso hC hB Q.degree).app X
  let V := (ResM).obj X
  let J := ProjectiveResolution.of X
  let I := CategoryTheory.InjectiveResolution.of X
  let J₀ := Q.cohomologicalCompactProjectiveResolution hC hB (l) (hl) (h₁) X J
  let I₀ := RationalInduction.zuckermanLieRestrictionResolution P.k Q.ambient_preservesBracket
    (Q.compactLieAtLeviGroup_adjoint hC) (Q.compactLieAtLeviGroup_inclusion hC)
    Q.ambient_adjoint_differential X I
  let b (W' : GKModule.{u} (KPair)) [FiniteDimensional ℂ W'.V] (J' : ProjectiveResolution V) :=
    bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin (r)
      hK hM hC hB W' (P.compactLiePair_full hC) i₀ h₀ (H) (HPair)
      hi hinc hder hH (l) (hl) (h₁) V J' Q.degree
  let c (W' : GKModule.{u} (KPair)) [FiniteDimensional ℂ W'.V] (I' : CategoryTheory.InjectiveResolution V) :=
    LieCochain.zuckermanCompactHomIsoRelativeCohomology (H) (MPair) (HPair)
      hM hi hB hinc hder hH hBred (r) hK (P.compactLiePair_full hC) hCred W' V I' Q.degree
  let d (W' : GKModule.{u} (KPair)) [FiniteDimensional ℂ W'.V] := by
    let _ : FiniteDimensional ℂ (restrictCompact (r) W').V := inferInstanceAs (FiniteDimensional ℂ W'.V)
    exact (RD) (tensorProduct V (finiteDualModule hB (restrictCompact (r) W')) hB) ε
  have hm (W' : GKModule.{u} (KPair)) [FiniteDimensional ℂ W'.V]
      (w : W' ⟶ (ResK).obj ((BΓ).obj X)) :
      (c W' I₀).hom (((MB) W' X ε).hom w ≫ eR.hom) =
        (d W').hom ((b W' J₀).hom (w ≫ eB.hom)) := by
    let J' := ProjectiveResolution.of V
    let I' := CategoryTheory.InjectiveResolution.of V
    have hb : (b W' J₀).hom = (b W' J').hom :=
      bernsteinCompactHomIsoRelativeHomology_resolution D hD hDfin S hS hSfin (r)
        hK hM hC hB (P.compactLiePair_full hC) i₀ h₀ (H) (HPair) hi hinc hder hH
        (l) (hl) (h₁) W' V J₀ J' Q.degree
    have hc : (c W' I₀).hom = (c W' I').hom :=
      LieCochain.zuckermanCompactHomIsoRelativeCohomology_resolution (H) (MPair) (HPair)
        hM hi hB hinc hder hH hBred (r) W' hK (P.compactLiePair_full hC) hCred V I₀ I' Q.degree
    have ht : ((MB) W' X ε).hom w =
        (c W' I').inv ((d W').hom ((b W' J').hom (w ≫ eB.hom))) ≫ eR.inv := rfl
    rw [hb, hc, ht]
    let v := (d W').hom ((b W' J').hom (w ≫ eB.hom))
    let q := (c W' I').inv v
    have hcancel : (q ≫ eR.inv) ≫ eR.hom = q :=
      (Category.assoc q eR.inv eR.hom).trans
        ((congrArg (q ≫ ·) eR.inv_hom_id).trans (Category.comp_id q))
    exact (congrArg (c W' I').toLinearEquiv hcancel).trans
      ((c W' I').toLinearEquiv.apply_symm_apply v)
  let TU := tensorProduct T (U) hC
  let _ : FiniteDimensional ℂ (restrictCompact (r) T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let _ : FiniteDimensional ℂ (restrictCompact (r) (U)).V := inferInstanceAs (FiniteDimensional ℂ (U).V)
  let GT := tensorRight (finiteDualModule hB (restrictCompact (r) T)) hB
  let a := Q.cohomologicalCompactAdjointCoefficient hC hB X
  let k := restrictCompactTensorDualCompIso (r) hC hB T (U)
  let φ := GT.map a ≫ k.hom.app V
  let x := f ≫ eB.hom
  let f' := ((MB) T X ε).hom f
  let y := f' ≫ eR.hom
  have hbAct : (b TU J₀).hom ((act) f ≫ eB.hom) =
      (RH).map φ ((b T J₀).hom x) := by
    have ha := Q.bernsteinCompactLie_adjointAction hC hB D hD hDfin S hS hSfin i₀ h₀
      (l) (hl) (h₁) X J Q.degree T f
    have ht := bernsteinCompactHomIsoRelativeHomology_tensorCoefficient D hD hDfin S hS hSfin (r)
      hK hM hC hB (P.compactLiePair_full hC) i₀ h₀ (H) (HPair) hi hinc hder hH
      (l) (hl) (h₁) T (U) V a J₀ Q.degree
    exact (congrArg ((b TU J₀).hom) ha).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ht) x)
  have hcAct : (c TU I₀).hom ((act) f' ≫ eR.hom) =
      (CH).map φ ((c T I₀).hom y) := by
    have ha := Q.zuckermanCompactLie_adjointAction hC hB X I Q.degree T f'
    have ht := LieCochain.zuckermanCompactHomIsoRelativeCohomology_tensorCoefficient_restricted
      (H) (MPair) (HPair) hM hi hB hinc hder hH hBred (r) hC T (U) hK
      (P.compactLiePair_full hC) hCred V a I₀ Q.degree
    exact (congrArg ((c TU I₀).hom) ha).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ht) y)
  have hd : (RH).map φ ≫ (d TU).hom = (d T).hom ≫ (CH).map φ := by
    have h : (d T).inv ≫ (RH).map φ = (CH).map φ ≫ (d TU).inv :=
      Q.compactLeviUntwistedDuality_inv_naturality hC hB S hS j₀ hj₀ φ ε
    apply (cancel_epi (d T).inv).mp
    rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  apply (cancel_mono eR.hom).mp
  apply (c TU I₀).toLinearEquiv.injective
  change (c TU I₀).hom (((MB) TU X ε).hom ((act) f) ≫ eR.hom) =
    (c TU I₀).hom ((act) f' ≫ eR.hom)
  rw [hm TU ((act) f), hbAct, hcAct]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hd) ((b T J₀).hom x)).trans
    (congrArg ((CH).map φ) (hm T f).symm)

set_option maxHeartbeats 2150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The middle-degree Bernstein and Zuckerman functors on the same
ambient coefficient are naturally isomorphic as algebraic pair functors. -/
theorem exists_bernsteinZuckermanMiddle_ambientNatIso
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    ∃ E : (BΓ) ≅ (RΓ), ∀ X, (ResK).map (E.hom.app X) =
      (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ ε).hom.app X := by
  let E := Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  refine exists_ambientNatIso_of_compactHom_adjointAction
    (P.compactLiePair_full hC) P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
    P.preservesBracket P.adjoint_differential hC E ?_
  intro X T _ f
  let TU := tensorProduct T (U) hC
  let _ : FiniteDimensional ℂ TU.V := inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] (U).V))
  have hactComp : (act) f ≫ E.hom.app X = ((MB) TU X ε).hom ((act) f) :=
    Q.bernsteinZuckermanMiddle_compactIso_hom_comp D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ TU X ((act) f) ε
  have hvalueComp : f ≫ E.hom.app X = ((MB) T X ε).hom f :=
    Q.bernsteinZuckermanMiddle_compactIso_hom_comp D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ T X f ε
  rw [hactComp, hvalueComp]
  exact Q.bernsteinZuckermanMiddle_compactHomIso_adjointAction D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε X T f

end ClassicalFPP.ProperThetaStableParabolic
