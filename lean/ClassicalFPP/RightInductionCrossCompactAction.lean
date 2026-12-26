import ClassicalFPP.CohomologicalCompactAdjointTransport
import ClassicalFPP.RightCohomologicalRelativeMultiplicity
import ClassicalFPP.ZuckermanRelativeTensorProjection

noncomputable section

set_option quotPrecheck false

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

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
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "U" => (ResK).obj
  (adjointModule P.pairCoordinates P.preservesBracket P.adjoint_differential)
local notation "act" => compactHom_adjointAction (P.compactLiePair_full hC)
  P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
  P.preservesBracket P.adjoint_differential hC
local notation "Co" => LieCochain.relativePairCoefficientCochainFunctor
  (H) (MPair) (HPair) (hM) (hi) hB (hinc) (hder) (hH)
local notation "CoH" n => (Co) ⋙
  HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n

local instance rightCompactAdjointFinite : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] g₀))

local instance rightCompactRestrictedFinite (T : GKModule.{u} (KPair))
    [FiniteDimensional ℂ T.V] : FiniteDimensional ℂ (restrictCompact (r) T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local instance rightCompactRestrictedFunctorFinite (T : GKModule.{u} (KPair))
    [FiniteDimensional ℂ T.V] : FiniteDimensional ℂ ((restrictCompactFunctor (r)).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local instance rightCompactAdjointProductFinite (T D : GKModule.{u} (KPair))
    [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ D.V] :
    FiniteDimensional ℂ (tensorProduct T D hC).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] D.V))

local notation "G" T => tensorRight (finiteDualModule hB (restrictCompact (r) T)) hB
local notation "c" => Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology hC hB

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of a finite tensor coefficient from derived induction to relative
cohomology. The hypothesis identifies its transpose after compact restriction
for every injective resolution of the normalized inducing module. -/
theorem rightCohomologicalInduction_compactHom_tensorEvaluation
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (Z : GKModule.{u} Q.leviPair) (n : ℕ)
    (T D : GKModule.{u} (KPair)) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ D.V]
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z))
    (op : tensorProduct T D hC ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z))
    (a : (ResM).obj (Q.normalizedCoinduced.{u, u, u} Z) ⟶
      (G D).obj ((ResM).obj (Q.normalizedCoinduced.{u, u, u} Z)))
    (hact : ∀ I : CategoryTheory.InjectiveResolution (Q.normalizedCoinduced.{u, u, u} Z),
      let X := Q.normalizedCoinduced.{u, u, u} Z
      let V := (ResM).obj X
      let R := zuckermanDerived (hK) (hM) (r).coordinate.toCoalgHom.toLinearMap n
      let e := (Q.rightCohomologicalInduction_compactLieIso hC hB n Z).hom
      let I₀ := zuckermanLieRestrictionResolution P.k Q.ambient_preservesBracket
        (Q.compactLieAtLeviGroup_adjoint hC) (Q.compactLieAtLeviGroup_inclusion hC)
        Q.ambient_adjoint_differential X I
      op ≫ e = (tensorRightHomIso hC T D).inv.app (R.obj V)
        (f ≫ e ≫ R.map a ≫
          (zuckermanDerivedTensorDualIsoObj (r) hC hB D (hK) (hM) V I₀ n).inv)) :
    let V := (ResM).obj (Q.normalizedCoinduced.{u, u, u} Z)
    let φ := (G T).map a ≫ (restrictCompactTensorDualCompIso (r) hC hB T D).hom.app V
    ((c) hCred hBred (tensorProduct T D hC) Z n).hom op =
      (CoH n).map φ (((c) hCred hBred T Z n).hom f) := by
  letI : EnoughInjectives (GKModule.{u} Q.ambientPair) :=
    enoughInjectives Q.ambient_preservesBracket
  letI : EnoughInjectives (GKModule.{u} MPair) := enoughInjectives (hM)
  let X : GKModule.{u} Q.ambientPair := Q.normalizedCoinduced.{u, u, u} Z
  let V : GKModule.{u} MPair := (ResM).obj X
  let I := CategoryTheory.InjectiveResolution.of X
  let I₀ : CategoryTheory.InjectiveResolution V := zuckermanLieRestrictionResolution P.k Q.ambient_preservesBracket
    (Q.compactLieAtLeviGroup_adjoint hC) (Q.compactLieAtLeviGroup_inclusion hC)
    Q.ambient_adjoint_differential X I
  let R := zuckermanDerived (hK) (hM) (r).coordinate.toCoalgHom.toLinearMap n
  let e := Q.rightCohomologicalInduction_compactLieIso hC hB n Z
  let TU := tensorProduct T D hC
  let φ := (G T).map a ≫ (restrictCompactTensorDualCompIso (r) hC hB T D).hom.app V
  let E (W : GKModule.{u} (KPair)) [FiniteDimensional ℂ W.V]
      (J : CategoryTheory.InjectiveResolution V) :=
    LieCochain.zuckermanCompactHomIsoRelativeCohomology (H) (MPair) (HPair)
      (hM) (hi) hB (hinc) (hder) (hH) hBred (r) (hK) (P.compactLiePair_full hC)
      hCred W V J n
  have hE (W : GKModule.{u} (KPair)) [FiniteDimensional ℂ W.V]
      (g : W ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
      ((c) hCred hBred W Z n).hom g = (E W I₀).hom (g ≫ e.hom) := by
    let J := CategoryTheory.InjectiveResolution.of V
    let src := ModuleCat.of ℂ (W ⟶ R.obj V)
    let tgt := (CoH n).obj ((G W).obj V)
    let x : src := g ≫ e.hom
    let c₀ := (Q.compactMultiplicityCohomologyIso hC hB hCred hBred W Z n).hom
    let c₁ : src ⟶ tgt := (E W I₀).hom
    have h : c₀ = c₁ :=
      LieCochain.zuckermanCompactHomIsoRelativeCohomology_resolution
        (H) (MPair) (HPair) (hM) (hi) hB (hinc) (hder) (hH) hBred
        (r) W (hK) (P.compactLiePair_full hC) hCred V J I₀ n
    calc
      ((c) hCred hBred W Z n).hom g = c₀ x :=
        Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology_apply hC hB hCred hBred W Z n g
      _ = c₁ x := congrArg (fun k : src ⟶ tgt ↦ k x) h
  let b := R.map a ≫ (zuckermanDerivedTensorDualIsoObj (r) hC hB D (hK) (hM) V I₀ n).inv
  let t := (tensorRightHomIso hC T D).inv.app (R.obj V)
  let g := f ≫ e.hom
  have ha : op ≫ e.hom = t (g ≫ b) := by
    have h : op ≫ e.hom = t (f ≫ (e.hom ≫ b)) :=
      hact I
    exact h.trans (congrArg (fun k ↦ t k) (Category.assoc f e.hom b).symm)
  have ht : (E TU I₀).hom (t (g ≫ b)) = (CoH n).map φ ((E T I₀).hom g) := by
    have h := LieCochain.zuckermanCompactHomIsoRelativeCohomology_tensorCoefficient_restricted
      (H) (MPair) (HPair) (hM) (hi) hB (hinc) (hder) (hH) hBred (r) hC T D (hK)
      (P.compactLiePair_full hC) hCred V a I₀ n
    let src := ModuleCat.of ℂ (T ⟶ R.obj V)
    let tgt := (CoH n).obj ((G TU).obj V)
    let x : src := g
    exact congrArg (fun k : src ⟶ tgt ↦ k x) h
  exact (hE TU op).trans ((congrArg ((E TU I₀).hom) ha).trans
    (ht.trans (congrArg ((CoH n).map φ) (hE T f).symm)))

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact multiplicity comparison for actual right cohomological
induction commutes with evaluation by the ambient Lie algebra. -/
theorem rightCohomologicalInduction_compactHom_adjointAction
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (Z : GKModule.{u} Q.leviPair) (n : ℕ)
    (T : GKModule.{u} (KPair)) [FiniteDimensional ℂ T.V]
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
    let X := Q.normalizedCoinduced.{u, u, u} Z
    let φ := (G T).map (Q.cohomologicalCompactAdjointCoefficient hC hB X) ≫
      (restrictCompactTensorDualCompIso (r) hC hB T (U)).hom.app ((ResM).obj X)
    ((c) hCred hBred (tensorProduct T (U) hC) Z n).hom ((act) f) =
      (CoH n).map φ (((c) hCred hBred T Z n).hom f) := by
  exact Q.rightCohomologicalInduction_compactHom_tensorEvaluation hC hB hCred hBred Z n T (U)
    f ((act) f) (Q.cohomologicalCompactAdjointCoefficient hC hB (Q.normalizedCoinduced.{u, u, u} Z))
    (fun I ↦ Q.zuckermanCompactLie_adjointAction hC hB _ I n T f)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
theorem compactRelativeCohomology_precomp
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (Z : GKModule.{u} Q.leviPair) (n : ℕ)
    (T T' : GKModule.{u} (KPair)) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ T) (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
    let V := (ResM).obj (Q.normalizedCoinduced.{u, u, u} Z)
    let ψ := tensorRightFactorMap hB V
      (finiteDualModuleMap hB ((restrictCompactFunctor (r)).map b))
    ((c) hCred hBred T' Z n).hom (b ≫ f) =
      (CoH n).map ψ (((c) hCred hBred T Z n).hom f) := by
  intro V ψ
  letI : EnoughInjectives (GKModule.{u} MPair) := enoughInjectives (hM)
  let J := CategoryTheory.InjectiveResolution.of V
  let R := zuckermanDerived (hK) (hM) (r).coordinate.toCoalgHom.toLinearMap n
  let e := (Q.rightCohomologicalInduction_compactLieIso hC hB n Z).hom
  let D (W : GKModule.{u} (KPair)) [FiniteDimensional ℂ W.V] :
      ModuleCat.of ℂ (W ⟶ R.obj V) ⟶ (CoH n).obj ((G W).obj V) :=
    (LieCochain.zuckermanCompactHomIsoRelativeCohomology
      (H) (MPair) (HPair) (hM) (hi) hB (hinc) (hder) (hH) hBred (r) (hK)
      (P.compactLiePair_full hC) hCred W V J n).hom
  let src := ModuleCat.of ℂ (T ⟶ R.obj V)
  let tgt := (CoH n).obj ((G T').obj V)
  let w : src := f ≫ e
  have hb := LieCochain.zuckermanCompactHomIsoRelativeCohomology_precomp
    (H) (MPair) (HPair) (hM) (hi) hB (hinc) (hder) (hH) hBred (r) (hK)
    (P.compactLiePair_full hC) hCred T' V J b n
  have hpre : D T' (b ≫ w) = (CoH n).map ψ (D T w) :=
    congrArg (fun k : src ⟶ tgt ↦ k w) hb
  have hEval (W : GKModule.{u} (KPair)) [FiniteDimensional ℂ W.V]
      (g : W ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
      ((c) hCred hBred W Z n).hom g = D W (g ≫ e) :=
    Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology_apply
      hC hB hCred hBred W Z n g
  calc
    ((c) hCred hBred T' Z n).hom (b ≫ f) = D T' ((b ≫ f) ≫ e) := hEval T' (b ≫ f)
    _ = D T' (b ≫ w) := congrArg (D T') (Category.assoc b f e)
    _ = (CoH n).map ψ (D T w) := hpre
    _ = _ := congrArg ((CoH n).map ψ) (hEval T f).symm

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compact intertwiner into the tensor product with the adjoint
representation transfers the ambient Lie action between two compact
multiplicity spaces. -/
theorem rightCohomologicalInduction_compactHom_crossAction
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (Z : GKModule.{u} Q.leviPair) (n : ℕ)
    (T T' : GKModule.{u} (KPair)) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ tensorProduct T (U) hC)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
    let X := Q.normalizedCoinduced.{u, u, u} Z
    let V := (ResM).obj X
    let φ := (G T).map (Q.cohomologicalCompactAdjointCoefficient hC hB X) ≫
      (restrictCompactTensorDualCompIso (r) hC hB T (U)).hom.app V
    let ψ := tensorRightFactorMap hB V
      (finiteDualModuleMap hB ((restrictCompactFunctor (r)).map b))
    ((c) hCred hBred T' Z n).hom (b ≫ (act) f) =
      (CoH n).map (φ ≫ ψ) (((c) hCred hBred T Z n).hom f) := by
  intro X V φ ψ
  let TU := tensorProduct T (U) hC
  let fAdj : TU ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z) := (act) f
  calc
    ((c) hCred hBred T' Z n).hom (b ≫ fAdj) = (CoH n).map ψ (((c) hCred hBred TU Z n).hom fAdj) :=
      Q.compactRelativeCohomology_precomp hC hB hCred hBred Z n TU T' b fAdj
    _ = (CoH n).map ψ ((CoH n).map φ (((c) hCred hBred T Z n).hom f)) :=
      congrArg ((CoH n).map ψ)
        (Q.rightCohomologicalInduction_compactHom_adjointAction hC hB hCred hBred Z n T f)
    _ = _ := by
      let A := (CoH n).obj ((G T).obj V)
      let tgt := (CoH n).obj ((G T').obj V)
      let x : A := ((c) hCred hBred T Z n).hom f
      exact congrArg (fun k : A ⟶ tgt ↦ k x) ((CoH n).map_comp φ ψ).symm

end ClassicalFPP.ProperThetaStableParabolic
