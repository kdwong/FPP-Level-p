import ClassicalFPP.DerivedEnvelopingEvaluation
import ClassicalFPP.EnvelopingPBWPair
import ClassicalFPP.RightInductionCrossCompactAction
import ClassicalFPP.RightInductionCrossCoefficientEvaluation
import ClassicalFPP.ParabolicCompactPBW
import ClassicalFPP.FixedEnvelopingLieRestriction

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct


namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

private theorem transpose_postcompose_inv {C : Type*} [Category* C]
    {S T U V W X Y : C} {f : T ⟶ S} {a : S ⟶ U} {b : U ⟶ V} {c : V ⟶ W}
    {p : W ≅ X} {e : S ⟶ Y} {m : Y ⟶ X} {r : T ⟶ V} {z : T ⟶ W}
    (hs : a ≫ b ≫ c ≫ p.hom = e ≫ m) (hb : z = r ≫ c) (ha : r = f ≫ a ≫ b) :
    z = f ≫ e ≫ m ≫ p.inv := by
  have h : a ≫ b ≫ c = (e ≫ m) ≫ p.inv :=
    p.eq_comp_inv.mpr (by simpa only [Category.assoc] using hs)
  rw [hb, ha, Category.assoc, Category.assoc, h, Category.assoc]

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B) (d : ℕ)

include Q

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "K" => P.compactLiePair hC
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "r" => Q.compactPairRestriction
local notation "s" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hp" => P.compactLiePair_adjoint hC
local notation "hq" => Q.compactLieAtLeviGroup_adjoint hC
local notation "ip" => P.compactLiePair_inclusion hC
local notation "iq" => Q.compactLieAtLeviGroup_inclusion hC
local notation "dp" => P.adjoint_differential
local notation "dq" => Q.ambient_adjoint_differential
local notation "ResK" => restrictLieFunctor P.k.incl ip hp
local notation "ResM" => restrictLieFunctor P.k.incl iq hq

local notation "E" => envelopingPBWPair P.pairCoordinates P.preservesBracket hC dp d
local notation "E₀" => restrictCompact r E
local notation "Eₖ" => (ResK).obj E
local notation "Eₖ₀" => restrictCompact s Eₖ
local notation "j" => envelopingPBWEmbedding P.pairCoordinates P.preservesBracket hC dp d

local instance : FiniteDimensional ℂ (E).V :=
  envelopingPBWPair_finite P.pairCoordinates P.preservesBracket hC dp d
local instance : FiniteDimensional ℂ (E₀).V := inferInstanceAs (FiniteDimensional ℂ (E).V)
local instance : FiniteDimensional ℂ (Eₖ).V := inferInstanceAs (FiniteDimensional ℂ (E).V)
local instance : FiniteDimensional ℂ (Eₖ₀).V := inferInstanceAs (FiniteDimensional ℂ (E).V)

private theorem restrictedPBWEmbedding_atPoint (p : B →ₐ[ℂ] ℂ) (v : (E₀).V) :
    j (atPoint p (E₀).coaction v) = atPoint p Q.ambientEnvelopingCoaction (j v) := by
  let p₀ := p.comp (r).coordinate.toAlgHom
  have h₁ : atPoint p (E₀).coaction v = atPoint p₀ (E).coaction v := by
    change LinearMap.tensorComponent p.toLinearMap
        (TensorProduct.map LinearMap.id (r).coordinate.toCoalgHom.toLinearMap ((E).coact v)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  have h₂ : atPoint p Q.ambientEnvelopingCoaction (j v) =
      atPoint p₀ (EnvelopingCoaction.comodule P.adjoint P.preservesBracket) (j v) := by
    change LinearMap.tensorComponent p.toLinearMap
      (EnvelopingCoaction.algebraMap Q.ambientPair.adjoint Q.ambient_preservesBracket (j v)) = _
    rw [(r).enveloping_adjoint P.preservesBracket Q.ambient_preservesBracket,
      LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  rw [h₁, h₂]
  exact envelopingPBWEmbedding_atPoint P.pairCoordinates P.preservesBracket hC dp d p₀ v

/-- The relative PBW projection on a finite ambient PBW coefficient is
equivariant for the original compact Levi group. -/
def envelopingPBWLeviProjection :
    letI := (Eₖ₀).coaction
    letI := Q.leviEnvelopingCoaction
    Hom ℂ B (Eₖ₀).V (UniversalEnvelopingAlgebra ℂ Q.l) := by
  letI := (Eₖ₀).coaction
  letI := Q.leviEnvelopingCoaction
  refine ⟨Q.envelopingProjection.comp j, ?_⟩
  apply colinear_of_algebraicPoints hB
  intro p v
  change Q.envelopingProjection (j (atPoint p (E₀).coaction v)) =
    atPoint p Q.leviEnvelopingCoaction (Q.envelopingProjection (j v))
  exact (congrArg Q.envelopingProjection (Q.restrictedPBWEmbedding_atPoint hC d p v)).trans
    (atPoint_natural p Q.envelopingProjection Q.envelopingProjection_rational (j v)).symm

local notation "μ" => envelopingEvaluation P.preservesBracket hC E j
  (envelopingPBWEmbedding_action P.pairCoordinates P.preservesBracket hC dp d)
  (envelopingPBWEmbedding_atPoint P.pairCoordinates P.preservesBracket hC dp d)

local notation "ν" => envelopingEvaluation Q.ambient_preservesBracket hB E₀ j
  (envelopingPBWEmbedding_action P.pairCoordinates P.preservesBracket hC dp d)
  (Q.restrictedPBWEmbedding_atPoint hC d)

private theorem restrictCompact_envelopingEvaluation (X : GKModule.{u} P.pairCoordinates) :
    (restrictCompactTensorIso r hC hB E).hom.app X ≫ (ν).app ((restrictCompactFunctor r).obj X) =
      (restrictCompactFunctor r).map ((μ).app X) := by
  apply hom_ext
  apply TensorProduct.ext'
  intro v t
  rfl

local notation "μᵛ" => transposeTensorEvaluation hC E μ
local notation "νᵛ" => transposeTensorEvaluation hB E₀ ν
local notation "eK" => restrictLieTensorDualIso P.k.incl ip hp hC E
local notation "eC" => zuckermanLieRestrictionCoefficientIso P.k r s rfl hB hp hq ip iq E
local notation "G" => tensorRight (finiteDualModule hB Eₖ₀) hB
local notation "Gₖ" => tensorRight (finiteDualModule hC Eₖ) hC

/-- The transpose of enveloping evaluation on the normalized inducing
coefficient, after compact Lie restriction. -/
def cohomologicalCompactPBWCoefficient (X : GKModule.{u} Q.ambientPair) :
    (ResM).obj X ⟶ (G).obj ((ResM).obj X) :=
  (ResM).map ((νᵛ).app X) ≫ (eC).hom.app X

omit Q in
/-- Compact multiplicity evaluation by a finite step of the actual
ambient enveloping algebra. -/
def compactHom_envelopingPBWAction (Q : ProperThetaStableParabolic P B)
    {T : GKModule.{u} K} {X : GKModule.{u} P.pairCoordinates} (f : T ⟶ (ResK).obj X) :
    tensorProduct T Eₖ hC ⟶ (ResK).obj X :=
  (tensorRight Eₖ hC).map f ≫
    envelopingActionAlong P.k.incl ip hp P.preservesBracket hC Eₖ j
      (fun y t ↦ envelopingPBWEmbedding_action P.pairCoordinates P.preservesBracket hC dp d (y : 𝔤) t)
      (envelopingPBWEmbedding_atPoint P.pairCoordinates P.preservesBracket hC dp d) X

@[simp] theorem compactHom_envelopingPBWAction_apply
    {T : GKModule.{u} K} {X : GKModule.{u} P.pairCoordinates} (f : T ⟶ (ResK).obj X)
    (v : T.V) (a : (Eₖ).V) :
    linearMap (Q.compactHom_envelopingPBWAction hC d f) (v ⊗ₜ[ℂ] a) =
      (UniversalEnvelopingAlgebra.lift ℂ X.action) (j a) (linearMap f v) := rfl

/-- Evaluation by ambient enveloping operators is natural in the
module on which those operators act. -/
theorem compactHom_envelopingPBWAction_postcompose
    {T : GKModule.{u} K} {X Y : GKModule.{u} P.pairCoordinates}
    (f : T ⟶ (ResK).obj X) (q : X ⟶ Y) :
    Q.compactHom_envelopingPBWAction hC d (f ≫ (ResK).map q) =
      Q.compactHom_envelopingPBWAction hC d f ≫ (ResK).map q := by
  apply hom_ext
  apply TensorProduct.ext'
  intro v a
  simp only [linearMap_comp, LinearMap.comp_apply]
  exact (enveloping_action_natural (linearMap q) (morphism_intertwines q).1
    (j a) (linearMap f v)).symm

private theorem compactHom_envelopingPBWAction_transpose
    {T : GKModule.{u} K} {X : GKModule.{u} P.pairCoordinates} (f : T ⟶ (ResK).obj X) :
    (tensorRightHomIso hC T Eₖ).hom.app ((ResK).obj X)
      (Q.compactHom_envelopingPBWAction hC d f) =
    f ≫ (ResK).map ((μᵛ).app X) ≫ (eK).hom.app X := by
  let Y := (ResK).obj X
  let a := Q.compactHom_envelopingPBWAction hC d f
  rw [tensorRightHomIso_hom_app]
  apply hom_ext
  apply LinearMap.ext
  intro t
  apply (tensorDualEval hC Eₖ Y).injective
  apply LinearMap.ext
  intro x
  change tensorDualEval hC Eₖ Y
    (linearMap ((tensorDualAdjunction hC Eₖ).homEquiv T Y a) t) x =
    tensorDualEval hC Eₖ Y
      (linearMap ((eK).hom.app X) (linearMap ((μᵛ).app X) (linearMap f t))) x
  rw [tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change tensorDualEval hC Eₖ Y
      (linearMap (tensorDualHomLinearEquiv hC Eₖ T Y a) t) x =
    tensorDualEval hC Eₖ Y
      (linearMap ((eK).hom.app X) (linearMap ((μᵛ).app X) (linearMap f t))) x
  rw [tensorDualHomLinearEquiv_apply_eval, restrictLieTensorDualIso_hom_apply P.k.incl ip hp hC E X]
  exact (Q.compactHom_envelopingPBWAction_apply hC d f t x).trans
    (transposeTensorEvaluation_apply hC E μ X (linearMap f t) x).symm

local notation "Γ" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "Γₖ" => zuckermanDerived hK hM Q.restriction.toCoalgHom.toLinearMap
local notation "eR" => Q.zuckermanDerived_compactLieIso hC hB
local notation "Iₖ" => zuckermanLieRestrictionResolution P.k Q.ambient_preservesBracket hq iq dq

/-- The compact Lie comparison on derived Zuckerman induction carries
finite enveloping-operator evaluation to evaluation on the inducing
coefficient. -/
theorem zuckermanCompactLie_envelopingPBWAction
    (X : GKModule.{u} Q.ambientPair) (I : CategoryTheory.InjectiveResolution X) (n : ℕ)
    (T : GKModule.{u} K) (f : T ⟶ (ResK).obj ((Γ n).obj X)) :
    Q.compactHom_envelopingPBWAction hC d f ≫ (eR n).hom.app X =
      (tensorRightHomIso hC T Eₖ).inv.app ((Γₖ n).obj ((ResM).obj X))
        (f ≫ (eR n).hom.app X ≫ (Γₖ n).map (Q.cohomologicalCompactPBWCoefficient hC hB d X) ≫
          (zuckermanDerivedTensorDualIsoObj s hC hB Eₖ hK hM ((ResM).obj X)
            (Iₖ X I) n).inv) := by
  let Z := (Γ n).obj X
  let W := (Γₖ n).obj ((ResM).obj X)
  let e := (eR n).hom.app X
  let p := zuckermanDerivedTensorDualIsoObj s hC hB Eₖ hK hM ((ResM).obj X) (Iₖ X I) n
  let m := (Γₖ n).map (Q.cohomologicalCompactPBWCoefficient hC hB d X)
  let b := Q.compactHom_envelopingPBWAction hC d f
  let u := tensorRightHomIso hC T Eₖ
  have hs : (ResK).map ((μᵛ).app Z) ≫ (eK).hom.app Z ≫ (Gₖ).map e ≫ p.hom = e ≫ m :=
    zuckermanDerivedLieRestriction_tensorEvaluation P.k r s rfl hC hB P.preservesBracket
      Q.ambient_preservesBracket hp hq ip iq dp dq hK hM E μ ν
      (Q.restrictCompact_envelopingEvaluation hC hB d) X I n
  have hb : (u.hom.app W).hom (b ≫ e) =
      (u.hom.app ((ResK).obj Z)).hom b ≫ (Gₖ).map e := by
    rw [tensorRightHomIso_hom_app, tensorRightHomIso_hom_app]
    exact (tensorDualAdjunction hC Eₖ).homEquiv_naturality_right b e
  have ha : (u.hom.app ((ResK).obj Z)).hom b =
      f ≫ (ResK).map ((μᵛ).app Z) ≫ (eK).hom.app Z :=
    Q.compactHom_envelopingPBWAction_transpose hC d f
  have ht := transpose_postcompose_inv (p := p) hs hb ha
  exact (u.app W).toLinearEquiv.injective
    (ht.trans ((u.app W).toLinearEquiv.apply_symm_apply (f ≫ e ≫ m ≫ p.inv)).symm)



local notation "H" => Q.compactLeviTangent hC
local notation "L" => Q.compactLeviTangentPair hC hB
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hL" => Q.compactLeviTangentPair_full hC hB

local notation:max "CoH" n:arg =>
  LieCochain.relativePairCoefficientCochainFunctor H M L hM hi hB hinc hder hL ⋙
    HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n

local notation:max "Gᵀ" T:arg => tensorRight (finiteDualModule hB (restrictCompact s T)) hB
local notation "c" => Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology hC hB
local notation:max "Act" f:arg => Q.compactHom_envelopingPBWAction hC d f
set_option hygiene false in
local notation:max "Xind" Z:arg => Q.normalizedCoinduced.{u, u, u} Z
local notation:max "Yind" Z:arg => (ResM).obj (Xind Z)
local notation:max "Φ" Z:arg T:arg => (Gᵀ T).map (Q.cohomologicalCompactPBWCoefficient hC hB d (Xind Z)) ≫
  (restrictCompactTensorDualCompIso s hC hB T Eₖ).hom.app (Yind Z)
local notation:max "Ψ" Z:arg b:arg => tensorRightFactorMap hB (Yind Z)
  (finiteDualModuleMap hB ((restrictCompactFunctor s).map b))

attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj
local instance (T : GKModule.{u} K) [FiniteDimensional ℂ T.V] :
    FiniteDimensional ℂ (tensorProduct T Eₖ hC).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] (Eₖ).V))

set_option backward.isDefEq.respectTransparency false in
/-- The relative cohomology comparison commutes with evaluation by a
finite step of the ambient enveloping algebra. -/
theorem rightCohomologicalInduction_compactHom_envelopingPBWAction
    (hCred : IsLinearlyReductive.{u} A) (hBred : IsLinearlyReductive.{u} B)
    (Z : GKModule.{u} Q.leviPair) (n : ℕ)
    (T : GKModule.{u} K) [FiniteDimensional ℂ T.V]
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
    (c hCred hBred (tensorProduct T Eₖ hC) Z n).hom (Act f) =
      (CoH n).map (Φ Z T) ((c hCred hBred T Z n).hom f) := by
  exact Q.rightCohomologicalInduction_compactHom_tensorEvaluation hC hB hCred hBred Z n T Eₖ
    f (Act f) (Q.cohomologicalCompactPBWCoefficient hC hB d (Xind Z))
    (fun I ↦ Q.zuckermanCompactLie_envelopingPBWAction hC hB d (Xind Z) I n T f)

set_option backward.isDefEq.respectTransparency false in
/-- A compact intertwiner into the tensor product with a finite PBW
coefficient transfers all of its operators between compact multiplicity spaces. -/
theorem rightCohomologicalInduction_compactHom_envelopingCrossAction
    (hCred : IsLinearlyReductive.{u} A) (hBred : IsLinearlyReductive.{u} B)
    (Z : GKModule.{u} Q.leviPair) (n : ℕ)
    (T T' : GKModule.{u} K) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ tensorProduct T Eₖ hC) (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) :
    (c hCred hBred T' Z n).hom (b ≫ Act f) =
      (CoH n).map (Φ Z T ≫ Ψ Z b) ((c hCred hBred T Z n).hom f) := by
  let TU := tensorProduct T Eₖ hC
  let φ := Φ Z T
  let ψ := Ψ Z b
  have h := Q.compactRelativeCohomology_precomp hC hB hCred hBred Z n TU T' b (Act f)
  have ha := Q.rightCohomologicalInduction_compactHom_envelopingPBWAction hC hB d
    hCred hBred Z n T f
  let V := (CoH n).obj ((Gᵀ T).obj (Yind Z))
  let V' := (CoH n).obj ((Gᵀ T').obj (Yind Z))
  let x : V := (c hCred hBred T Z n).hom f
  have he : (CoH n).map ψ ((CoH n).map φ x) = (CoH n).map (φ ≫ ψ) x :=
    congrArg (fun k : V ⟶ V' ↦ k x) ((CoH n).map_comp φ ψ).symm
  exact h.trans ((congrArg ((CoH n).map ψ) ha).trans he)

/-- The finite pairing in the restricted transpose evaluates on the actual
enveloping coefficient, with the original normalization. -/
theorem cohomologicalCompactPBWCoefficient_eval
    (X : GKModule.{u} Q.ambientPair) (v : X.V) (a : (Eₖ₀).V) :
    tensorDualEval hB Eₖ₀ ((ResM).obj X)
      (linearMap (Q.cohomologicalCompactPBWCoefficient hC hB d X) v) a =
      (UniversalEnvelopingAlgebra.lift ℂ X.action) (j a) v := by
  let k := (eC).hom.app X
  let f := (νᵛ).app X
  let k₀ : (tensorProduct X (finiteDualModule hB E₀) hB).V →ₗ[ℂ]
      (tensorProduct X (finiteDualModule hB E₀) hB).V := linearMap (P := M) k
  have hk (w : (tensorProduct X (finiteDualModule hB E₀) hB).V) :
      k₀ w = w := by
    have he : k₀ = LinearMap.id := by
      apply TensorProduct.ext'
      intro z φ
      rfl
    exact LinearMap.congr_fun he w
  change tensorDualEval hB Eₖ₀ ((ResM).obj X) (k₀ (linearMap f v)) a = _
  rw [hk]
  exact (transposeTensorEvaluation_apply hB E₀ ν X v a).trans
    (envelopingEvaluation_apply Q.ambient_preservesBracket hB E₀ j _ _ X v a)

local notation:max "Φ₀" X:arg T:arg => (Gᵀ T).map (Q.cohomologicalCompactPBWCoefficient hC hB d X) ≫
  (restrictCompactTensorDualCompIso s hC hB T Eₖ).hom.app ((ResM).obj X)
local notation:max "Ψ₀" X:arg b:arg => tensorRightFactorMap hB ((ResM).obj X)
  (finiteDualModuleMap hB ((restrictCompactFunctor s).map b))

/-- The coefficient map of an ambient compact intertwiner evaluates by
the enveloping operators in its tensor factor. -/
theorem cohomologicalCompactEnvelopingCrossCoefficient_eval
    {T T' : GKModule.{u} K} [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (X : GKModule.{u} Q.ambientPair) (b : T' ⟶ tensorProduct T Eₖ hC)
    (z : ((Gᵀ T).obj ((ResM).obj X)).V) (v' : T'.V) :
    tensorDualEval hB (restrictCompact s T') ((ResM).obj X)
      (linearMap (Φ₀ X T ≫ Ψ₀ X b) z) v' =
      TensorProduct.lift (LinearMap.flip
        ((UniversalEnvelopingAlgebra.lift ℂ X.action).toLinearMap.comp j) ∘ₗ
          (tensorDualEval hB (restrictCompact s T) ((ResM).obj X) z)) (linearMap b v') := by
  let V := (ResM).obj X
  let a := Q.cohomologicalCompactPBWCoefficient hC hB d X
  let k := restrictCompactTensorDualCompIso s hC hB T Eₖ
  let TU := tensorProduct T Eₖ hC
  let b₀ : restrictCompact s T' ⟶ restrictCompact s TU := (restrictCompactFunctor s).map b
  let w := linearMap (k.hom.app V) (linearMap ((Gᵀ T).map a) z)
  let F := tensorDualEval hB (restrictCompact s TU) V w
  let F' := TensorProduct.lift
    (LinearMap.flip ((UniversalEnvelopingAlgebra.lift ℂ X.action).toLinearMap.comp j) ∘ₗ
      (tensorDualEval hB (restrictCompact s T) V z))
  have he : F = F' := by
    apply TensorProduct.ext'
    intro v x
    change tensorDualEval hB (restrictCompact s TU) V
      (linearMap (k.hom.app V) (linearMap ((Gᵀ T).map a) z)) (v ⊗ₜ[ℂ] x) =
        (UniversalEnvelopingAlgebra.lift ℂ X.action) (j x)
          (tensorDualEval hB (restrictCompact s T) V z v)
    exact (restrictCompactTensorDualCompIso_eval hC hB s T Eₖ V (linearMap ((Gᵀ T).map a) z) v x).trans
      ((congrArg (fun y ↦ tensorDualEval hB Eₖ₀ V y x)
        (tensorDualEval_map hB (restrictCompact s T) a z v)).trans
        (Q.cohomologicalCompactPBWCoefficient_eval hC hB d X _ x))
  exact (tensorDualEval_factorMap hB b₀ V w v').trans (LinearMap.congr_fun he (linearMap b v'))

end ClassicalFPP.ProperThetaStableParabolic
