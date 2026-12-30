import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberTensorMap
import AlgebraicFPP.Symplectic.ChamberComplementCartan

/-! The differential of the residual positive compact factor acts trivially after restriction. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem tensorDifferential_zero_of_colinear
    {B U V W : Type} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (cU : TauCeti.Comodule ℂ B U) (D : AlgebraicGroupLieAlgebra ℂ B)
    (A : Module.End ℂ U) (f : (U ⊗[ℂ] V) →ₗ[ℂ] W)
    (hf : letI := cU
          letI : TauCeti.Comodule ℂ B V := TauCeti.Comodule.trivial
          let d : TauCeti.Comodule ℂ B W := TauCeti.Comodule.trivial
          f.rTensor B ∘ₗ (TauCeti.Comodule.tensor ℂ B U V).coact = d.coact ∘ₗ f)
    (hA : ∀ u, letI := cU; lieAction U D u = A u) (w : U ⊗[ℂ] V) :
    f (TensorProduct.map A LinearMap.id w) = 0 := by
  letI := cU
  letI : TauCeti.Comodule ℂ B V := TauCeti.Comodule.trivial
  letI : TauCeti.Comodule ℂ B (U ⊗[ℂ] V) := TauCeti.Comodule.tensor ℂ B U V
  letI : TauCeti.Comodule ℂ B W := TauCeti.Comodule.trivial
  let F : TauCeti.Comodule.Hom ℂ B (U ⊗[ℂ] V) W := ⟨f, hf⟩
  have htensor (z : U ⊗[ℂ] V) :
      lieAction (U ⊗[ℂ] V) D z = TensorProduct.map A LinearMap.id z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v =>
      have h : lieAction (U ⊗[ℂ] V) D (u ⊗ₜ[ℂ] v) =
          lieAction U D u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] lieAction V D v :=
        differential_tensor (B := B) D u v
      rw [hA, hTrivialRationalDifferential, TensorProduct.tmul_zero, add_zero] at h
      exact h
  have hn := differential_natural D F w
  change lieAction W D (f w) = f (lieAction (U ⊗[ℂ] V) D w) at hn
  rw [hTrivialRationalDifferential] at hn
  exact (congrArg f (htensor w)).symm.trans hn.symm

variable {s m : ℕ}
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Ray" => Set.Ici (0 : ℝ)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {lam : Weight s}

private local instance chamberLocalTensorGroup (degrees : Weight s) :
    AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "regPrm" => quaternionicResidualRegularParameters s
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates s m regPrm
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m regPrm).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m regPrm


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

variable (F : QuaternionicDeformationParameters s m lam) (t : Set.Ici (0 : ℝ))
local notation "chamberFamily" => quaternionicChamberStandardFamily s m lam F.exponentsAt

variable (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
    (detectingNegative : CompactType (quaternionicCompactCoordinateAlgebra s))
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hprod : SectionFour.IsRationalProductCompactType detectingPositive detectingNegative τ)

variable
    (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Set.Ici (0 : ℝ)) (a : QuaternionicOrdinaryChamber s) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V),
        letI := c
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).coaction
        ∀ (f g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).V),
          (∀ z, quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (f z) =
            quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (g z)) → f = g)


theorem hChamberTensorResidualLine (a : QuaternionicOrdinaryChamber s) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V)
      (j : Fin m) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
      chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f
        (TensorProduct.map (quaternionicCompactMatrixAction (s + m) detectingPositive.action
          (minusculeLineLieHom (j.natAdd s) X)) LinearMap.id w) = 0 := by
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  intro f j X w
  let B := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
  let U := (Fin detectingPositive.dim → ℂ)
  let V := (Fin detectingNegative.dim → ℂ)
  let W := (⨂[ℂ] k : Fin s, Sym[ℂ]^(lam k) (ℂ × ℂ))
  let l := quaternionicCompactLineRestriction (s + m) (j.natAdd s)
  let c₁ := corestrictRationalComodule l.toCoalgHom detectingPositive.action
  let c₂ : TauCeti.Comodule ℂ B V := TauCeti.Comodule.trivial
  letI := c₁
  letI := c₂
  let c : TauCeti.Comodule ℂ B (U ⊗[ℂ] V) := TauCeti.Comodule.tensor ℂ B U V
  let d : TauCeti.Comodule ℂ B W := TauCeti.Comodule.trivial
  let Φ₀ := chamberTensorFrobeniusMap F t detectingPositive detectingNegative τ hprod hChamberEvaluationInjective a f
  have hidentity (k : ℕ) : symmetricPowerLinearMap
      (symplecticLinePairAction (1 : Matrix.symplecticGroup (Fin 1) ℂ).val) k =
        LinearMap.id := by
    ext z
    calc
      _ = atPoint (quaternionicCompactComplexEval 1 1) (quaternionicCompactLineSymmetric k) z :=
        (LinearMap.congr_fun (quaternionicCompactLineSymmetric_atPoint k 1) z).symm
      _ = quaternionicCompactSymplecticRepresentation 1 (quaternionicCompactLineSymmetric k) 1 z :=
        (quaternionicCompactSymplecticRepresentation_apply 1 _ 1 z).symm
      _ = z := by rw [map_one, Module.End.one_apply]
  have hsource (g : Matrix.symplecticGroup (Fin 1) ℂ) (z : U ⊗[ℂ] V) :
      atPoint (quaternionicCompactComplexEval 1 g) c z =
        TensorProduct.map
          (quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action
            (symplecticLineInclusion (Fin (s + m)) ℂ (j.natAdd s) g)) LinearMap.id z := by
    have he : atPoint (quaternionicCompactComplexEval 1 g) c =
        TensorProduct.map
          (quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action
            (symplecticLineInclusion (Fin (s + m)) ℂ (j.natAdd s) g)) LinearMap.id := by
      apply TensorProduct.ext'
      intro u v
      rw [atPoint_tensor, hTrivialRationalPoint]
      have h := SectionFour.pairCoordinate_corestrict_atPoint l detectingPositive.action
        (quaternionicCompactComplexEval 1 g) u
      rw [quaternionicCompactLineRestriction_toAlgHom, quaternionicCompactLineCoordinate_point,
        quaternionicCompactSymplecticPointHom_eval] at h
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply,
        quaternionicCompactSymplecticRepresentation_apply] using congrArg (fun z ↦ z ⊗ₜ[ℂ] v) h
    exact LinearMap.congr_fun he z
  have hcol : Φ₀.rTensor B ∘ₗ c.coact = d.coact ∘ₗ Φ₀ := by
    apply colinear_of_algebraicPoints (quaternionicCompactAlgebraicPointsSeparate 1)
      (c := c) (d := d) Φ₀
    intro p z
    let g := quaternionicCompactSymplecticPointEquiv 1 (WithConv.toConv p)
    have hp : quaternionicCompactComplexEval 1 g = p := by
      have he := (quaternionicCompactSymplecticPointEquiv 1).symm_apply_apply (WithConv.toConv p)
      rw [quaternionicCompactSymplecticPointEquiv_symm] at he
      exact congrArg WithConv.ofConv he
    rw [← hp, hsource, hTrivialRationalPoint]
    have h := quaternionicResidualOrdinaryUntwistedTensorMap_product s m
      detectingPositive detectingNegative τ hprod lam
      (hOriginalChamberFrobeniusAll F t hChamberEvaluationInjective τ a f).choose
      (1, symplecticLineInclusion (Fin m) ℂ j g) z
    change Φ₀ (TensorProduct.map
      (quaternionicCompactSymplecticRepresentation (s + m) detectingPositive.action
        (quaternionicOrdinaryCompactPositiveHom s m ℂ
          (1, symplecticLineInclusion (Fin m) ℂ j g)))
      (quaternionicCompactSymplecticRepresentation s detectingNegative.action
        (symplecticLineProduct (Fin s) ℂ 1)) z) = _ at h
    simpa only [hOrdinaryPositiveResidualLine, map_one, Module.End.one_eq_id,
      Pi.one_apply, hidentity, PiTensorProduct.map_id, LinearMap.id_apply] using h
  let D := quaternionicCompactLineTangentHom X
  have hpositive (u : U) :
      (letI := c₁; lieAction U D u) =
        quaternionicCompactMatrixAction (s + m) detectingPositive.action
          (minusculeLineLieHom (j.natAdd s) X) u := by
    have ht : coordinateTangentMap l D =
        (quaternionicCompactDefiningLieEquiv (s + m)).symm
          (minusculeLineLieHom (j.natAdd s) X) := by
      apply (quaternionicCompactDefiningLieEquiv (s + m)).injective
      exact (quaternionicCompactLineRestriction_tangent (s + m) (j.natAdd s) X).trans
        ((quaternionicCompactDefiningLieEquiv (s + m)).apply_symm_apply _).symm
    change LinearMap.tensorComponent (tangentFunctional B D)
      (TensorProduct.map LinearMap.id l.toCoalgHom.toLinearMap
        (detectingPositive.action.coact u)) = _
    rw [LinearMap.tensorComponent_map]
    change LinearMap.tensorComponent
      ((tangentFunctional B D).comp l.toCoalgHom.toLinearMap)
        (detectingPositive.action.coact u) = _
    rw [← coordinateTangentMap_functional, ht]
    rfl
  exact tensorDifferential_zero_of_colinear c₁ D
    (quaternionicCompactMatrixAction (s + m) detectingPositive.action
      (minusculeLineLieHom (j.natAdd s) X)) Φ₀ hcol hpositive w

end ClassicalFPP.SectionFive.Chamber
