import ClassicalFPP.SectionFourRationalTangentComplexification
import ClassicalFPP.RationalPointDifferential
import ClassicalFPP.CompactRealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticFamilyDifferential
import Mathlib.AlgebraicGeometry.Group.Affine

/-! Differentiating the original rational matrices on the actual real
points of a smooth affine algebraic group. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ContDiff Manifold CategoryTheory.MonObj

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

private local instance realPointDifferentialRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable (G : Scheme.{0}) [G.Over (Spec (.of ℝ))]
  [GrpObj (G.asOver (Spec (.of ℝ)))] [IsAffine G] [Smooth (G ↘ Spec (.of ℝ))]

local notation "A₀" => (Γ(G, ⊤) : Type)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => points ℝ G ℝ
local notation "J" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)

local instance originalCoordinateHopf : HopfAlgebra ℝ A₀ :=
  AlgebraicGeometry.instHopfAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfGrpObjOverSchemeSpecAsOverOfIsAffine
    (R := .of ℝ) (G := G)

local instance : TopologicalSpace K := realPointsTopology G
local instance : ChartedSpace (Fin (realPointsDimension G) → ℝ) K := realPointsChartedSpace G
local instance : LieGroup J ∞ K := realPoints_lieGroup G
local instance : T2Space K := realPoints_t2Space G
local instance : Algebra A₀ ℝ := counitAlgebra ℝ A₀
local instance : LieRing (Derivation ℝ A₀ ℝ) :=
  (identityDerivationEquivLeftInvariant ℝ A₀).toAddEquiv.lieRing
local instance : LieAlgebra ℝ (Derivation ℝ A₀ ℝ) :=
  (identityDerivationEquivLeftInvariant ℝ A₀).lieAlgebra

private theorem originalCoordinate_algebraMap (r : ℝ) :
    algebraMap ℝ A₀ r =
      AlgHomPointsPresheaf.overGammaMap (.of ℝ) (G.asOver (Spec (.of ℝ))) r := by
  have h : G.isoSpec.inv ≫ (G ↘ Spec (.of ℝ)) =
      Spec.map (AlgHomPointsPresheaf.overGammaMap (.of ℝ) (G.asOver (Spec (.of ℝ)))) := by
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have he : (Spec.fullyFaithful.preimage (G.isoSpec.inv ≫ (G ↘ Spec (.of ℝ)))).unop =
      AlgHomPointsPresheaf.overGammaMap (.of ℝ) (G.asOver (Spec (.of ℝ))) := by
    apply Spec.map_injective
    exact (Spec.map_preimage_unop _).trans h
  change (Spec.fullyFaithful.preimage
    (G.isoSpec.inv ≫ (G ↘ Spec (.of ℝ)))).unop.hom r = _
  rw [he]
  rfl

/-- Evaluation at an actual original real point, with the coordinate
algebra structure of the original coordinate Hopf algebra. -/
def originalRealPointEvaluation (p : K) : A₀ →ₐ[ℝ] ℝ where
  toRingHom := (p.left.appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom).hom
  commutes' r := by
    change ((p.left.appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom).hom)
      (algebraMap ℝ A₀ r) = r
    rw [originalCoordinate_algebraMap]
    let p' : Spec (.of ℝ) ⟶ G := p.left
    let base : CommRingCat.of ℝ ⟶ CommRingCat.of ℝ :=
      CommRingCat.ofHom (algebraMap ℝ ℝ)
    have hp : p' ≫ (G ↘ Spec (.of ℝ)) = Spec.map base := Over.w p
    have hΓ : (G ↘ Spec (.of ℝ)).appTop ≫ p'.appTop = (Spec.map base).appTop := by
      rw [← Scheme.Hom.comp_appTop, hp]
    change (((Scheme.ΓSpecIso (.of ℝ)).inv ≫ (G ↘ Spec (.of ℝ)).appTop) ≫
      (p'.appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom)) r = base r
    rw [Category.assoc, ← Category.assoc (f := (G ↘ Spec (.of ℝ)).appTop), hΓ]
    rw [Scheme.ΓSpecIso_naturality]
    simp

theorem originalRealPointEvaluation_apply (p : K) (a : A₀) :
    originalRealPointEvaluation G p a = realPointsEvaluation G p a := rfl

/-- A regular function on the original real group differentiates to its
value under the original algebraic identity tangent derivation. -/
theorem originalRealPointEvaluation_hasDerivAt (curve : ℝ → K)
    (hs : ContMDiff 𝓘(ℝ, ℝ) J ∞ curve) (h₀ : curve 0 = 1) (a : A₀) :
    HasDerivAt (fun t ↦ originalRealPointEvaluation G (curve t) a)
      (realPointTangentLieEquiv G (rootCompactGenerator curve h₀) a) 0 := by
  let f : K → ℝ := fun p ↦ realPointsEvaluation G p a
  have hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f := contMDiff_realPointsEvaluation G a
  have hd : HasDerivAt (fun t ↦ f (curve t))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t ↦ f (curve t)) 0 (1 : ℝ)) 0 :=
    (((hf.comp hs).mdifferentiableAt (by simp)).differentiableAt.hasDerivAt).congr_deriv
      (by rw [mfderiv_eq_fderiv]; rfl)
  have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) J curve 0 := hs.mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt J 𝓘(ℝ, ℝ) f (1 : K) := hf.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply_of_eq (0 : ℝ) h₂ h₁ h₀ (1 : ℝ)
  have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t ↦ f (curve t)) 0 (1 : ℝ) =
      realPointTangentLieEquiv G (rootCompactGenerator curve h₀) a := by
    rw [realPointTangentLieEquiv_apply, rootCompactGenerator_eq_mfderiv]
    exact hc
  rw [he] at hd
  simpa only [f, originalRealPointEvaluation_apply] using hd

/-- The actual analytic tangent, extended to the complex coordinate
algebra and then to the original left-invariant derivation. -/
def originalRealPointComplexifiedTangent (X : GroupLieAlgebra J K) :
    AlgebraicGroupLieAlgebra ℂ A :=
  complexifiedIdentityTangent (realPointTangentLieEquiv G X)

theorem originalRealPointComplexifiedTangent_tmul (X : GroupLieAlgebra J K)
    (z : ℂ) (a : A₀) :
    tangentFunctional A (originalRealPointComplexifiedTangent G X) (z ⊗ₜ[ℝ] a) =
      z * (realPointTangentLieEquiv G X a : ℂ) := by
  rw [originalRealPointComplexifiedTangent, tangentFunctional_complexifiedIdentityTangent,
    complexifiedIdentityFunctional_tmul]

theorem originalRealPointComplexifiedTangent_injective :
    Function.Injective (originalRealPointComplexifiedTangent G) := by
  intro X Y he
  apply (realPointTangentLieEquiv G).injective
  apply Derivation.ext
  intro a
  have h := congrArg (fun Z : AlgebraicGroupLieAlgebra ℂ A ↦
    tangentFunctional A Z ((1 : ℂ) ⊗ₜ[ℝ] a)) he
  have h' : (realPointTangentLieEquiv G X a : ℂ) =
      (realPointTangentLieEquiv G Y a : ℂ) := by
    simpa only [originalRealPointComplexifiedTangent_tmul, one_mul] using h
  exact Complex.ofReal_injective h'


/-- The actual differential at the identity of every complex regular function
is its value under the complexified algebraic identity tangent. -/
theorem originalComplexPoint_mfderiv (X : GroupLieAlgebra J K) (a : A) :
    (mfderiv J 𝓘(ℝ, ℂ) (fun k ↦ complexPoint A₀ (originalRealPointEvaluation G k) a) (1 : K)) X =
      tangentFunctional A (originalRealPointComplexifiedTangent G X) a := by
  let f (b : A) (k : K) := complexPoint A₀ (originalRealPointEvaluation G k) b
  let D (g : K → ℂ) : ℂ := mfderiv J 𝓘(ℝ, ℂ) g (1 : K) X
  have hReal (b : A₀) :
      ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun k : K ↦ originalRealPointEvaluation G k b) :=
    contMDiff_realPointsEvaluation G b
  have h (b : A) : ContMDiff J 𝓘(ℝ, ℂ) ∞ (f b) :=
    contMDiff_complexPointFamily J (originalRealPointEvaluation G) hReal b
  change D (f a) = _
  induction a using TensorProduct.induction_on with
  | zero =>
    have he : f 0 = fun _ ↦ 0 := funext fun _ ↦ map_zero _
    rw [he, map_zero]
    dsimp only [D]
    rw [mfderiv_const]
    rfl
  | add x y hx hy =>
    have he : f (x + y) = f x + f y := funext fun _ ↦ map_add _ _ _
    rw [he, map_add, ← hx, ← hy]
    dsimp only [D]
    rw [mfderiv_add ((h x).mdifferentiableAt (by simp)) ((h y).mdifferentiableAt (by simp))]
    rfl
  | tmul z b =>
    let L : ℝ →L[ℝ] ℂ := z • Complex.ofRealCLM
    have he : f (z ⊗ₜ[ℝ] b) = L ∘ (fun k ↦ originalRealPointEvaluation G k b) :=
      funext fun k ↦ complexPoint_tmul (originalRealPointEvaluation G k) z b
    rw [he, originalRealPointComplexifiedTangent_tmul, realPointTangentLieEquiv_apply]
    have hL := L.hasFDerivAt.hasMFDerivAt (x := originalRealPointEvaluation G 1 b)
    dsimp only [D]
    rw [mfderiv_comp (1 : K) hL.mdifferentiableAt ((hReal b).mdifferentiableAt (by simp)),
      hL.mfderiv]
    rfl


/-- The real-point differential of a rational representation is the
algebraic compact action of the complexified identity tangent. -/
theorem originalSmoothLocallyFiniteDifferential_eq_coaction
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hκ : ∀ k, (κ k).ofConv = complexPoint A₀ (originalRealPointEvaluation G k))
    (c : TauCeti.Comodule ℂ A V)
    (hπ : IsSmoothLocallyFinite (I := J) ((pointRepresentation c).comp κ))
    (X : GroupLieAlgebra J K) (v : V) :
    smoothLocallyFiniteDifferential hπ X v =
      LinearMap.tensorComponent (tangentFunctional A (originalRealPointComplexifiedTangent G X))
        (c.coact v) := by
  have hsm (a : A) : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun k ↦ (κ k).ofConv a) := by
    simp only [hκ]
    exact contMDiff_complexPointFamily J (originalRealPointEvaluation G)
      (contMDiff_realPointsEvaluation G) a
  apply smoothLocallyFiniteDifferential_eq_tensorComponent J κ hsm X _ _ c hπ v
  intro a
  have he : (fun k ↦ (κ k).ofConv a) =
      (fun k ↦ complexPoint A₀ (originalRealPointEvaluation G k) a) :=
    funext fun k ↦ DFunLike.congr_fun (hκ k) a
  exact (congrArg (fun f : K → ℂ ↦ (mfderiv J 𝓘(ℝ, ℂ) f (1 : K) X : ℂ)) he).trans
    (originalComplexPoint_mfderiv G X a)

/-- Every complex regular function differentiates to the constructed
original algebraic compact tangent, without a derivative hypothesis. -/
theorem originalComplexPoint_hasDerivAt (curve : ℝ → K)
    (hs : ContMDiff 𝓘(ℝ, ℝ) J ∞ curve) (h₀ : curve 0 = 1) (x : A) :
    HasDerivAt (fun t ↦ complexPoint A₀ (originalRealPointEvaluation G (curve t)) x)
      (tangentFunctional A
        (originalRealPointComplexifiedTangent G (rootCompactGenerator curve h₀)) x) 0 :=
  hasDerivAt_complexPoint_of_realTangent
    (realPointTangentLieEquiv G (rootCompactGenerator curve h₀))
    (fun t ↦ originalRealPointEvaluation G (curve t))
    (originalRealPointEvaluation_hasDerivAt G curve hs h₀) x

/-- The actual derivative of every original rational defining matrix
is exactly its original comodule tangent action. -/
theorem rationalDefiningPointMatrix_originalRealPoint_hasDerivAt
    {I : Type*} [Fintype I] [DecidableEq I]
    (E : RationalRepresentation A₀ (I → ℂ)) (curve : ℝ → K)
    (hs : ContMDiff 𝓘(ℝ, ℝ) J ∞ curve) (h₀ : curve 0 = 1) (i j : I) :
    HasDerivAt (fun t ↦ rationalDefiningPointMatrix E
      (toConv (complexPoint A₀ (originalRealPointEvaluation G (curve t)))) i j)
      (rationalDefiningDifferentialMatrix E
        (originalRealPointComplexifiedTangent G (rootCompactGenerator curve h₀)) i j) 0 :=
  rationalDefiningPointMatrix_hasDerivAt E
    (realPointTangentLieEquiv G (rootCompactGenerator curve h₀))
    (fun t ↦ originalRealPointEvaluation G (curve t))
    (originalRealPointEvaluation_hasDerivAt G curve hs h₀) i j

end ClassicalFPP.SectionFour


namespace ClassicalFPP.CompactRealPoints

open ClassicalFPP.SectionFour

variable (A₀ : Type) [CommRing A₀] [HopfAlgebra ℝ A₀]

local notation "X" => Spec (CommRingCat.of A₀)
local notation "K" => points ℝ X ℝ
local notation "J" => 𝓘(ℝ, Fin (realPointsDimension X) → ℝ)
local notation "A" => ℂ ⊗[ℝ] A₀

variable [hSmooth : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ A₀)))]

private local instance : Smooth (X ↘ Spec (.of ℝ)) := hSmooth
private local instance : TopologicalSpace K := realPointsTopology X
private local instance : ChartedSpace (Fin (realPointsDimension X) → ℝ) K := realPointsChartedSpace X

private local instance : HopfAlgebra ℝ (Γ(X, ⊤) : Type) :=
  AlgebraicGeometry.instHopfAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopOfGrpObjOverSchemeSpecAsOverOfIsAffine
    (R := .of ℝ) (G := X)

private local instance pointModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance pointScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V


private def coordinateToGlobalSections : A₀ →ₐ[ℝ] Γ(X, ⊤) where
  toRingHom := (Scheme.ΓSpecIso (CommRingCat.of A₀)).inv.hom
  commutes' r := by
    rw [originalCoordinate_algebraMap X r]
    change ((CommRingCat.ofHom (algebraMap ℝ A₀)) ≫ (Scheme.ΓSpecIso (.of A₀)).inv).hom r =
      ((Scheme.ΓSpecIso (.of ℝ)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap ℝ A₀))).appTop).hom r
    exact congrArg (fun f : CommRingCat.of ℝ ⟶ Γ(X, ⊤) ↦ f.hom r)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℝ A₀)))

private abbrev complexCoordinateToGlobalSections : A →ₐ[ℂ] ℂ ⊗[ℝ] Γ(X, ⊤) :=
  Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (coordinateToGlobalSections A₀)

include hSmooth in
private theorem pointHom_globalSections (k : K) :
    (pointHom A₀ k).ofConv =
      (complexPoint Γ(X, ⊤) (originalRealPointEvaluation X k)).comp
        (complexCoordinateToGlobalSections A₀) := by
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext
  intro a
  change (complexPoint A₀ ((Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)).symm k).ofConv)
    ((1 : ℂ) ⊗ₜ[ℝ] a) = complexPoint Γ(X, ⊤) (originalRealPointEvaluation X k)
      ((1 : ℂ) ⊗ₜ[ℝ] coordinateToGlobalSections A₀ a)
  rw [complexPoint_tmul, complexPoint_tmul, one_mul, one_mul]
  exact congrArg (fun r : ℝ ↦ (r : ℂ)) (spec_coordinate_eq_evaluation A₀ k a)

/-- The differential of regular evaluation on the complexified coordinate algebra
of the original real spectrum points. -/
def pointHomTangentFunctional (Y : GroupLieAlgebra J K) : A →ₗ[ℂ] ℂ :=
  (tangentFunctional (ℂ ⊗[ℝ] Γ(X, ⊤)) (originalRealPointComplexifiedTangent X Y)).comp
    (complexCoordinateToGlobalSections A₀).toLinearMap

include hSmooth in
theorem pointHom_mfderiv (Y : GroupLieAlgebra J K) (a : A) :
    (mfderiv J 𝓘(ℝ, ℂ) (fun k ↦ (pointHom A₀ k).ofConv a) (1 : K)) Y =
      pointHomTangentFunctional A₀ Y a := by
  have hfun : (fun k ↦ (pointHom A₀ k).ofConv a) =
      (fun k ↦ complexPoint Γ(X, ⊤) (originalRealPointEvaluation X k)
        (complexCoordinateToGlobalSections A₀ a)) :=
    funext fun k ↦ DFunLike.congr_fun (pointHom_globalSections A₀ k) a
  exact (congrArg (fun f : K → ℂ ↦ (mfderiv J 𝓘(ℝ, ℂ) f (1 : K) Y : ℂ)) hfun).trans
    (originalComplexPoint_mfderiv X Y (complexCoordinateToGlobalSections A₀ a))


private local instance : Algebra A ℂ := counitAlgebra ℂ A

/-- The real-point tangent, considered as an algebraic tangent for the
original complexified coordinate Hopf algebra. -/
def pointHomAlgebraicTangent (Y : GroupLieAlgebra J K) :
    AlgebraicGroupLieAlgebra ℂ A :=
  identityDerivationEquivLeftInvariant ℂ A
    (Derivation.mk' (pointHomTangentFunctional A₀ Y) (by
      intro a b
      let f (u : A) (k : K) := (pointHom A₀ k).ofConv u
      have h (u : A) := (contMDiff_evaluation A₀ u).mdifferentiableAt (x := (1 : K)) (by simp)
      have hmul : f (a * b) = f a * f b := funext fun k ↦ map_mul (pointHom A₀ k).ofConv a b
      have h₁ (u : A) : f u 1 = Coalgebra.counit (R := ℂ) u := by
        change (pointHom A₀ 1).ofConv u = _
        rw [map_one]
        rfl
      change pointHomTangentFunctional A₀ Y (a * b) = (Coalgebra.counit (R := ℂ) a : ℂ) *
        pointHomTangentFunctional A₀ Y b + (Coalgebra.counit (R := ℂ) b : ℂ) * pointHomTangentFunctional A₀ Y a
      have hd (u : A) : pointHomTangentFunctional A₀ Y u = mvfderiv J (f u) (1 : K) Y :=
        (pointHom_mfderiv A₀ Y u).symm
      rw [hd, hd, hd, ← h₁ a, ← h₁ b, hmul]
      unfold mvfderiv
      rw [((h a).hasMFDerivAt.mul (h b).hasMFDerivAt).mfderiv]
      rfl))

theorem pointHomAlgebraicTangent_functional (Y : GroupLieAlgebra J K) :
    tangentFunctional A (pointHomAlgebraicTangent A₀ Y) = pointHomTangentFunctional A₀ Y :=
  congrArg (fun δ : Derivation ℂ A ℂ ↦ δ.toLinearMap)
    ((identityDerivationEquivLeftInvariant ℂ A).symm_apply_apply _)

/-- In real coordinates the functional on a pure tensor is the complex scalar
multiple of the real identity derivation. -/
theorem pointHomTangentFunctional_tmul (Y : GroupLieAlgebra J K) (z : ℂ) (a : A₀) :
    pointHomTangentFunctional A₀ Y (z ⊗ₜ[ℝ] a) =
      z * (realPointTangentLieEquiv X Y (coordinateToGlobalSections A₀ a) : ℂ) :=
  originalRealPointComplexifiedTangent_tmul X Y z (coordinateToGlobalSections A₀ a)

/-- Complexification of the evaluation differential retains the entire
real tangent at the identity. -/
theorem pointHomAlgebraicTangent_injective :
    Function.Injective (pointHomAlgebraicTangent A₀) := by
  let _ : Algebra ℝ (Γ(X, ⊤) : Type) :=
    AlgHomPointsPresheaf.gammaAlgebra (.of ℝ) ((X).asOver (Spec (.of ℝ)))
  let _ : Algebra (Γ(X, ⊤) : Type) ℝ := (pointAlgHom X (1 : K)).toRingHom.toAlgebra
  intro Y Z hYZ
  apply (realPointTangentDerivationEquiv X).injective
  apply Derivation.ext
  intro f
  obtain ⟨a, rfl⟩ : ∃ a : A₀, coordinateToGlobalSections A₀ a = f :=
    (Scheme.ΓSpecIso (.of A₀)).commRingCatIsoToRingEquiv.symm.surjective f
  have h := congrArg (fun W ↦ tangentFunctional A W ((1 : ℂ) ⊗ₜ[ℝ] a)) hYZ
  rw [pointHomAlgebraicTangent_functional, pointHomAlgebraicTangent_functional,
    pointHomTangentFunctional_tmul, pointHomTangentFunctional_tmul, one_mul, one_mul] at h
  simpa only [realPointTangentDerivationEquiv_apply, realPointTangentLieEquiv_apply] using
    Complex.ofReal_injective h


/-- Every real derivation at the original counit is the identity differential
of an actual real-point tangent, evaluated on the real regular functions. -/
theorem exists_pointHomTangent_of_realDerivation
    (d : letI := counitAlgebra ℝ A₀; Derivation ℝ A₀ ℝ) :
    ∃ Y : GroupLieAlgebra J K, ∀ a : A₀,
      pointHomTangentFunctional A₀ Y ((1 : ℂ) ⊗ₜ[ℝ] a) = (d a : ℂ) := by
  let _ : Algebra A₀ ℝ := counitAlgebra ℝ A₀
  let _ : Algebra ℝ (Γ(X, ⊤) : Type) :=
    AlgHomPointsPresheaf.gammaAlgebra (.of ℝ) ((X).asOver (Spec (.of ℝ)))
  let _ : Algebra (Γ(X, ⊤) : Type) ℝ := (pointAlgHom X (1 : K)).toRingHom.toAlgebra
  let e₀ := (Scheme.ΓSpecIso (.of A₀)).commRingCatIsoToRingEquiv
  let e : (Γ(X, ⊤) : Type) →ₐ[ℝ] A₀ :=
    { toRingHom := e₀.toRingHom
      commutes' := fun r ↦ by
        have h := congrArg (fun f : CommRingCat.of ℝ ⟶ Γ(X, ⊤) ↦ f.hom r)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℝ A₀)))
        change e₀.symm (algebraMap ℝ A₀ r) = algebraMap ℝ (Γ(X, ⊤) : Type) r at h
        exact (congrArg e₀ h).symm.trans (e₀.apply_symm_apply _) }
  have he (a : A₀) : e (coordinateToGlobalSections A₀ a) = a :=
    e₀.apply_symm_apply a
  have hε (a : Γ(X, ⊤)) : Coalgebra.counit (R := ℝ) (e a) = algebraMap (Γ(X, ⊤) : Type) ℝ a := by
    have h := spec_coordinate_eq_evaluation A₀ (1 : K) (e a)
    rw [map_one] at h
    change Coalgebra.counit (R := ℝ) (e a) =
      realPointsEvaluation X (1 : K) (e₀.symm (e₀ a)) at h
    rw [e₀.symm_apply_apply] at h
    exact h
  let d' : Derivation ℝ (Γ(X, ⊤) : Type) ℝ :=
    Derivation.mk' (d.toLinearMap.comp e.toLinearMap) (by
      intro a b
      change d (e (a * b)) = algebraMap (Γ(X, ⊤) : Type) ℝ a * d (e b) +
        algebraMap (Γ(X, ⊤) : Type) ℝ b * d (e a)
      rw [map_mul, ← hε, ← hε]
      exact d.leibniz (e a) (e b))
  obtain ⟨Y, hY⟩ := (realPointTangentDerivationEquiv X).surjective d'
  refine ⟨Y, fun a ↦ ?_⟩
  rw [pointHomTangentFunctional_tmul, one_mul]
  apply congrArg Complex.ofReal
  rw [realPointTangentLieEquiv_apply, ← realPointTangentDerivationEquiv_apply, hY]
  change d (e (coordinateToGlobalSections A₀ a)) = d a
  rw [he]

/-- Differentiation of a rational coaction restricted to the original real points,
expressed directly in the coordinate algebra of the affine group. -/
theorem smoothLocallyFiniteDifferential_pointHom
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ A V) (Y : GroupLieAlgebra J K) (v : V) :
    smoothLocallyFiniteDifferential (isSmoothLocallyFinite A₀ c) Y v =
      LinearMap.tensorComponent (pointHomTangentFunctional A₀ Y) (c.coact v) :=
  smoothLocallyFiniteDifferential_eq_tensorComponent J (pointHom A₀) (contMDiff_evaluation A₀) Y _
    (pointHom_mfderiv A₀ Y) c (isSmoothLocallyFinite A₀ c) v

end ClassicalFPP.CompactRealPoints
