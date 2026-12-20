import ClassicalFPP.SectionFourTrivialPlaneFineSpectator
import ClassicalFPP.SectionFourTrivialPlaneCartanReflection
import ClassicalFPP.SectionFourTrivialPlaneLowestNormalization
import ClassicalFPP.SectionFourTrivialAllPointMorphisms
import ClassicalFPP.SectionFourTrivialPrescribedWallPointLift
import ClassicalFPP.SectionFourTrivialPrescribedWallEvaluationCovariance
import ClassicalFPP.SectionFourTrivialPrescribedPlaneEvaluations
import ClassicalFPP.SectionFourTrivialPrescribedWallBlocks
import ClassicalFPP.SectionFourTrivialWallCompactPoints
import ClassicalFPP.SectionFourTrivialPlanePointCovariance
import ClassicalFPP.SectionFourTrivialPlaneTensorTransition
import ClassicalFPP.SectionFourTrivialPlaneDifferentiatedContraction
import ClassicalFPP.SectionFourTrivialCompactTensorContraction
import ClassicalFPP.SectionFourTrivialPlaneOrthogonalRaised
import ClassicalFPP.SectionFourTrivialWallCompactTangent
import ClassicalFPP.SectionFourTrivialPlaneFrobeniusCoordinates
import ClassicalFPP.SectionFourTrivialPrescribedPlaneFinePoints
import ClassicalFPP.SectionFourLemma47CompactPointProductEquiv

noncomputable section

set_option quotPrecheck false

open CategoryTheory LieAlgebra LieModule Matrix Representation WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionFour

open RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

def planePointLinearEquiv {G U : Type*} [Monoid G] [AddCommGroup U] [Module ℂ U]
    (π : Representation ℂ G U) (g : G) (hg : g * g = 1) : U ≃ₗ[ℂ] U := by
  have h : (π g).comp (π g) = LinearMap.id := by
    apply LinearMap.ext
    intro u
    change π g (π g u) = u
    rw [← Module.End.mul_apply, ← map_mul, hg, map_one, Module.End.one_apply]
  exact LinearEquiv.ofLinearMap (π g) (π g) h h

private theorem lineSign_value (x : rootsOfUnity 2 ℂ) :
    x.val.val = 1 ∨ x.val.val = -1 := by
  have h := (mem_rootsOfUnity' 2 x.val).mp x.property
  exact sq_eq_one_iff.mp h

def rootsOfUnitySignCharacter {G : Type*} [Group G]
    (μ : ℂ) (hμ : μ^2 = 1) (χ : G →* rootsOfUnity 2 ℂ) : G →* ℂ where
  toFun g := if (χ g).val.val = 1 then 1 else μ
  map_one' := by simp
  map_mul' g h := by
    change (if (χ (g*h)).val.val = 1 then 1 else μ) = _
    rw [map_mul]
    change (if (χ g).val.val * (χ h).val.val = 1 then 1 else μ) = _
    rcases lineSign_value (χ g) with hg | hg <;> rcases lineSign_value (χ h) with hh | hh <;>
      simp [hg,hh,← pow_two,hμ]

def planeScalarTwist {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (χ : G →* ℂ) (ρ : Representation ℂ G V) : Representation ℂ G V where
  toFun g := χ g • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp only [map_mul,LinearMap.smul_apply,Module.End.mul_apply,map_smul,smul_smul]
    rw [mul_comm (χ g) (χ h)]

theorem compactRestriction_eq_of_surjective
    {A B C : Type} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
    [CommRing C] [Bialgebra ℂ C] (a : A →ₐc[ℂ] B) (ha : Function.Surjective a)
    {b₀ b₁ : B →ₐc[ℂ] C} (h : b₀.comp a = b₁.comp a) : b₀ = b₁ := by
  apply BialgHom.ext
  intro z
  obtain ⟨x,rfl⟩ := ha z
  exact DFunLike.congr_fun h x

variable {n m R j b : ℕ}
local notation "r" => n + 1
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "WallCoordinate" grade => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate grade
local notation "signedWeight" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Ax" => Fin r ⊕ Fin r

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

set_option hygiene false

local notation "fineSplit" => lemma47SplitAxis I e d
local notation "MovingAxes" => S.map (plateauTrivialLineAxis e)

local notation "wallSplit" => s.descendingWall i
local notation:max "ρ" c:arg => pointRepresentation c
local notation:max "V" Z:arg side:arg => prescribedWallRelativeStandardModule e d hd he S s href Z i side t v
local notation:max "ev" Z:arg side:arg => prescribedWallRelativeEvaluation e d hd he S s href Z i side t v

local notation "planeFrame" => prescribedPlaneLineFrame e p q
local notation "ε" => prescribedPlaneLineSign e p sgn
local notation "planeAxis" k => exchangeSignedAxes ε (Sum.inl (planeFrame (Sum.inl k)))
local notation "Jp" => (Sum.inl p : J)
local notation "Jq" => (Sum.inr (Sum.inr q) : J)
local notation "hpq" => (Sum.inl_ne_inr : Jp ≠ Jq)
local notation "blockMap" => ComplementaryRootSignature.exchangeBlockMap Jp Jq hpq
local notation "lab" => (blockMap ∘ lemma47ProductBlockLabel (n := n) e)
local notation "act" => some (⟨Jp,hpq⟩ : {z : J // z ≠ Jq})
local notation "K" => WithConv ((WallCoordinate wallSplit) →ₐ[ℂ] ℂ)

local notation "K₀" => WithConv ((WallCoordinate fineSplit) →ₐ[ℂ] ℂ)
local notation "O" => planeOrthogonalMatrixGroup
local notation "A₃" => compactSymplecticCoordinateAlgebra 3
local notation "P₃" => lemma47NativePointOfMatrixHom 3
local notation "O₂" => WithConv (planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
local notation "σ₀" =>
  (show K₀ →* K from BialgHom.mapDomain (prescribedWallOriginalCompactRestriction e d hd he S s href Z i false))
local notation "π" => ρ (V Z false).coaction
local notation "π'" => ρ (V Z true).coaction
local notation:max "j₀" hc:arg => (lemma47PlaneLineWallLie planeFrame ε wallSplit hc)
local notation "G₀" => Matrix.GeneralLinearGroup (Fin 3) ℂ
local notation "Hₛ" => ∀ a : {a : Option {j : J // j ≠ Jq} // a ≠ act},
  Matrix.GeneralLinearGroup {j : Fin r // lab j = a.val} ℂ

local notation "S₃" k => Sym[ℂ]^k (Fin 3 → ℂ)
local notation "baseCoaction" k => symmetricPowerComodule (centralNativeCompactDefining 3)
  (compactCoordinateAlgebraicPointsSeparate 3) k
local notation "baseAction" k => (originalCompactMatrixAction 3 (baseCoaction k)).comp compactLie.incl

set_option hygiene true

theorem planeNativePoint_neg_apply
    {M : Type} [AddCommGroup M] [Module ℂ M] (c : RationalRepresentation A₃ M)
    (eigenvalue : ℂ) (h : ∀ a, atPoint (P₃ (-(1 : G₀))).ofConv c a = eigenvalue • a)
    (s : G₀) (a : M) :
    atPoint (P₃ (-s)).ofConv c a = eigenvalue • atPoint (P₃ s).ofConv c a := by
  rw [← neg_one_mul, map_mul, atPoint_convMul, h]

theorem planeOrthogonalPoint_one_matrix :
    planeOrthogonalGenericMatrix.map (1 : O₂).ofConv = 1 :=
  Matrix.ext fun i j ↦ planeOrthogonalGenericMatrix_counit i j

theorem planeNativeFineMatrix_one :
    planeNativeFineMatrix (1 : O₂) 1 = 1 := by
  unfold planeNativeFineMatrix
  rw [planeOrthogonalPoint_one_matrix, Matrix.mul_one, planeIsotropicChange_mul_inverse,
    Matrix.diagonal_one, Matrix.fromBlocks_one]
  exact map_one (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv)

theorem plane_primitive_of_equiv
    {L U H : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup U] [Module ℂ U] [LieRingModule L U] [LieModule ℂ L U]
    [AddCommGroup H] [Module ℂ H] [LieRingModule L H] [LieModule ℂ L H]
    {h e f : L} (triple : IsSl2Triple h e f) (E : U ≃ₗ[ℂ] H)
    (hE : ∀ (X : L) (z : U), E ⁅X,z⁆ = ⁅X,E z⁆)
    (v : H) {a : ℂ} (hv : triple.HasPrimitiveVectorWith v a) :
    triple.HasPrimitiveVectorWith (E.symm v) a := by
  have hImage := E.apply_symm_apply v
  constructor
  · intro hz
    exact hv.ne_zero (hImage.symm.trans ((congrArg E hz).trans (map_zero E)))
  · apply E.injective
    calc
      _ = ⁅h,E (E.symm v)⁆ := hE h _
      _ = ⁅h,v⁆ := congrArg (fun z : H ↦ ⁅h,z⁆) hImage
      _ = a • v := hv.lie_h
      _ = a • E (E.symm v) := congrArg (a • ·) hImage.symm
      _ = _ := (map_smul E _ _).symm
  · apply E.injective
    calc
      _ = ⁅e,E (E.symm v)⁆ := hE e _
      _ = ⁅e,v⁆ := congrArg (fun z : H ↦ ⁅e,z⁆) hImage
      _ = 0 := hv.lie_e
      _ = _ := (map_zero E).symm

theorem planeTarget_irreducible_of_primitive
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [LieRingModule compactLie U] [LieModule ℂ compactLie U]
    (k : ℕ) (hk : k ≠ 0) (u : U)
    (hu : compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ))) :
    LieModule.IsIrreducible ℂ compactLie (targetSubmodule (k : ℂ) u) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hu.ne_zero
  exact targetSubmodule_irreducible φ k hk u hu (hφ.symm ▸ one_ne_zero)

theorem plane_representation_apply_of_eq_one
    {G U : Type} [Monoid G] [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ G U) (g : G) (h : g = 1) (u : U) : σ g u = u :=
  (congrArg (fun a : G ↦ σ a u) h).trans
    ((congrArg (fun a : Module.End ℂ U ↦ a u) σ.map_one).trans (Module.End.one_apply u))

end ClassicalFPP.SectionFour
