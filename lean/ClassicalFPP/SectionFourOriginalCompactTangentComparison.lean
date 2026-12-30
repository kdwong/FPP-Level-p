import AlgebraicFPP.Symplectic.SplitPair
import ClassicalFPP.SectionFourRealPointDifferential
import ClassicalFPP.SectionFourOriginalCompactRealPoints
import ClassicalFPP.SectionFourOriginalCartanPair

/-! The analytic compact tangent in the original symplectic Cartan pair. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Matrix
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.CompactRealPoints ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Manifold ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFour

variable (n : ℕ)

local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "X" => Spec (CommRingCat.of A₀)
local notation "K" => points ℝ X ℝ
local notation "J" => 𝓘(ℝ, Fin (realPointsDimension X) → ℝ)
local notation "P₀" => originalSymplecticCartanPair n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "D" => pointHomAlgebraicTangent A₀
local notation "sk" => GroupLieAlgebra J K
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "spC" => LieAlgebra.Symplectic.sp (Fin n) ℂ

private local instance : LieAlgebra.IsKilling ℝ spR := isKilling_sp

private local instance compactSmooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ A₀))) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))

private local instance : Smooth (X ↘ Spec (.of ℝ)) := compactSmooth n
private local instance : TopologicalSpace K := realPointsTopology X
private local instance : ChartedSpace (Fin (realPointsDimension X) → ℝ) K := realPointsChartedSpace X

private local instance pointModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance pointScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

private abbrev compactTangentMatrix (Y : sk) : spC :=
  compactDefiningSymplecticLieHom n (D Y)

private theorem compactTangentMatrix_entry (Y : sk) (i j : Fin n ⊕ Fin n) :
    (compactTangentMatrix n Y).val i j =
      pointHomTangentFunctional A₀ Y (compactComplexDefiningMatrix n i j) := by
  change compactDefiningMatrixLieHom n (D Y) i j = _
  rw [compactDefiningMatrixLieHom_apply, rationalDefiningDifferentialMatrix,
    compactSymplecticDefiningRepresentation_coefficients,
    pointHomAlgebraicTangent_functional]

private theorem compactTangentMatrix_entry_real (Y : sk) (i j : Fin n ⊕ Fin n) :
    (((compactTangentMatrix n Y).val i j).re : ℂ) = (compactTangentMatrix n Y).val i j := by
  rw [compactTangentMatrix_entry]
  change ((pointHomTangentFunctional A₀ Y ((1 : ℂ) ⊗ₜ[ℝ]
    compactSymplecticGenericMatrix n i j)).re : ℂ) =
      pointHomTangentFunctional A₀ Y ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix n i j)
  rw [pointHomTangentFunctional_tmul, one_mul, Complex.ofReal_re]

/-- The original real symplectic tangent of the compact real-point group. -/
def originalCompactRealTangent : sk →ₗ[ℝ] spR where
  toFun Y := symplecticComplexPart Complex.reLm (compactTangentMatrix n Y)
  map_add' Y Z := by
    apply Subtype.ext
    ext i j
    change ((compactTangentMatrix n (Y + Z)).val i j).re =
      ((compactTangentMatrix n Y).val i j).re + ((compactTangentMatrix n Z).val i j).re
    let L := mvfderiv J (fun k ↦ (pointHom A₀ k).ofConv (compactComplexDefiningMatrix n i j)) (1 : K)
    have h (W : sk) : (compactTangentMatrix n W).val i j = L W :=
      (compactTangentMatrix_entry n W i j).trans (pointHom_mfderiv A₀ W _).symm
    rw [h (Y + Z), h Y, h Z, map_add, Complex.add_re]
  map_smul' t Y := by
    apply Subtype.ext
    ext i j
    change ((compactTangentMatrix n (t • Y)).val i j).re = t * ((compactTangentMatrix n Y).val i j).re
    let L := mvfderiv J (fun k ↦ (pointHom A₀ k).ofConv (compactComplexDefiningMatrix n i j)) (1 : K)
    have h (W : sk) : (compactTangentMatrix n W).val i j = L W :=
      (compactTangentMatrix_entry n W i j).trans (pointHom_mfderiv A₀ W _).symm
    rw [h (t • Y), h Y, map_smul, Complex.smul_re, smul_eq_mul]
/-- In defining matrix coordinates the compact tangent is the real part
of the differential of the corresponding complex regular function. -/
theorem originalCompactRealTangent_entry (Y : sk) (i j : Fin n ⊕ Fin n) :
    (originalCompactRealTangent n Y).val i j =
      (pointHomTangentFunctional A₀ Y (compactComplexDefiningMatrix n i j)).re :=
  congrArg Complex.re (compactTangentMatrix_entry n Y i j)

/-- The differential of the real compact group is included in the original
complex symplectic Lie algebra by the inclusion of its Cartan pair. -/
theorem originalCompactRealTangent_inclusion (Y : sk) :
    (1 : ℂ) ⊗ₜ[ℝ] originalCompactRealTangent n Y = (P₀).inclusion (D Y) := by
  apply (symplecticComplexification (I := Fin n)).injective
  change symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] originalCompactRealTangent n Y) =
    symplecticComplexification ((P₀).inclusion (D Y))
  rw [symplecticComplexification_tmul, one_smul]
  have h : symplecticComplexification ((P₀).inclusion (D Y)) = compactTangentMatrix n Y :=
    (symplecticComplexification (I := Fin n)).apply_symm_apply (compactTangentMatrix n Y)
  rw [h]
  apply Subtype.ext
  ext i j
  exact compactTangentMatrix_entry_real n Y i j

/-- The differential of the compact inclusion is injective on the actual
real tangent space. -/
theorem originalCompactRealTangent_injective : Function.Injective (originalCompactRealTangent n) := by
  intro Y Z h
  apply pointHomAlgebraicTangent_injective A₀
  apply (P₀).injective_inclusion
  rw [← originalCompactRealTangent_inclusion, ← originalCompactRealTangent_inclusion, h]

/-- On a module for the original symplectic pair, the smooth compact action
differentiates to its ambient Lie action on the original real compact tangent. -/
theorem originalCompactRealTangent_action (S : Representations (P₀).pairCoordinates)
    (Y : sk) (v : S.V) :
    S.action (1 ⊗ₜ[ℝ] originalCompactRealTangent n Y) v =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite A₀ S.coaction) Y v := by
  rw [originalCompactRealTangent_inclusion, S.differential,
    smoothLocallyFiniteDifferential_pointHom, ← pointHomAlgebraicTangent_functional]
  rfl

private local instance : Algebra A₀ ℝ := counitAlgebra ℝ A₀

private def realPartOfCompactTangent (Z : AlgebraicGroupLieAlgebra ℂ A) : Derivation ℝ A₀ ℝ :=
  Derivation.mk'
    (Complex.reLm.comp (((tangentFunctional A Z).restrictScalars ℝ).comp
      (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℝ] A).toLinearMap))
    (by
      intro a b
      have h := tangentFunctional_mul Z ((1 : ℂ) ⊗ₜ[ℝ] a) ((1 : ℂ) ⊗ₜ[ℝ] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        TensorProduct.counit_tmul, TensorProduct.counit_tmul] at h
      change (tangentFunctional A Z ((1 : ℂ) ⊗ₜ[ℝ] (a * b))).re =
        Coalgebra.counit (R := ℝ) a * (tangentFunctional A Z ((1 : ℂ) ⊗ₜ[ℝ] b)).re +
        Coalgebra.counit (R := ℝ) b * (tangentFunctional A Z ((1 : ℂ) ⊗ₜ[ℝ] a)).re
      simp only [Bialgebra.counit_one, Algebra.smul_def, mul_one] at h
      change (tangentFunctional A Z ((1 : ℂ) ⊗ₜ[ℝ] (a * b))) =
        (tangentFunctional A Z ((1 : ℂ) ⊗ₜ[ℝ] a)) * (Coalgebra.counit (R := ℝ) b : ℂ) +
        (Coalgebra.counit (R := ℝ) a : ℂ) * (tangentFunctional A Z ((1 : ℂ) ⊗ₜ[ℝ] b)) at h
      simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, mul_comm, add_comm] using congrArg Complex.re h)

/-- The actual analytic tangent of the original compact group ranges over
precisely the real fixed algebra of the Cartan involution. -/
theorem originalCompactRealTangent_range :
    (originalCompactRealTangent n).range =
      (fixedLieSubalgebra (symplecticNegativeTranspose (ι := Fin n))).toSubmodule := by
  ext Y
  constructor
  · rintro ⟨W, rfl⟩
    apply (mem_fixedLieSubalgebra _ _).mpr
    apply Subtype.ext
    ext i j
    have h := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦ (M i j).re)
      (compactDefiningSymplecticLieHom_fixed n (D W))
    exact h
  · intro hY
    let H := symplecticRealInclusion Y
    have hH : -H.val.transpose = H.val := by
      have h := congrArg Subtype.val ((mem_fixedLieSubalgebra _ _).mp hY)
      ext i j
      have he := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ M i j) h
      change -Y.val j i = Y.val i j at he
      change -((Y.val j i : ℝ) : ℂ) = (Y.val i j : ℂ)
      rw [← Complex.ofReal_neg, he]
    let Z := compactSkewSymplecticTangent n H hH
    obtain ⟨W, hW⟩ := exists_pointHomTangent_of_realDerivation A₀ (realPartOfCompactTangent n Z)
    refine ⟨W, Subtype.ext ?_⟩
    ext i j
    change ((compactTangentMatrix n W).val i j).re = Y.val i j
    rw [compactTangentMatrix_entry]
    change (pointHomTangentFunctional A₀ W ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix n i j)).re = _
    rw [hW, Complex.ofReal_re]
    change (tangentFunctional A Z (compactComplexDefiningMatrix n i j)).re = _
    have hh := congrArg (fun M : spC ↦ (M.val i j).re)
      (compactSkewSymplecticTangent_differential n H hH)
    change (compactDefiningMatrixLieHom n Z i j).re = _ at hh
    rw [compactDefiningMatrixLieHom_apply, rationalDefiningDifferentialMatrix,
      compactSymplecticDefiningRepresentation_coefficients] at hh
    exact hh

/-- Replacing the fixed real Lie algebra by the analytic compact tangent
preserves the spanning property with a real parabolic. -/
theorem originalCompactRealTangent_coprod_surjective
    (q : LieSubalgebra ℝ spR)
    (h : Function.Surjective (q.incl.toLinearMap.coprod (P₀).kReal.incl.toLinearMap)) :
    Function.Surjective (q.incl.toLinearMap.coprod (originalCompactRealTangent n)) := by
  intro x
  obtain ⟨⟨Y, Z⟩, hX⟩ := h x
  have hZ : Z.val ∈ (originalCompactRealTangent n).range := by
    rw [originalCompactRealTangent_range]
    exact Z.property
  obtain ⟨W, hW⟩ := LinearMap.mem_range.mp hZ
  refine ⟨(Y, W), ?_⟩
  rw [LinearMap.coprod_apply, hW]
  exact hX

end ClassicalFPP.SectionFour
