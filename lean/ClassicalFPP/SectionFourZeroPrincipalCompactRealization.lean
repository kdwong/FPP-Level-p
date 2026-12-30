import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.PrincipalCompactSections
import ClassicalFPP.OrdinaryCompactSmoothComparison
import ClassicalFPP.CartanOrdinaryReciprocity
import ClassicalFPP.SectionFourZeroCompactReciprocity
import ClassicalFPP.SectionFourOriginalCompactRationality

/-! The compact realization of the line-only ordinary principal series. -/

noncomputable section

set_option maxErrors 1
set_option Elab.async false

open AlgebraicGeometry CategoryTheory Scheme Matrix WithConv Representation LieAlgebra
open ClassicalFPP.RationalComodule Langlands.AlgebraicGeometry Langlands.RealCoveringGroups
open scoped ContDiff Manifold TensorProduct CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem compactPointHom_specApply
    (Areal : Type) [CommRing Areal] [HopfAlgebra ℝ Areal] (f : Areal →ₐ[ℝ] ℝ) :
    (CompactRealPoints.pointHom Areal
      (Spec.mapMulEquiv (R := ℝ) (S := Areal) (T := ℝ) (toConv f))).ofConv =
        complexPoint Areal f := by
  rw [CompactRealPoints.pointHom_apply, MulEquiv.symm_apply_apply]

private theorem compactPointHom_injective_generic
    (Areal : Type) [CommRing Areal] [HopfAlgebra ℝ Areal] :
    Function.Injective (CompactRealPoints.pointHom Areal) := by
  intro x y h
  apply (Spec.mapMulEquiv (R := ℝ) (S := Areal) (T := ℝ)).symm.injective
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  have ha := AlgHom.congr_fun (congrArg WithConv.ofConv h) ((1 : ℂ) ⊗ₜ[ℝ] a)
  apply Complex.ofReal_injective
  simpa only [CompactRealPoints.pointHom_apply, complexPoint_tmul, one_mul] using ha

variable (n : ℕ)

private local instance signCoordinateHopf : HopfAlgebra ℂ (ZeroSignCoordinateAlgebra n) :=
  inferInstance

local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "X" => Spec (CommRingCat.of A₀)
local notation "K" => points ℝ X ℝ
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B" => ZeroSignCoordinateAlgebra n
local notation "C" => WithConv (B →ₐ[ℂ] ℂ)
local notation "κ" => CompactRealPoints.pointHom A₀
private def compactRealSpecEquiv : WithConv ((A₀ : Type) →ₐ[ℝ] ℝ) ≃* K :=
  Spec.mapMulEquiv (R := ℝ) (S := (A₀ : Type)) (T := ℝ)

local notation "φ" => compactRealSpecEquiv n

private theorem sign_coordinate_real (p : B →ₐ[ℂ] ℂ) (i : Fin n) :
    ((p (zeroSignCoordinate n i)).re : ℂ) = p (zeroSignCoordinate n i) := by
  have h : p (zeroSignCoordinate n i) * p (zeroSignCoordinate n i) = 1 :=
    (map_mul p _ _).symm.trans (by rw [zeroSignCoordinate_mul_self, map_one])
  have h' : (p (zeroSignCoordinate n i) - 1) * (p (zeroSignCoordinate n i) + 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h' with hp | hp
  · rw [sub_eq_zero.mp hp]
    simp
  · rw [eq_neg_of_add_eq_zero_left hp]
    simp

private def realDiagonalSign (p : B →ₐ[ℂ] ℂ) (i : Fin n) : ℝ :=
  (p (zeroSignCoordinate n i)).re

private theorem realDiagonalSign_square (p : B →ₐ[ℂ] ℂ) (i : Fin n) :
    realDiagonalSign n p i * realDiagonalSign n p i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_one]
  change ((p (zeroSignCoordinate n i)).re : ℂ) * ((p (zeroSignCoordinate n i)).re : ℂ) = 1
  rw [sign_coordinate_real, ← map_mul, zeroSignCoordinate_mul_self, map_one]

private def realSignPointData (p : B →ₐ[ℂ] ℂ) :
    {f : A₀ →ₐ[ℝ] ℝ // (compactSymplecticGenericMatrix n).map f =
      Matrix.fromBlocks (Matrix.diagonal (realDiagonalSign n p)) 0 0
        (Matrix.diagonal (realDiagonalSign n p))} := by
  let d := Matrix.diagonal (realDiagonalSign n p)
  have hd : d * d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [realDiagonalSign_square] using (Matrix.diagonal_one : Matrix.diagonal (1 : Fin n → ℝ) = 1)
  let M := Matrix.fromBlocks d 0 0 d
  have hs : M ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    rw [SymplecticGroup.mem_iff]
    simp only [M, Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose,
      d, Matrix.diagonal_transpose, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, add_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
      show Matrix.diagonal (realDiagonalSign n p) * Matrix.diagonal (realDiagonalSign n p) = 1 from hd,
      neg_zero]
  have hK : M.transpose * M = 1 := by
    simp only [M, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      show d.transpose = d by simp only [d, Matrix.diagonal_transpose], hd, Matrix.fromBlocks_one]
  exact ⟨compactCoordinateEval n M hs hK, compactCoordinateEval_matrix n M hs hK⟩

private def realSignPoint (p : B →ₐ[ℂ] ℂ) : A₀ →ₐ[ℝ] ℝ :=
  (realSignPointData n p).val

private theorem realSignPoint_evaluation (p : C) :
    (κ (φ (toConv (realSignPoint n p.ofConv)))).ofConv =
      p.ofConv.comp (zeroSignRestrictionAlgHom n) := by
  refine (compactPointHom_specApply (A₀ : Type) (realSignPoint n p.ofConv)).trans ?_
  apply compactComplexCoordinate_ext n
  rw [AlgHom.coe_comp, ← Matrix.map_map, zeroSignRestrictionAlgHom_matrix]
  apply Matrix.ext
  intro i j
  let d := Matrix.diagonal (realDiagonalSign n p.ofConv)
  let M := Matrix.fromBlocks d 0 0 d
  have hM : (compactSymplecticGenericMatrix n).map (realSignPoint n p.ofConv) = M := by
    exact (realSignPointData n p.ofConv).property
  have h : (realSignPoint n p.ofConv) (compactSymplecticGenericMatrix n i j) = M i j :=
    congrArg (fun N ↦ N i j) hM
  change (complexPoint A₀ (realSignPoint n p.ofConv))
      ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix n i j) = p.ofConv (zeroSignMatrix n i j)
  rw [complexPoint_tmul, one_mul, h]
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases hij : i = j <;>
    simp [M, d, zeroSignMatrix, Matrix.diagonal_apply, realDiagonalSign, hij, sign_coordinate_real]

private theorem compactPointHom_injective : Function.Injective κ :=
  compactPointHom_injective_generic (A₀ : Type)

/-- The finite sign Cartan embeds in the original compact group by its
real diagonal sign matrices. -/
def zeroSignCompactRealInclusion : C →* K where
  toFun p := φ (toConv (realSignPoint n p.ofConv))
  map_one' := by
    apply compactPointHom_injective n
    let f : C →* WithConv (A →ₐ[ℂ] ℂ) := BialgHom.mapDomain (zeroSignRestriction n)
    have h : κ (φ (toConv (realSignPoint n (1 : C).ofConv))) = f 1 :=
      WithConv.ext (realSignPoint_evaluation n 1)
    exact h.trans ((map_one f).trans (map_one κ).symm)
  map_mul' p q := by
    apply compactPointHom_injective n
    let f : C →* WithConv (A →ₐ[ℂ] ℂ) := BialgHom.mapDomain (zeroSignRestriction n)
    have hf (t : C) : κ (φ (toConv (realSignPoint n t.ofConv))) = f t :=
      WithConv.ext (realSignPoint_evaluation n t)
    exact (hf (p * q)).trans ((map_mul f p q).trans
      ((map_mul (κ) _ _).trans (congrArg₂ (· * ·) (hf p) (hf q))).symm)

theorem zeroSignCompactRealInclusion_evaluation (p : C) :
    (κ (zeroSignCompactRealInclusion n p)).ofConv = p.ofConv.comp (zeroSignRestriction n).toAlgHom :=
  realSignPoint_evaluation n p

private local instance compactSmooth :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℝ A₀))) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (compactOriginalRealCoordinate_smooth n))

private local instance : Smooth (X ↘ Spec (.of ℝ)) := compactSmooth n
private local instance : TopologicalSpace K := realPointsTopology X
private local instance : ChartedSpace (Fin (realPointsDimension X) → ℝ) K := realPointsChartedSpace X
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "IK" => 𝓘(ℝ, Fin (realPointsDimension X) → ℝ)
local notation "P₀" => originalSymplecticCartanPair n

private theorem zeroPrincipal_points_separate : SeparatingPointFamily fun k ↦ (κ k).ofConv := by
  intro a b h
  apply compactOriginalRealPoints_separating n
  intro p
  have hpoint := compactPointHom_specApply (A₀ : Type) p
  exact (AlgHom.congr_fun hpoint a).symm.trans
    ((h (φ (toConv p))).trans (AlgHom.congr_fun hpoint b))

private theorem zeroPrincipal_sign_points_separate : SeparatingPointFamily fun p : C ↦ p.ofConv := by
  intro a b h
  exact zeroSign_algebraicPointsSeparate n a b (fun p ↦ h (toConv p))

private theorem zeroPrincipal_smooth_evaluation (a : A) : ContMDiff IK 𝓘(ℝ, ℂ) ∞ (fun k ↦ (κ k).ofConv a) :=
  CompactRealPoints.contMDiff_evaluation A₀ a

private theorem zeroPrincipal_rational_of_smooth (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (hV : Module.Finite ℂ V)
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ) :
    ∃ d : TauCeti.Comodule ℂ A V, (pointRepresentation d).comp κ = ρ :=
  compactOriginal_exists_comodule_of_smoothFinite n IK ρ hV hρ

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 420000 in
/-- Evaluation on compact translates identifies the actual minimal
ordinary induction with the compact sections for its finite sign Cartan. -/
abbrev zeroPrincipal_exists_compactRealization
    (Z : Representations.{0} (zeroSignCartanPair n)) (ν : Module.Dual ℂ (Fin n → ℂ)) :=
  exists_principalCompactSections (P₀) (L := zeroSignCartanPair n)
    (originalZeroFinePrincipalData n).induction (originalZeroFinePrincipalData n).split
    (zeroSignRestriction n) rfl (compactCoordinateAlgebraicPointsSeparate n)
    zeroSplitParabolic_tangent_sum zeroSplitParabolic_tangent_disjoint Z
    (K₀ := K) («C» := C) (E := Fin (realPointsDimension X) → ℝ) (H := Fin (realPointsDimension X) → ℝ)
    IK (zeroSignCompactRealInclusion n) κ (MonoidHom.id C) (zeroSignCompactRealInclusion_evaluation n)
    (zeroPrincipal_points_separate n) (zeroPrincipal_sign_points_separate n) (zeroPrincipal_smooth_evaluation n)
    (zeroPrincipal_rational_of_smooth n) ν

end ClassicalFPP.SectionFour
