import ClassicalFPP.SectionFourCentralPlaneRadicalBasis
import ClassicalFPP.SectionFourCentralRadicalPlaneCoaction
import ClassicalFPP.TensorLinearEquivCoordinates
import ClassicalFPP.SectionFourRationalEigenDeterminant

/-! The rational eigenbasis and determinant of the actual relative
nilradical, with the full compact coordinate algebra retained. -/

noncomputable section

open Matrix Module LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem tensor_eq_tmul_of_coordinates
    {V T I : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T] [Fintype I] [DecidableEq I]
    (e : V ≃ₗ[ℂ] (I → ℂ)) (t : V ⊗[ℂ] T) (v : V) (chi : T)
    (h : ∀ i, TensorProduct.lid ℂ T
      (((LinearMap.proj i).comp e.toLinearMap).rTensor T t) = e v i • chi) :
    t = v ⊗ₜ[ℂ] chi := by
  apply (tensorLinearEquivCoordinates (B := T) e).injective
  funext i
  rw [tensorLinearEquivCoordinates_component, tensorLinearEquivCoordinates_tmul]
  exact h i

private theorem scalarTensor_apply_of_factor
    {V W T : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
    (c : V →ₗ[ℂ] ℂ) (ell : W →ₗ[ℂ] ℂ) (p : V →ₗ[ℂ] W)
    (hc : c = ell.comp p) (t : V ⊗[ℂ] T) (u : W ⊗[ℂ] T)
    (hd : p.rTensor T t = u) :
    TensorProduct.lid ℂ T (c.rTensor T t) =
      TensorProduct.lid ℂ T (ell.rTensor T u) := by
  rw [hc, LinearMap.rTensor_comp_apply, hd]

private theorem scalarTensor_if_ne
    {V T I : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T] [DecidableEq I]
    (d : V →ₗ[ℂ] V ⊗[ℂ] T) (ell : V →ₗ[ℂ] ℂ)
    (i q : I) (hi : i ≠ q) (v : V) (chi : T) :
    TensorProduct.lid ℂ T (ell.rTensor T (d (if i = q then v else 0))) =
      ((Pi.single q (1 : ℂ) : I → ℂ) i) • chi := by
  simp [hi]

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "I" => centralPairedFiberIndices n s
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "N" => centralOriginalCommonCartanRelativeData s hs hpos mu hmu hlen hform
local notation "F" => centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform
local notation "r" => centralOriginalCommonOrdinaryComplexRestriction s hs mu
local notation "basis" => centralOriginalPlaneRadicalBasis s hs hpos mu hmu hlen hform

theorem centralOriginalRadicalPlaneProjection_basis (i q : I) :
    centralOriginalRadicalPlaneProjection s hs hpos mu hmu hlen hform i.val i.property
      ((basis) q) = if i = q then planeE else 0 := by
  rw [centralOriginalPlaneRadicalBasis_apply]
  have hF : (F) (centralOriginalPlaneRadicalVector s hs hpos mu hmu hlen hform
      q.val q.property) = centralOrdinaryPositivePlaneFiber s hs q.val q.property := by
    apply (E).injective
    exact (centralOriginalRadicalFiberCoordinates_embedding s hs hpos mu hmu hlen hform _).trans
      (centralOriginalPlaneRadicalVector_embedding s hs hpos mu hmu hlen hform q.val q.property)
  change centralOrdinaryDerivedPlaneProjection s hs i.val i.property ((F) _) = _
  rw [hF, centralOrdinaryPositivePlaneFiber_projection]
  simp only [Subtype.val_inj]

theorem centralOriginalPlaneRadicalBasis_coaction (q : I) :
    (N).radical.coact ((basis) q) = (basis) q ⊗ₜ[ℂ]
      (((r) (centralOrdinaryPlaneIsotropicCoordinate s hs q.val q.property
        (planeOrthogonalGenericMatrix 0 0))) ^ 2) := by
  let e := centralOriginalRadicalCoordinateEquiv s hs hpos mu hmu hlen hform
  have he : e ((basis) q) = Pi.single q 1 := by
    rw [centralOriginalPlaneRadicalBasis_apply]
    exact centralOriginalRadicalCoefficients_vector s hs hpos mu hmu hlen hform q
  refine tensor_eq_tmul_of_coordinates e ((N).radical.coact ((basis) q)) ((basis) q) _ ?_
  intro i
  rw [he]
  let ell : planeLie →ₗ[ℂ] ℂ :=
    (LinearMap.proj 1).comp ((LinearMap.proj 0).comp planeIsotropicLieMatrix)
  let p := centralOriginalRadicalPlaneProjection s hs hpos mu hmu hlen hform i.val i.property
  let f := centralOrdinaryPlaneIsotropicCoordinate s hs i.val i.property
  let Q := coordinateRestrictedPair planeRationalPair f
  let d := (corestrictRationalComodule (r).toCoalgHom Q.adjoint).coact
  have hc : (LinearMap.proj i).comp e.toLinearMap = ell.comp p := rfl
  have hd : p.rTensor T ((N).radical.coact ((basis) q)) = d (p ((basis) q)) :=
    LinearMap.congr_fun
    (centralOriginalRadicalPlaneProjection_coaction s hs hpos mu hmu hlen hform
      i.val i.property) ((basis) q)
  have hp : p ((basis) q) = if i = q then planeE else 0 :=
    centralOriginalRadicalPlaneProjection_basis s hs hpos mu hmu hlen hform i q
  refine (scalarTensor_apply_of_factor _ ell p hc _ _ hd).trans ?_
  refine (congrArg (fun w : planeLie ↦ TensorProduct.lid ℂ T (ell.rTensor T (d w))) hp).trans ?_
  by_cases hi : i = q
  · subst i
    rw [if_pos rfl]
    have hell : ell planeE = 1 := by
      change planeIsotropicLieMatrix planeE 0 1 = 1
      rw [planeIsotropicLieMatrix_E]
      rfl
    have hE := congrArg
      (fun t : planeLie ⊗[ℂ] T ↦ TensorProduct.lid ℂ T (ell.rTensor T t))
      (centralOriginalCommonPlane_positiveRoot_coaction s hs hpos mu hmu hlen hform
        q.val q.property)
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hell, one_smul] at hE
    exact hE.trans (by simp only [Pi.single_eq_same, one_smul])
  · exact scalarTensor_if_ne d ell i q hi planeE _

/-- The actual nilradical determinant is the product of the positive
plane diagonal characters squared. -/
theorem centralOriginalCartanRadical_determinant_value :
    ((N).determinant.value : T) = ∏ q : I,
      ((r) (centralOrdinaryPlaneIsotropicCoordinate s hs q.val q.property
        (planeOrthogonalGenericMatrix 0 0))) ^ 2 := by
  change pairDeterminantCoefficient (N).radical ^ 1 = _
  rw [pow_one]
  exact pairDeterminantCoefficient_eq_prod_eigenbasis (N).radical (basis) _
    (centralOriginalPlaneRadicalBasis_coaction s hs hpos mu hmu hlen hform)

end ClassicalFPP.SectionFour
