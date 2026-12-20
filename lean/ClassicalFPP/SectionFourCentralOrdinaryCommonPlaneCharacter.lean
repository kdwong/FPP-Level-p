import ClassicalFPP.SectionFourCentralOrdinaryCommonPlane
import ClassicalFPP.SectionFourCentralOrdinaryPlaneFunctional

/-! The exact lowest compact character on the actual common compact Cartan. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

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

local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "P" => centralOriginalOrdinaryFiberPair s hs hpos mu hmu hlen hform
local notation "r" => centralOriginalCommonOrdinaryComplexRestriction s hs mu

include hpos hmu hlen hform

/-- The actual common compact Cartan belongs to the determinant-one
subgroup on each paired plane, including all its finite components. -/
theorem centralOriginalCommonPlane_det_one
    (q : Fin (n - s)) (hq : q.val < s) :
    (r) (centralOrdinaryPlaneIsotropicCoordinate s hs q hq
      planeOrthogonalGenericMatrix.det) = 1 := by
  let f := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
  let p := centralOrdinaryDerivedPlaneProjection s hs q hq
  let t := (r).comp f
  let a := centralSplitAxisRepresentative s q
  have ha : a.val < s := hq
  have hne : a ≠ a.rev := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_rev] at hv
    omega
  let H := centralOriginalPairedCartan s hs hpos mu hmu hlen hform a ha
  let Z : (G).levi := LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H
  let F := (E).symm Z
  have hZ : Z.val = originalNativeParameterElement n (centralCircleCoordinates a) := by
    change ((centralPairedCartanDirection a).val : g) = _
    rw [centralPairedCartanDirection_parameter]
  have hp : p F = planeH := by
    have h := centralOrdinaryDerivedPlaneProjection_parameter s hs
      (centralCircleCoordinates a) (centralCircleCoordinates_paired s hs a ha) Z hZ q hq
    have hl : centralCircleCoordinates a a = 1 := by
      simp [centralCircleCoordinates, hne, Ne.symm hne]
    change p F = (centralCircleCoordinates a a : ℂ) • planeH at h
    rw [hl, Complex.ofReal_one, one_smul] at h
    exact h
  have hfixed := centralOriginalOrdinaryFiberCartan_fixed s hs hpos mu hmu hlen hform H
  have hcol := LinearMap.congr_fun
    (centralOrdinaryDerivedPlaneProjection_adjoint s hs hpos mu hmu hlen hform q hq) F
  dsimp only [LinearMap.comp_apply] at hcol
  apply planeOrthogonal_det_one_of_fixed_H t.toAlgHom
  calc
    TensorProduct.map LinearMap.id t.toAlgHom.toLinearMap
        (planeOrthogonalAdjoint.coact planeH) =
        TensorProduct.map LinearMap.id (r).toCoalgHom.toLinearMap
          ((coordinateRestrictedPair planeRationalPair f).adjoint.coact (p F)) := by
      rw [hp]
      change TensorProduct.map LinearMap.id t.toAlgHom.toLinearMap
        (planeOrthogonalAdjoint.coact planeH) =
        TensorProduct.map LinearMap.id (r).toCoalgHom.toLinearMap
          (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap
            (planeOrthogonalAdjoint.coact planeH))
      rw [TensorProduct.map_map]
      rfl
    _ = TensorProduct.map LinearMap.id (r).toCoalgHom.toLinearMap
        (p.toLinearMap.rTensor B ((P).adjoint.coact F)) := by rw [hcol]; rfl
    _ = p.toLinearMap.rTensor T
        (TensorProduct.map LinearMap.id (r).toCoalgHom.toLinearMap ((P).adjoint.coact F)) := by
      simp only [LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp,
        LinearMap.comp_id]
    _ = planeH ⊗ₜ[ℂ] (1 : T) := by
      rw [hfixed, LinearMap.rTensor_tmul]
      exact congrArg (fun X : planeLie ↦ X ⊗ₜ[ℂ] (1 : T)) hp

theorem centralOriginalCommonPlane_offdiagonal
    (q : Fin (n - s)) (hq : q.val < s) :
    (r) (centralOrdinaryPlaneIsotropicCoordinate s hs q hq
      (planeOrthogonalGenericMatrix 0 1)) = 0 ∧
    (r) (centralOrdinaryPlaneIsotropicCoordinate s hs q hq
      (planeOrthogonalGenericMatrix 1 0)) = 0 :=
  planeOrthogonal_det_one_offdiagonal
    ((r).comp (centralOrdinaryPlaneIsotropicCoordinate s hs q hq)).toAlgHom
    (centralOriginalCommonPlane_det_one s hs hpos mu hmu hlen hform q hq)

/-- The nonzero lowest coefficient has the required full rational
compact character on the actual common compact Cartan. -/
theorem centralOriginalCommonPlane_lowest_functional
    (q : Fin (n - s)) (hq : q.val < s) (k : ℕ) (hk : 0 < k) :
    (TensorProduct.map planeDiscreteLowestFunctional (r).toAlgHom.toLinearMap).comp
        (centralOrdinaryDiscretePlaneModule s hs hpos mu hmu hlen hform q hq k hk).coact =
      ((TensorProduct.mk ℂ ℂ T).flip
        ((r) (centralOrdinaryPlaneIsotropicCoordinate s hs q hq
          (planeOrthogonalGenericMatrix 0 0)) ^ k)).comp planeDiscreteLowestFunctional :=
  centralOrdinaryDiscretePlaneModule_lowest_functional_compact s hs hpos mu hmu hlen hform
    q hq k hk (r).toAlgHom
    (centralOriginalCommonPlane_offdiagonal s hs hpos mu hmu hlen hform q hq).1

end ClassicalFPP.SectionFour
