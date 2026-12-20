import ClassicalFPP.SectionFourCentralRadicalRationalCoordinates
import ClassicalFPP.SectionFourCentralOrdinaryCommonPlaneCharacter

/-! The full compact action on each positive plane coordinate of the
actual relative nilradical. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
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
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "P" => centralOriginalOrdinaryFiberPair s hs hpos mu hmu hlen hform
local notation "N" => centralOriginalCommonCartanRelativeData s hs hpos mu hmu hlen hform
local notation "r" => centralOriginalCommonOrdinaryComplexRestriction s hs mu
local notation "F" => centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform

def centralOriginalRadicalPlaneProjection (q : Fin (n - s)) (hq : q.val < s) :
    (N).radical.V →ₗ[ℂ] planeLie :=
  (centralOrdinaryDerivedPlaneProjection s hs q hq).toLinearMap.comp (F)

theorem centralOriginalRadicalPlaneProjection_coaction
    (q : Fin (n - s)) (hq : q.val < s) :
    let f := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
    let Q := coordinateRestrictedPair planeRationalPair f
    let p := centralOriginalRadicalPlaneProjection s hs hpos mu hmu hlen hform q hq
    (p.rTensor T).comp (N).radical.coact =
      (corestrictRationalComodule (r).toCoalgHom Q.adjoint).coact.comp p := by
  let f := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
  let Q := coordinateRestrictedPair planeRationalPair f
  let p := centralOrdinaryDerivedPlaneProjection s hs q hq
  letI := (N).radical.coaction
  letI := (P).adjoint
  letI := Q.adjoint
  letI := corestrictRationalComodule (r).toCoalgHom (P).adjoint
  letI := corestrictRationalComodule (r).toCoalgHom Q.adjoint
  let u : Hom ℂ T (N).radical.V L :=
    ⟨(F), centralOriginalRadicalFiberCoordinates_coaction s hs hpos mu hmu hlen hform⟩
  let v : Hom ℂ T L planeLie := corestrictHom (r).toCoalgHom
    (⟨p.toLinearMap,
      centralOrdinaryDerivedPlaneProjection_adjoint s hs hpos mu hmu hlen hform q hq⟩ :
      Hom ℂ B L planeLie)
  exact (v.comp u).map_coact

include hpos hmu hlen hform in
/-- The positive root line has the square of the positive isotropic
diagonal character on the full common compact subgroup. -/
theorem centralOriginalCommonPlane_positiveRoot_coaction
    (q : Fin (n - s)) (hq : q.val < s) :
    let f := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
    let Q := coordinateRestrictedPair planeRationalPair f
    (corestrictRationalComodule (r).toCoalgHom Q.adjoint).coact planeE =
      planeE ⊗ₜ[ℂ] (((r) (f (planeOrthogonalGenericMatrix 0 0))) ^ 2) := by
  let f := centralOrdinaryPlaneIsotropicCoordinate s hs q hq
  change TensorProduct.map LinearMap.id (r).toCoalgHom.toLinearMap
      (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap
        (planeOrthogonalAdjoint.coact planeE)) = _
  rw [planeOrthogonalAdjoint_E]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply]
  change planeE ⊗ₜ[ℂ] (r) (f (planeOrthogonalGenericMatrix 0 0 ^ 2)) +
      planeF ⊗ₜ[ℂ] (r) (f (planeOrthogonalGenericMatrix 1 0 ^ 2)) =
    planeE ⊗ₜ[ℂ] (((r) (f (planeOrthogonalGenericMatrix 0 0))) ^ 2)
  have hoff : (r) (f (planeOrthogonalGenericMatrix 1 0)) = 0 :=
    (centralOriginalCommonPlane_offdiagonal s hs hpos mu hmu hlen hform q hq).2
  simp only [map_pow, hoff,
    zero_pow (by decide : 2 ≠ 0), TensorProduct.tmul_zero, add_zero]

end ClassicalFPP.SectionFour
