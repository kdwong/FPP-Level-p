import ClassicalFPP.SectionFourCentralOrdinaryPlanePair
import ClassicalFPP.SectionFourCentralOrdinaryPlaneCartan
import ClassicalFPP.SectionFourPlaneSpecialOrthogonalFunctional
import ClassicalFPP.SectionFourCentralOrdinaryCartanPointwise

/-! The actual common compact Cartan fixes the plane Cartan generators. -/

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
local notation "A" => centralOriginalOrdinaryLeviPair s hs hpos mu hmu hlen hform
local notation "P" => centralOriginalOrdinaryFiberPair s hs hpos mu hmu hlen hform
local notation "r" => centralOriginalCommonOrdinaryComplexRestriction s hs mu

private local instance : Module.Free ℂ T := Module.Free.of_divisionRing ℂ T
private local instance : Module.Flat ℂ T := Module.Flat.of_free

/-- The common compact stabilizer fixes the same common Cartan elements
in the actual ordinary-Levi fiber pair. -/
theorem centralOriginalOrdinaryFiberCartan_fixed (H : (G).cartan) :
    let Z : (G).levi := LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H
    let F := (E).symm Z
    TensorProduct.map LinearMap.id (r).toCoalgHom.toLinearMap ((P).adjoint.coact F) =
      F ⊗ₜ[ℂ] (1 : T) := by
  let Z : (G).levi := LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H
  let F := (E).symm Z
  let i : L →ₗ[ℂ] g := (G).levi.incl.toLinearMap.comp (E).toLinearMap
  have hi : Function.Injective i := fun x y h ↦ (E).injective (Subtype.ext h)
  have hcol : (i.rTensor B).comp (P).adjoint.coact =
      (centralOriginalOrdinaryAmbientPair s hs).adjoint.coact.comp i := by
    letI := (A).adjoint
    letI := (P).adjoint
    have hE : ((E).toLinearMap.rTensor B).comp (P).adjoint.coact =
        (A).adjoint.coact.comp (E).toLinearMap :=
      (transportHom (A).adjoint (E).toLinearEquiv).map_coact
    have hA := centralOriginalOrdinaryLeviPair_adjoint s hs hpos mu hmu hlen hform
    change (((G).levi.incl.toLinearMap.comp (E).toLinearMap).rTensor B).comp _ = _
    rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, hE, ← LinearMap.comp_assoc,
      hA, LinearMap.comp_assoc]
  have hrest : corestrictRationalComodule (r).toCoalgHom
      (centralOriginalOrdinaryAmbientPair s hs).adjoint =
      (centralOriginalCommonAmbientPair s hs mu).adjoint := by
    change corestrictRationalComodule (r).toCoalgHom
      (corestrictRationalComodule (centralOriginalOrdinaryComplexRestriction s hs).toCoalgHom
        (originalSymplecticCartanPair n).pairCoordinates.adjoint) =
      corestrictRationalComodule (centralOriginalCommonComplexRestriction s hs mu).toCoalgHom
        (originalSymplecticCartanPair n).pairCoordinates.adjoint
    have hc : corestrictRationalComodule (r).toCoalgHom
        (corestrictRationalComodule (centralOriginalOrdinaryComplexRestriction s hs).toCoalgHom
          (originalSymplecticCartanPair n).pairCoordinates.adjoint) =
        corestrictRationalComodule
          ((r).comp (centralOriginalOrdinaryComplexRestriction s hs)).toCoalgHom
          (originalSymplecticCartanPair n).pairCoordinates.adjoint := by
      apply TauCeti.Comodule.ext
      letI := (originalSymplecticCartanPair n).pairCoordinates.adjoint
      exact (corestrictCoact_comp (M := g)
        (centralOriginalOrdinaryComplexRestriction s hs).toCoalgHom (r).toCoalgHom).symm
    have he := centralOriginalCommonOrdinaryComplex_comp s hs mu
    exact hc.trans (congrArg
      (fun f : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] T ↦
        corestrictRationalComodule f.toCoalgHom
          (originalSymplecticCartanPair n).pairCoordinates.adjoint) he)
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := T) i hi
  have hF := LinearMap.congr_fun hcol F
  dsimp only [LinearMap.comp_apply] at hF
  calc
    i.rTensor T (TensorProduct.map LinearMap.id (r).toCoalgHom.toLinearMap
        ((P).adjoint.coact F)) =
        TensorProduct.map LinearMap.id (r).toCoalgHom.toLinearMap
          (i.rTensor B ((P).adjoint.coact F)) := by
      simp only [LinearMap.rTensor, TensorProduct.map_map, LinearMap.id_comp,
        LinearMap.comp_id]
    _ = (corestrictRationalComodule (r).toCoalgHom
        (centralOriginalOrdinaryAmbientPair s hs).adjoint).coact (i F) := by rw [hF]; rfl
    _ = (centralOriginalCommonAmbientPair s hs mu).adjoint.coact H.val := by
      rw [hrest]
      congr 1
      exact congrArg Subtype.val ((E).apply_symm_apply Z)
    _ = H.val ⊗ₜ[ℂ] (1 : T) :=
      centralOriginalCommonAdjoint_fixes_cartan s hs mu hlen hform H
    _ = i.rTensor T (F ⊗ₜ[ℂ] (1 : T)) := by
      rw [LinearMap.rTensor_tmul]
      congr 1
      exact (congrArg Subtype.val ((E).apply_symm_apply Z)).symm

end ClassicalFPP.SectionFour
