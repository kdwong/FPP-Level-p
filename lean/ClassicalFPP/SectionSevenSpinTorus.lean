import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSevenLaurentParity
import ClassicalFPP.DiagonalLaurentTangent
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.InjectiveCorestriction

/-! Compact weights of a genuine algebraic Harish--Chandra module
in the coordinates of the covering torus. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Module ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2300
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {I A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {B : Basis I ℂ D.h}

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => DiagonalLaurentCoordinate I

/-- Coordinates on the compact spin torus. Each coordinate
parametrizes the double cover of a plane rotation. Its point −1
is the common element z of the kernel. -/
structure SpinTorus (D : CompactWeightData P) (B : Basis I ℂ D.h) where
  restrict : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] DiagonalLaurentCoordinate I
  z : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ
  full_rotation : ∀ i : I, (halfTurn i).comp restrict.toAlgHom = z
  tangent : ∀ i, coordinateTangentMap restrict (diagonalLaurentTangent i) =
    (2 : ℂ) • P.compactTangentEquiv (B i)

namespace SpinTorus

variable (R : SpinTorus D B) {X : HC.{0} ρP.pair} {μ : CompactType A₀}

def Genuine (X : HC.{0} ρP.pair) : Prop :=
  ∀ v, atPoint R.z (ABPTV.inCoordinates ρP X).coaction v = -v

theorem genuine_type (hg : R.Genuine X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction) :
    ∀ v, atPoint R.z μ.action v = -v := by
  let _ := μ.action
  let _ := (ABPTV.inCoordinates ρP X).coaction
  obtain ⟨f,hf⟩ := ho
  intro v
  apply simple_hom_injective μ.action (ABPTV.inCoordinates ρP X).coaction μ.simple.2 f hf
  change f.toLinearMap (atPoint R.z μ.action v) = f.toLinearMap (-v)
  rw [← atPoint_natural R.z f.toLinearMap f.map_coact, hg, map_neg]

theorem half_integral (hg : R.Genuine X) (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ) :
    ∃ m : I → ℤ, (∀ i, Odd (m i)) ∧ ∀ i, χ (B i) = (m i : ℂ) / 2 := by
  obtain ⟨v,hv,hw,_⟩ := hχ
  let _ := μ.action
  let c := corestrictRationalComodule R.restrict.toCoalgHom μ.action
  have hminus (i : I) :
      LinearMap.tensorComponent (halfTurn i).toLinearMap (c.coact v) = -v := by
    change LinearMap.tensorComponent (halfTurn i).toLinearMap
      (TensorProduct.map LinearMap.id R.restrict.toCoalgHom.toLinearMap (μ.action.coact v)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    change atPoint ((halfTurn i).comp R.restrict.toAlgHom) μ.action v = _
    rw [R.full_rotation]
    exact R.genuine_type hg ho v
  have he (i : I) : LinearMap.tensorComponent (diagonalLaurentExponent i) (c.coact v) =
      (2 * χ (B i)) • v := by
    have hi : lieAction _ (coordinateTangentMap R.restrict (diagonalLaurentTangent i)) v =
        (2 * χ (B i)) • v := by
      rw [R.tangent, map_smul, LinearMap.smul_apply, mul_smul]
      exact congrArg ((2 : ℂ) • ·) (hw (B i))
    change LinearMap.tensorComponent
      (tangentFunctional (A) (coordinateTangentMap R.restrict (diagonalLaurentTangent i)))
      (μ.action.coact v) = _ at hi
    rw [coordinateTangentMap_functional,diagonalLaurentTangent_functional] at hi
    change LinearMap.tensorComponent (diagonalLaurentExponent i)
      (TensorProduct.map LinearMap.id R.restrict.toCoalgHom.toLinearMap (μ.action.coact v)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    exact hi
  obtain ⟨m,hm,hd,_⟩ := odd_laurent_weight c hv hminus _ he
  exact ⟨m,hm,fun i ↦ by rw [← hd i]; ring⟩

end SpinTorus
end ClassicalFPP.SectionSeven
