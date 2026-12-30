import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenSpinTorus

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

namespace SpinTorus
variable (R : SpinTorus D B)

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- On an eigenvector for the compact Cartan the common half-turn
acts by the parity of each of the doubled coordinates. -/
theorem on_weight (c : TauCeti.Comodule ℂ (A) V) {v : V} (hv : v ≠ 0) (ξ₀ : I → ℂ)
    (hw : letI := c
      ∀ i, lieAction V (P.compactTangentEquiv (B i)) v = ξ₀ i • v) :
    ∃ m : I → ℤ, (∀ i, 2 * ξ₀ i = (m i : ℂ)) ∧
      ∀ i, atPoint R.z c v = ((-1 : ℂ) ^ m i) • v := by
  letI := c
  let d := corestrictRationalComodule R.restrict.toCoalgHom c
  have he (i : I) : LinearMap.tensorComponent (diagonalLaurentExponent i) (d.coact v) =
      (2 * ξ₀ i) • v := by
    have hi : lieAction V (coordinateTangentMap R.restrict (diagonalLaurentTangent i)) v =
        (2 * ξ₀ i) • v := by
      rw [R.tangent,map_smul,LinearMap.smul_apply,hw,mul_smul]
    change LinearMap.tensorComponent
      (tangentFunctional (A) (coordinateTangentMap R.restrict (diagonalLaurentTangent i)))
      (c.coact v) = _ at hi
    rw [coordinateTangentMap_functional,diagonalLaurentTangent_functional] at hi
    change LinearMap.tensorComponent (diagonalLaurentExponent i)
      (TensorProduct.map LinearMap.id R.restrict.toCoalgHom.toLinearMap (c.coact v)) = _
    rw [LinearMap.tensorComponent_map,LinearMap.id_apply]
    exact hi
  obtain ⟨m,hm⟩ := nonzero_laurent_projection d hv
  have hz (i) := (laurent_scalar d v m hm _ _ (he i)).trans (diagonalLaurentExponent_monomial i m)
  have hc := diagonalLaurent_coact_of_eigen d m v (fun i ↦ by rw [he,hz])
  refine ⟨m,hz,fun i ↦ ?_⟩
  have hu : LinearMap.tensorComponent (halfTurn i).toLinearMap (d.coact v) =
      atPoint R.z c v := by
    change LinearMap.tensorComponent (halfTurn i).toLinearMap
      (TensorProduct.map LinearMap.id R.restrict.toCoalgHom.toLinearMap (c.coact v)) = _
    rw [LinearMap.tensorComponent_map,LinearMap.id_apply]
    change atPoint ((halfTurn i).comp R.restrict.toAlgHom) c v = _
    rw [R.full_rotation]
  rw [← hu,hc,LinearMap.tensorComponent_tmul]
  exact congrArg (fun z : ℂ ↦ z • v) (halfTurn_monomial i m)

/-- Integral weight vectors are fixed by the common half-turn. -/
theorem on_integral [Nonempty I] (c : TauCeti.Comodule ℂ (A) V) (v : V) (ξ₀ : I → ℂ)
    (hw : letI := c
      ∀ i, lieAction V (P.compactTangentEquiv (B i)) v = ξ₀ i • v)
    (hi : ∀ i, ∃ m : ℤ, ξ₀ i = (m : ℂ)) :
    atPoint R.z c v = v := by
  by_cases hv : v = 0
  · rw [hv,map_zero]
  obtain ⟨m,hm,hz⟩ := R.on_weight c hv ξ₀ hw
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨k,hk⟩ := hi i
  have he : Even (m i) := by
    refine ⟨k,?_⟩
    have h : (m i : ℂ) = ((k + k : ℤ) : ℂ) := by rw [← hm,hk,Int.cast_add,two_mul]
    exact_mod_cast h
  rw [hz i,he.neg_one_zpow,one_smul]

end SpinTorus
end ClassicalFPP.SectionSeven
