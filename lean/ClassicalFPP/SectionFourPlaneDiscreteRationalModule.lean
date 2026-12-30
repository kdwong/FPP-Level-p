import AlgebraicFPP.Symplectic.PlanePresentation
import ClassicalFPP.SectionFourPlaneRationalPair

/-! The constructed real plane discrete series as a module for the full
rational orthogonal-plane pair, on its existing two-string space. -/

noncomputable section

open Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix
local notation "V" => planeDiscreteCarrier
local notation "b" => TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans

private theorem action_tensorCombine (k : ℕ) (X : planeLie) (x : O)
    (z : V ⊗[ℂ] O) :
    (TensorProduct.lift (planeDiscreteLieAction k).toLinearMap).rTensor O
        (tensorCombine ((X ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] z)) =
      planeDiscreteTensorOperator (planeDiscreteLieAction k X) x z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw =>
    simp only [TensorProduct.tmul_add, map_add, hz, hw]
  | tmul v y =>
    simp only [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul,
      TensorProduct.lift.tmul, planeDiscreteTensorOperator,
      TensorProduct.map_tmul, LinearMap.mul_apply']
    rfl

/-- The actual Lie action is rationally equivariant for the full compact
group, with its specified adjoint action. -/
def planeDiscreteRationalActionHom (k : ℕ) (hk : 0 < k) :
    letI := planeOrthogonalAdjoint
    letI := planeDiscreteRationalCompact k hk
    letI := tensor ℂ O planeLie V
    Hom ℂ O (planeLie ⊗[ℂ] V) V := by
  letI := planeOrthogonalAdjoint
  letI := planeDiscreteRationalCompact k hk
  letI := tensor ℂ O planeLie V
  let a := TensorProduct.lift (planeDiscreteLieAction k).toLinearMap
  have hE : (b) (0 : Fin 3) = planeE := by simp
  have hF : (b) (1 : Fin 3) = planeF := by simp
  have hH : (b) (2 : Fin 3) = planeH := by simp
  refine ⟨a, ?_⟩
  apply TensorProduct.ext'
  intro X v
  let j := (TensorProduct.mk ℂ planeLie V).flip v
  have h : ((a.rTensor O).comp (tensor ℂ O planeLie V).coact).comp j =
      ((planeDiscreteRationalCompactCoact k).comp a).comp j := by
    apply (b).ext
    intro i
    fin_cases i
    all_goals simp only [LinearMap.comp_apply, j, LinearMap.flip_apply,
      TensorProduct.mk_apply,
      tensor_coact, tensorCoact_tmul, a, TensorProduct.lift.tmul]
    · change a.rTensor O (tensorCombine
          (planeOrthogonalAdjoint.coact ((b) (0 : Fin 3)) ⊗ₜ[ℂ]
            planeDiscreteRationalCompactCoact k v)) =
        planeDiscreteRationalCompactCoact k
          ((planeDiscreteLieAction k).toLinearMap ((b) (0 : Fin 3)) v)
      rw [hE, planeOrthogonalAdjoint_E, TensorProduct.add_tmul, map_add, map_add,
        action_tensorCombine, action_tensorCombine,
        planeDiscreteLieAction_E, planeDiscreteLieAction_F]
      erw [planeDiscreteLieAction_E k]
      simpa only [LinearMap.comp_apply, LinearMap.add_apply] using
        (LinearMap.congr_fun (planeDiscreteRationalCompactCoact_E k hk) v).symm
    · change a.rTensor O (tensorCombine
          (planeOrthogonalAdjoint.coact ((b) (1 : Fin 3)) ⊗ₜ[ℂ]
            planeDiscreteRationalCompactCoact k v)) =
        planeDiscreteRationalCompactCoact k
          ((planeDiscreteLieAction k).toLinearMap ((b) (1 : Fin 3)) v)
      rw [hF, planeOrthogonalAdjoint_F, TensorProduct.add_tmul, map_add, map_add,
        action_tensorCombine, action_tensorCombine,
        planeDiscreteLieAction_E, planeDiscreteLieAction_F]
      erw [planeDiscreteLieAction_F k]
      simpa only [LinearMap.comp_apply, LinearMap.add_apply] using
        (LinearMap.congr_fun (planeDiscreteRationalCompactCoact_F k hk) v).symm
    · change a.rTensor O (tensorCombine
          (planeOrthogonalAdjoint.coact ((b) (2 : Fin 3)) ⊗ₜ[ℂ]
            planeDiscreteRationalCompactCoact k v)) =
        planeDiscreteRationalCompactCoact k
          ((planeDiscreteLieAction k).toLinearMap ((b) (2 : Fin 3)) v)
      rw [hH, planeOrthogonalAdjoint_H, action_tensorCombine, planeDiscreteLieAction_H]
      erw [planeDiscreteLieAction_H k]
      simpa only [LinearMap.comp_apply] using
        (LinearMap.congr_fun (planeDiscreteRationalCompactCoact_H k hk) v).symm
  exact LinearMap.congr_fun h X

/-- The full rational plane discrete-series module. The vector space,
Cartan operator and ladder operators are exactly the existing ones. -/
def planeDiscreteRationalModule (k : ℕ) (hk : 0 < k) :
    Representations planeRationalPair :=
  Representations.ofCoefficients (ModuleCat.of ℂ V) (planeDiscreteLieAction k) (planeDiscreteRationalCompact k hk) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro D
      change planeDiscreteLieAction k (planeOrthogonalTangentCoefficient D • planeH) = _
      rw [map_smul, planeDiscreteLieAction_H]
      exact (planeDiscreteRationalCompact_differential k hk D).symm
    · exact ⟨planeDiscreteRationalActionHom k hk, rfl⟩

@[simp] theorem planeDiscreteRationalModule_coaction (k : ℕ) (hk : 0 < k) :
    (planeDiscreteRationalModule k hk).coaction = planeDiscreteRationalCompact k hk := by
  unfold planeDiscreteRationalModule
  rw [Representations.coaction_ofCoefficients]

end ClassicalFPP.SectionFour.RealPlane
