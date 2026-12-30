import SharedGK.Modules.Basic
import AlgebraicFPP.CompactPointWeights
import ClassicalFPP.PairTensor

noncomputable section
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData
open RationalComodule Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] (D : CompactWeightData P)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

theorem PointWeight.add {p : (B) →ₐ[ℂ] ℂ} {μ ν : Λ} {z w : ℂ}
    (hμ : D.PointWeight hA p μ z) (hν : D.PointWeight hA p ν w) :
    D.PointWeight hA p (μ + ν) (z*w) := by
  obtain ⟨T,hT,hz,v,hv,hc,hp⟩ := hμ
  obtain ⟨S,hS,hw,u,hu,hd,hq⟩ := hν
  letI := T.coaction
  letI := S.coaction
  refine ⟨tensorProduct T S hA,
    (inferInstance : FiniteDimensional ℂ (T.V ⊗[ℂ] S.V)),?_,v ⊗ₜ[ℂ] u,?_,?_,?_⟩
  · intro x
    rw [tensorProduct_coaction]
    change atPoint p (tensor ℂ (B) T.V S.V) (x : T.V ⊗[ℂ] S.V) = _
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,smul_zero]
    | add a b ha hb => rw [map_add,ha,hb,smul_add]
    | tmul a b => rw [atPoint_tensor p T.coaction S.coaction,hz,hw,
        TensorProduct.smul_tmul_smul]
  · obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hu
    intro he
    apply hv
    simpa only [LinearMap.tensorComponent_tmul,hφ,one_smul,map_zero]
      using congrArg (LinearMap.tensorComponent φ) he
  · intro H
    rw [tensorProduct_action_tmul,hc,hd,LinearMap.add_apply,add_smul,
      TensorProduct.smul_tmul',TensorProduct.tmul_smul]
  · intro Y
    rw [tensorProduct_action_tmul,hp,hq,TensorProduct.zero_tmul,TensorProduct.tmul_zero,
      add_zero]

end ClassicalFPP.CompactWeightData
