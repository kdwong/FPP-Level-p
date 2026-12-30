import ClassicalFPP.CartanPairConnectedIntertwiners
import ClassicalFPP.RationalCompactGKModule
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-! Fixed vectors of a connected compact algebraic group. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
namespace ClassicalFPP.CartanPair
open RationalComodule TauCeti.Comodule
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  (P : CartanPair A g) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)

local notation "B" => ℂ ⊗[ℝ] A
include P hA hK

/-- A vector killed by the Lie algebra is fixed by all points of the
connected algebraic group, for an arbitrary rational representation. -/
theorem point_fixed_of_differential_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ (B) V) (v : V)
    (hv : ∀ D, LinearMap.tensorComponent (tangentFunctional (B) D) (c.coact v) = 0)
    (p : (B) →ₐ[ℂ] ℂ) : atPoint p c v = v := by
  let d : TauCeti.Comodule ℂ (B) ℂ := TauCeti.Comodule.trivial
  letI := d
  letI := c
  let f : ℂ →ₗ[ℂ] V := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
  have hf (D : AlgebraicGroupLieAlgebra ℂ (B)) (z : ℂ) :
      f (lieAction ℂ D z) = lieAction V D (f z) := by
    have he : lieAction ℂ D z = 0 := by
      change LinearMap.tensorComponent (tangentFunctional (B) D) (z ⊗ₜ[ℂ] (1 : B)) = 0
      have hn : tangentFunctional (B) D 1 = 0 := by
        change Coalgebra.counit (R := ℂ) (D.val 1) = 0
        rw [D.val.map_one_eq_zero,map_zero]
      rw [LinearMap.tensorComponent_tmul,hn,zero_smul]
    have hw : lieAction V D v = 0 := hv D
    rw [he,map_zero]
    change 0 = lieAction V D (z • v)
    rw [map_smul,hw,smul_zero]
  have hi := P.colinear_of_compactTangentIntertwining hA hK f hf
  have hn := atPoint_natural p (c := d) (d := c) f hi (1:ℂ)
  have he : atPoint p d 1 = 1 := by
    change LinearMap.tensorComponent p.toLinearMap ((1:ℂ) ⊗ₜ[ℂ] (1:B)) = 1
    simp only [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]
  rw [he,show f 1 = v from one_smul ℂ v] at hn
  exact hn

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- For the adjoint representation the infinitesimal condition is
commutation with the entire compact algebra. -/
theorem adjoint_fixed_of_commutes (Z : ℂ ⊗[ℝ] g)
    (hZ : ∀ X : P.k, ⁅Z,X.val⁆ = 0) (p : (B) →ₐ[ℂ] ℂ) :
    atPoint p P.adjoint Z = Z := by
  apply P.point_fixed_of_differential_zero hA hK
  intro D
  obtain ⟨Y,hY⟩ := P.compactTangentEquiv.surjective D
  have hy : P.inclusion D = Y.val := by
    rw [← hY]
    exact P.compactTangentEquiv_inclusion Y
  have hd : LinearMap.tensorComponent (tangentFunctional (B) D) (P.adjoint.coact Z) =
      ⁅P.inclusion D,Z⁆ := P.adjoint_differential D Z
  rw [hd,hy,← lie_skew,hZ,neg_zero]

end ClassicalFPP.CartanPair
