import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRegularTorus
import ClassicalFPP.SemisimpleBlockSpecialization
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The fixed eigenvalue criterion on a connected algebraic group. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 490000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule TauCeti.Comodule WithConv CompactFactor SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
local notation "𝔤" => AlgebraicGroupLieAlgebra ℂ A
local notation "U" => UniversalEnvelopingAlgebra ℂ (𝔤)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ε" => (Coalgebra.counit : A →ₗ[ℂ] ℂ)
local notation "Δ" => (Coalgebra.comul : A →ₗ[ℂ] A ⊗[ℂ] A)
local notation "sw" => TensorProduct.comm ℂ A A
local notation "reg" => (inferInstance : TauCeti.Comodule ℂ A A)


variable {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : TauCeti.Comodule ℂ A V)

/-- The regular function taking the value det(1 - g) on a representation. -/
def fixedDet : A :=
  letI := c
  (1 - coefficientMatrix (C := A) (Module.finBasis ℂ V)).det

theorem fixedDet_eval (p : A →ₐ[ℂ] ℂ) :
    p (fixedDet c) = LinearMap.det (1 - atPoint p c) := by
  let _ := c
  let b := Module.finBasis ℂ V
  rw [fixedDet,AlgHom.map_det,map_sub,map_one]
  change (1 - pointMatrix b p).det = _
  rw [pointMatrix_toMatrix,←LinearMap.det_toMatrix b,map_sub,LinearMap.toMatrix_one]

theorem fixedDet_central : Central (fixedDet c) := by
  let _ := c
  let b := Module.finBasis ℂ V
  intro p q
  simp only [fixedDet,AlgHom.map_det,map_sub,map_one]
  change (1 - pointMatrix b (p*q).ofConv).det = (1 - pointMatrix b (q*p).ofConv).det
  rw [pointMatrix_mul,pointMatrix_mul,Matrix.det_one_sub_mul_comm]

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B] [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hs : AlgebraicPointsSeparate A) (hc : ∀ a : A, a*a = a → a = 0 ∨ a = 1)
  (r : A →ₐc[ℂ] B) (hr : Regular r) (hb : AlgebraicPointsSeparate B)

include hs hc hr hb in
theorem scalar_on_fixed {v : V} (hv : v ≠ 0)
    (h : ∀ p : B →ₐ[ℂ] ℂ, atPoint (p.comp r.toAlgHom) c v = v)
    {p : A →ₐ[ℂ] ℂ} {z : ℂ} (hp : ∀ w, atPoint p c w = z • w) : z = 1 := by
  have he : r (fixedDet c) = 0 := by
    apply hb
    intro q
    rw [map_zero]
    change (q.comp r.toAlgHom) (fixedDet c) = 0
    rw [fixedDet_eval,LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hz
    apply hv
    have hh : v ∈ LinearMap.ker (1 - atPoint (q.comp r.toAlgHom) c) := by
      rw [LinearMap.mem_ker,LinearMap.sub_apply,End.one_apply,h q,sub_self]
    rw [hz] at hh
    exact hh
  have hh := (fixedDet_central c).zero_of_restriction hs hc r hr he
  have hx : atPoint p c = z • (1 : End ℂ V) := LinearMap.ext hp
  have hy := congrArg p hh
  rw [fixedDet_eval,map_zero,hx,show (1 : End ℂ V) - z • (1 : End ℂ V) = (1-z) • (1 : End ℂ V) by rw [sub_smul,one_smul],LinearMap.det_smul,
    map_one,mul_one] at hy
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hy)).symm

#print axioms scalar_on_fixed
end ClassicalFPP.ABPTV.InvariantDifferentials
