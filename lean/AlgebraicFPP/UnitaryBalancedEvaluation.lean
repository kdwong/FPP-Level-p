import AlgebraicFPP.UnitaryStrictBorel
import AlgebraicFPP.UnitaryLowerBalanced
import AlgebraicFPP.BalancedDiagonalTrace

/-! The diagonal recurrence follows from the block Borel character. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V}
  {b : Fin d.length → Bool}

def realPart (f : V →ₗ[ℂ] ℂ) : V →ₗ[ℝ] ℝ where
  toFun v := (f v).re
  map_add' _ _ := by rw [map_add,Complex.add_re]
  map_smul' a v := by
    have he : f (a • v) = a • f v := (f.restrictScalars ℝ).map_smul a v
    rw [he,Complex.smul_re]
    rfl

/-- The determinant exponent of the definite row indicated by the sign. -/
def rowExponent (d : UnitaryBlockDatum p q) (k : Fin d.length)
    (b : Fin d.length → Bool) (s : ℂ) : ℂ :=
  (d.leviContent k : ℂ) + (((d.orient b).block k).orientationOffset : ℂ) * s

abbrev units (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) (s t : ℂ)
    (i j : Fin (r)) : Module.End ℂ V :=
  ρ (Q.definiteUnit k s t i j)

theorem balanced_evaluation (hb : (d.block k).topSize = (d.block k).bottomSize)
    {s : ℂ} (hs : s*s = 1) {a : ℝ}
    (ha : (((d.orient b).block k).orientationOffset : ℂ) * s = 1/2 - (a : ℂ))
    {f : V →ₗ[ℂ] ℂ} (hf : Q.BorelEvaluation ρ f) :
    BalancedTrace.Evaluation (Q.units k ρ (-s) s) (Q.units k ρ s s)
      (Q.units k ρ (-s) (-s)) (rowExponent d k b s) (realPart f)
        (d.block k).exponent a := by
  constructor
  · intro i j hij u
    let X := Q.definiteUnit k (-s) s i j + Q.definiteUnit k s s i j
    let Y : Q.borel := ⟨X.val,Q.triangular_definite k s i j hij⟩
    have h := hf X Y rfl u
    rw [Q.triangular_differential k hb s i j Y rfl] at h
    dsimp only [X] at h
    rw [map_add,LinearMap.add_apply,map_add] at h
    simp only [units,realPart,LinearMap.coe_mk,AddHom.coe_mk, ← Complex.add_re]
    rw [h]
    split
    · rename_i he
      let z : ℝ := (d.block k).exponent i + ((r - (i.val + 1) : ℕ) : ℝ) + a
      have he' : ((d.block k).exponent i : ℂ) + ((r - (i.val + 1) : ℕ) : ℂ) +
          ((d.leviContent k : ℂ) + 1/2) = (z : ℂ) + rowExponent d k b s := by
        unfold z rowExponent
        push_cast
        rw [ha]
        ring
      rw [he',add_mul,Complex.add_re,map_smul,smul_eq_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    · simp
  intro i j hji u
  obtain ⟨Y,hY,eY⟩ := Q.strict_definite k hs i j hji
  have h := hf _ Y hY u
  rw [eY,zero_mul,map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at h
  exact congrArg Complex.re h

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
