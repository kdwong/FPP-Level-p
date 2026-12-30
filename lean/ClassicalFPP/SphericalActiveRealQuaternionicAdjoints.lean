import ClassicalFPP.SphericalActiveBlockAdjoint
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ

/-- The ordinary transpose, viewed as a complex-linear map. -/
def orthogonalAdjoint : Small →ₗ[ℂ] Small where
  toFun := Matrix.transpose
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

theorem scalar_of_size_one (a : Matrix (Fin 1) (Fin 1) ℂ) :
    ∃ c : ℂ, a = c • 1 := by
  refine ⟨a 0 0,?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- The symplectic adjoint on a two-dimensional block is its adjugate. -/
def symplecticAdjoint : M →ₗ[ℂ] M where
  toFun := Matrix.adjugate
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two] <;> ring
  map_smul' z a := by
    simp [Matrix.adjugate_smul]

theorem symplecticAdjoint_one : symplecticAdjoint 1 = 1 := Matrix.adjugate_one

theorem symplecticAdjoint_involutive : Function.Involutive symplecticAdjoint := by
  intro a
  change a.adjugate.adjugate = a
  simp [Matrix.adjugate_adjugate']

theorem symplecticAdjoint_trace (a : M) :
    Matrix.trace (symplecticAdjoint a) = Matrix.trace a := by
  change Matrix.trace a.adjugate = _
  simp [Matrix.trace_fin_two,Matrix.adjugate_fin_two,add_comm]

theorem symplecticAdjoint_fixed (a : M) (h : symplecticAdjoint a = a) :
    ∃ c : ℂ, a = c • 1 := by
  change a.adjugate = a at h
  rw [Matrix.adjugate_fin_two] at h
  have hx (i j : Fin 2) := congrArg (fun b : M ↦ b i j) h
  have hp := hx 0 1
  have hq := hx 1 0
  have he := hx 0 0
  simp at hp hq he
  have hp' : a 0 1 = 0 := by linear_combination -hp / 2
  have hq' : a 1 0 = 0 := by linear_combination -hq / 2
  refine ⟨a 0 0,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hp',hq',he,Matrix.one_apply]

end ClassicalFPP.SectionNine.ActiveBlock
