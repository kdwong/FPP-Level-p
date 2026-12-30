import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.LinearCombination

/-! The two paired rotations and the split compression of X(u,f).
The standard isotropic plane is the graph of the identity. -/

noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

abbrev Two := Fin 2
abbrev Mat₂ := Matrix Two Two ℂ

def nullVector (θ : ℂ) : Two → ℂ := ![1, -θ]
def J₂ : Mat₂ := !![0, -1; 1, 0]

/-- The paired part of the noncompact upper block. -/
def pairedBlock (θ : ℂ) (f : Two → ℂ) : Mat₂ := vecMulVec (nullVector θ) f

def skewPart (B : Mat₂) := (1 / 2 : ℂ) • (B - Bᵀ)
def symmetricPart (B : Mat₂) := (1 / 2 : ℂ) • (B + Bᵀ)
def traceFree (B : Mat₂) := B - (B.trace / 2) • (1 : Mat₂)

/-- Subtraction of the compact pair (K,-K) gives the same operator
on both components of the graph. The common action is the Levi block. -/
theorem paired_decomposition (B : Mat₂) :
    (skewPart B)ᵀ = -skewPart B ∧ B - skewPart B = symmetricPart B ∧
      Bᵀ - (-skewPart B) = symmetricPart B := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;>
    simp [skewPart, symmetricPart] <;> ring

theorem paired_rotations {θ : ℂ} (hθ : θ * θ = -1) (f : Two → ℂ) :
    skewPart (pairedBlock θ f) =
      (-θ / 2 * (f 0 - θ * f 1)) • J₂ ∧
    (symmetricPart (pairedBlock θ f)).trace = f 0 - θ * f 1 := by
  have he : θ ^ 2 = -1 := by rw [sq, hθ]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [skewPart, pairedBlock, vecMulVec, nullVector, J₂] <;>
      ring_nf <;> rw [he] <;> ring
  simp [symmetricPart, trace, Fin.sum_univ_two, pairedBlock, vecMulVec, nullVector]
  ring

/-- In the Clifford sum the second spinor is θ times the first.
The sum of the trace-free diagonal contributions therefore vanishes
in any representation of the split Levi. -/
theorem paired_traceFree {θ : ℂ} (hθ : θ * θ = -1) :
    traceFree (symmetricPart (pairedBlock θ ![1, 0])) +
    θ • traceFree (symmetricPart (pairedBlock θ ![0, 1])) = 0 := by
  have he : θ ^ 2 = -1 := by rw [sq, hθ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceFree, symmetricPart, pairedBlock, vecMulVec, nullVector,
      trace, Fin.sum_univ_two] <;>
    ring_nf <;> rw [he] <;> ring

/-- On a residual axis the compact rotation has lower-left block
f uᵀ. Removing it kills the component transverse to the graph. -/
theorem residual_decomposition {R : Type} (θ : ℂ) (f : R → ℂ) :
    let B := vecMulVec (nullVector θ) f
    let K := Matrix.fromBlocks (0 : Mat₂) (-B) Bᵀ (0 : Matrix R R ℂ)
    Kᵀ = -K ∧ Bᵀ - K.toBlocks₂₁ = 0 := by
  dsimp
  constructor
  · ext (i | i) (j | j) <;> simp [vecMulVec, mul_comm]
  simp

/-- Half the trace on the nilradical. Its standard part consists of
2b-1 copies of the plane and the exterior square adds one trace. -/
def endDensity (n : ℕ) (A : Mat₂) : ℂ := ((∑ _ : Fin n, A.trace) + A.trace) / 2

theorem endDensity_eq {n b : ℕ} (hn : n + 1 = 2 * b) (A : Mat₂) :
    endDensity n A = (b : ℂ) * A.trace := by
  have he : (n : ℂ) + 1 = 2 * b := by exact_mod_cast hn
  simp only [endDensity, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination A.trace / 2 * he

end ClassicalFPP.SectionSeven
