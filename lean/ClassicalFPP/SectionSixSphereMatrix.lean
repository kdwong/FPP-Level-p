import SharedGK.Modules.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic

/-! The real rank-one end and the half trace of its nilradical. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix.Sphere

variable {d : ℕ}

/-- The negative axis is the outer none. The distinguished positive
axis is the inner none, and the remaining d positive axes carry SO(d). -/
abbrev Index (d : ℕ) := Option (Option (Fin d))
abbrev Mat (d : ℕ) := Matrix (Index d) (Index d) ℂ

def boost (i : Option (Fin d)) : Mat d :=
  Matrix.single none (some i) 1 + Matrix.single (some i) none 1

def rotation (i : Fin d) : Mat d :=
  Matrix.single (some none) (some (some i)) 1 - Matrix.single (some (some i)) (some none) 1

def H (d : ℕ) : Mat d := boost none

def nil (i : Fin d) : Mat d := boost (some i) + rotation i

theorem bracket (i : Fin d) :
    H d * nil i - nil i * H d = nil i := by
  simp [H, nil, boost, rotation, add_mul, mul_add, mul_sub, sub_mul]
  abel

theorem nil_commute (i j : Fin d) : nil i * nil j = nil j * nil i := by
  by_cases h : i = j
  · rw [h]
  simp [nil, boost, rotation, add_mul, mul_add, mul_sub, sub_mul, h, Ne.symm h]

theorem nil_independent (d : ℕ) : LinearIndependent ℂ (nil (d := d)) := by
  rw [Fintype.linearIndependent_iff]
  intro f h i
  have he := congrArg (fun A : Mat d ↦ A none (some (some i))) h
  simpa [Matrix.sum_apply, nil, boost, rotation, Matrix.single_apply] using he

/-- The positive root subspace for the split Cartan generator. -/
def radical (d : ℕ) := Submodule.span ℂ (Set.range (nil (d := d)))

theorem bracket_radical (A : radical d) : H d * A.val - A.val * H d = A.val := by
  obtain ⟨a, ha⟩ := A
  change H d * a - a * H d = a
  induction ha using Submodule.span_induction with
  | mem a h => obtain ⟨i, rfl⟩ := h; exact bracket i
  | zero => simp
  | add a b _ _ ha hb =>
    rw [mul_add, add_mul, add_sub_add_comm, ha, hb]
  | smul c a _ ha =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ha]

def adjointH (d : ℕ) : Module.End ℂ (radical d) where
  toFun A := ⟨H d * A.val - A.val * H d, by rw [bracket_radical]; exact A.property⟩
  map_add' A B := by apply Subtype.ext; simp only [bracket_radical]
  map_smul' c A := by apply Subtype.ext; simp only [bracket_radical]; rfl

def halfTrace (d : ℕ) := (1 / 2 : ℂ) * LinearMap.trace ℂ (radical d) (adjointH d)

theorem halfTrace_eq (d : ℕ) : halfTrace d = (d : ℂ) / 2 := by
  let b : Basis (Fin d) ℂ (radical d) := Basis.span (nil_independent d)
  let _ : FiniteDimensional ℂ (radical d) := Module.Finite.of_basis b
  have he : adjointH d = LinearMap.id := LinearMap.ext fun A ↦ Subtype.ext (bracket_radical A)
  rw [halfTrace, he, LinearMap.trace_id, finrank_eq_card_basis b, Fintype.card_fin]
  ring

/-- A general noncompact direction in the real rank-one factor. -/
def direction (y : Option (Fin d) → ℂ) : Mat d :=
  y none • H d + ∑ i, y (some i) • boost (some i)

end ClassicalFPP.SectionSix.Sphere
