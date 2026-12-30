import ClassicalFPP.SphericalActiveSums
import ClassicalFPP.SphericalActiveMatrixTrace
import ClassicalFPP.SphericalActiveTraceless
import ClassicalFPP.SphericalMomentsDiagonalGrading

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


open SphericalMoments

theorem Supported.trace_compress {i : Fin n} {X : Full} (h : Supported i X) :
    Matrix.trace X = Matrix.trace (compress i X) := by
  apply sum_slot i (fun j ↦ X j j)
  intro j hj
  exact Classical.byContradiction fun hn ↦ hj (h j j hn).1

variable [Nonempty T] {i : Fin n} {H : Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ}

/-- The scalar correction in the Killing form vanishes for the grading
element. It therefore pairs equivariantly with every matrix. -/
theorem grading_trace_pair (e : (Full) ≃ₗ⁅ℂ⁆ (Full))
    (h : Supported i H) (he : Supported i (e H)) (hh : compress i H = diagonalGrading T)
    (Y : Full) :
    Matrix.trace (compress i (e Y) * compress i (e H)) =
      Matrix.trace (compress i Y * diagonalGrading T) := by
  have h0 : Matrix.trace H = 0 := by rw [h.trace_compress,hh,diagonalGrading_trace]
  have h0' : Matrix.trace (e H) = 0 := by
    obtain ⟨c,hc⟩ := trace_multiple e.toLieHom
    exact (hc H).trans (by rw [h0,zero_mul])
  rw [← he.trace_right,← hh,← h.trace_right]
  exact trace_pair_of_automorphism e H Y h0 h0'

theorem grading_traces (e : (Full) ≃ₗ⁅ℂ⁆ (Full))
    (h : Supported i H) (he : Supported i (e H)) (hh : compress i H = diagonalGrading T) :
    Matrix.trace (compress i (e H)) = 0 ∧
    Matrix.trace (compress i (e H) * compress i (e H)) = Matrix.trace (1 : PairMat) := by
  constructor
  · obtain ⟨c,hc⟩ := trace_multiple e.toLieHom
    rw [← he.trace_compress]
    exact (hc H).trans (by rw [h.trace_compress,hh,diagonalGrading_trace,zero_mul])
  · rw [grading_trace_pair e h he hh H,hh,diagonalGrading_square]

/-- The original upper diagonal entry is read off from the invariant
pairing with the grading, together with the conserved trace of the pair. -/
theorem grading_trace_upper (e : (Full) ≃ₗ⁅ℂ⁆ (Full))
    (h : Supported i H) (he : Supported i (e H)) (hh : compress i H = diagonalGrading T)
    (Y : Full) (ht : Matrix.trace (compress i (e Y)) = Matrix.trace (compress i Y)) :
    Matrix.trace (compress i (e Y) * compress i (e H)) + Matrix.trace (compress i (e Y)) =
      2 * (Fintype.card T : ℂ) * diagonal Y i.castSucc := by
  rw [grading_trace_pair e h he hh Y,ht,trace_diagonalGrading,← upper_trace i]
  have hn : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

end ClassicalFPP.SectionNine.ActiveBlock
