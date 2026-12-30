import ClassicalFPP.SphericalActiveDiagonalBlocks
import ClassicalFPP.SphericalActiveParabolic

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


open scoped ComplexConjugate

/-- Ordinary entrywise conjugation, used to separate the semilinear part
of a real structure. -/
def conjugateEntries (X : Full) : Full := X.map (starRingEnd ℂ)

theorem entries_involutive : Function.Involutive (conjugateEntries (n := n) (T := T)) := by
  intro X
  ext a b
  exact star_star _

theorem entries_add (X Y : Full) :
    conjugateEntries (X+Y) = conjugateEntries X + conjugateEntries Y := by
  ext a b
  exact map_add (starRingEnd ℂ) _ _

theorem entries_smul (a : ℂ) (X : Full) :
    conjugateEntries (a • X) = conj a • conjugateEntries X := by
  ext i j
  exact map_mul (starRingEnd ℂ) a (X i j)

theorem entries_lie (X Y : Full) :
    conjugateEntries ⁅X,Y⁆ = ⁅conjugateEntries X,conjugateEntries Y⁆ := by
  ext a b
  simp [Ring.lie_def,conjugateEntries,Matrix.mul_apply]

theorem entries_axis (j : I) :
    conjugateEntries (axis T j) = axis T j := by
  ext a b
  by_cases hab : a = b <;> by_cases haj : a.1 = j <;>
    simp [conjugateEntries,axis,Matrix.diagonal_apply,hab,haj]

theorem entries_triangular {X : Full} (h : X ∈ triangular n T) :
    conjugateEntries X ∈ triangular n T := by
  intro a b hab
  change conj (X a b) = 0
  rw [h a b hab,map_zero]

theorem entries_diagonal (X : Full) (j : I) :
    diagonal (conjugateEntries X) j = conj (diagonal X j) := by
  change (∑ t : T, conj (X (j,t) (j,t))) / (Fintype.card T : ℂ) =
    conj ((∑ t : T, X (j,t) (j,t)) / (Fintype.card T : ℂ))
  rw [map_div₀,map_sum,map_natCast]
end ClassicalFPP.SectionNine.ActiveBlock
