import ClassicalFPP.SphericalActiveLeviProjection
import ClassicalFPP.SphericalMomentsLowerTrace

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

/-- Infinitesimal rotations on the active pair have zero diagonal character
on every summand, including those outside the pair. -/
theorem Supported.diagonal_generator {i : Fin n} {X : Full} (h : Supported i X)
    {E G : Small} (hg : compress i X = generator E G) :
    diagonal X = 0 := by
  have hz (a : J) : X a a = 0 := by
    by_contra hc
    obtain ⟨u, hu⟩ := (h a a hc).1
    apply hc
    rw [← hu, ← compress_apply i X u u, hg]
    cases u <;> rfl
  funext j
  change (∑ t : T, X (j,t) (j,t)) / (Fintype.card T : ℂ) = 0
  simp only [hz, Finset.sum_const_zero, zero_div]

/-- The Lie algebra acting on the adjacent subquotient is obtained by
compressing each commutator with a rotation on its two active blocks. -/
theorem Supported.bracket_generator {i : Fin n} {X : Full} (h : Supported i X)
    {E G : Small} (hg : compress i X = generator E G) (Y : Full) :
    compress i ⁅X,Y⁆ = generator E G * compress i Y - compress i Y * generator E G := by
  rw [h.compress_bracket, hg]

end ClassicalFPP.SectionNine.ActiveBlock
