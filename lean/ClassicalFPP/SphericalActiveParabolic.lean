import ClassicalFPP.SphericalActiveColumns
import ClassicalFPP.MatrixSupportedLie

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


/-- Admissible matrix positions after coalescing heights i and i+1. -/
def permissible (i : Fin n) (a b : I) : Prop :=
  a ≤ b ∨ (a = i.succ ∧ b = i.castSucc)

theorem permissible_trans (i : Fin n) {a b c : I}
    (h : permissible i a b) (k : permissible i b c) : permissible i a c := by
  have hstep : i.succ.val = i.castSucc.val + 1 := rfl
  unfold permissible at *
  omega

/-- The standard minimal parabolic in the real and quaternionic matrix realizations. -/
def triangular (n : ℕ) (T : Type) [Fintype T] [DecidableEq T] :
    LieSubalgebra ℂ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ) :=
  matrixSupportedLie (fun a b ↦ a.1 ≤ b.1) (fun ⦃_ _ _⦄ h k ↦ h.trans k)

/-- The adjacent parabolic with just one extra lower block. -/
def adjacent (T : Type) [Fintype T] [DecidableEq T] (i : Fin n) :
    LieSubalgebra ℂ (Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ) :=
  matrixSupportedLie (fun a b ↦ permissible i a.1 b.1)
    (fun ⦃_ _ _⦄ h k ↦ permissible_trans i h k)

theorem triangular_le_adjacent (i : Fin n) : triangular n T ≤ adjacent T i := by
  intro X h a b hab
  exact h _ _ (fun h ↦ hab (.inl h))

theorem lower_vanishes (i : Fin n) {X : Full} (h : X ∈ triangular n T) :
    (compress i X).toBlocks₂₁ = 0 := by
  ext a b
  exact h (i.succ,a) (i.castSucc,b) (not_le_of_gt Fin.castSucc_lt_succ)

theorem triangular_of_lower (i : Fin n) {X : Full} (h : X ∈ adjacent T i)
    (h₀ : (compress i X).toBlocks₂₁ = 0) : X ∈ triangular n T := by
  rintro ⟨a,c⟩ ⟨b,d⟩ hab
  by_cases he : a = i.succ ∧ b = i.castSucc
  · rcases he with ⟨rfl,rfl⟩
    exact congrArg (fun Z : Small ↦ Z c d) h₀
  exact h (a,c) (b,d) (fun k ↦ k.elim hab he)

theorem triangular_single (a b : J) (h : a.1 ≤ b.1) :
    Matrix.single a b (1 : ℂ) ∈ triangular n T :=
  matrixSupportedLie_single _ _ a b h 1
end ClassicalFPP.SectionNine.ActiveBlock
