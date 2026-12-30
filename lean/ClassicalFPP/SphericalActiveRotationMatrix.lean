import ClassicalFPP.SphericalActiveRotations
import ClassicalFPP.SphericalActiveTotalProjection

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

/-- The off-diagonal rotation with upper-right block one half of E and
lower-left block minus one half of G. -/
def rotation (i : Fin n) (E G : Small) : Full :=
  Matrix.of fun a b ↦ if a.1 = i.castSucc ∧ b.1 = i.succ then
    (2 : ℂ)⁻¹ * E a.2 b.2
  else if a.1 = i.succ ∧ b.1 = i.castSucc then
    -((2 : ℂ)⁻¹ * G a.2 b.2)
  else 0

theorem rotation_entry (i : Fin n) (E G : Small) (j k : I) :
    entry (rotation i E G) j k =
      if j = i.castSucc ∧ k = i.succ then (2 : ℂ)⁻¹ • E
      else if j = i.succ ∧ k = i.castSucc then -((2 : ℂ)⁻¹ • G)
      else 0 := by
  ext a b
  simp only [entry,Matrix.submatrix_apply,rotation,Matrix.of_apply]
  by_cases h : j = i.castSucc ∧ k = i.succ
  · rw [if_pos h, if_pos h]
    rfl
  rw [if_neg h, if_neg h]
  by_cases g : j = i.succ ∧ k = i.castSucc
  · rw [if_pos g, if_pos g]
    rfl
  rw [if_neg g, if_neg g]
  rfl

theorem rotation_supported (i : Fin n) (E G : Small) : Supported i (rotation i E G) := by
  rintro ⟨a,t⟩ ⟨b,u⟩ h
  simp only [rotation,Matrix.of_apply] at h
  split at h
  next he =>
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨⟨.inl t,rfl⟩,⟨.inr u,rfl⟩⟩
  next =>
    split at h
    next he =>
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨⟨.inr t,rfl⟩,⟨.inl u,rfl⟩⟩
    · exact (h rfl).elim

theorem rotation_compress (i : Fin n) (E G : Small) :
    compress i (rotation i E G) = generator E G := by
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  ext a b
  cases a <;> cases b <;>
    simp [compress_apply,slot_left,slot_right,rotation,h,h.symm,generator,Matrix.fromBlocks]

end ClassicalFPP.SectionNine.ActiveBlock
