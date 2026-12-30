import ClassicalFPP.SphericalActiveRotationMatrix
import ClassicalFPP.SphericalMomentsQuaternionBasis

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

/-- The elementary rotation is skew under the involution interchanging the
two off-diagonal blocks and applying the given adjoint to each block. -/
theorem rotation_skew (s : Small → Small)
    (h0 : s 0 = 0) (hs : ∀ (z : ℂ) X, s (z • X) = z • s X)
    (i : Fin n) (E G : Small) (he : s E = G) (hg : s G = E) (j k : I) :
    s (entry (rotation i E G) j k) = -entry (rotation i E G) k j := by
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [rotation_entry,rotation_entry]
  by_cases h₁ : j = i.castSucc ∧ k = i.succ
  · obtain ⟨rfl,rfl⟩ := h₁
    simp [h,h.symm,hs,he]
  by_cases h₂ : j = i.succ ∧ k = i.castSucc
  · obtain ⟨rfl,rfl⟩ := h₂
    simp only [h,h.symm,not_false_eq_true,eq_self_iff_true,and_self,if_true,if_false,
      false_and,true_and]
    rw [← neg_smul,hs,hg,neg_smul]
  have h₃ : ¬(k = i.castSucc ∧ j = i.succ) := fun h' ↦ h₂ h'.symm
  have h₄ : ¬(k = i.succ ∧ j = i.castSucc) := fun h' ↦ h₁ h'.symm
  rw [if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₄,h0,neg_zero]

theorem real_rotation_skew (i : Fin n) (j k : I) :
    (entry (rotation i (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) j k)ᵀ =
      -entry (rotation i (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) k j :=
  rotation_skew Matrix.transpose (by simp) (fun _ _ ↦ rfl) i 1 1
    Matrix.transpose_one Matrix.transpose_one j k

theorem quaternionic_rotation_skew (i : Fin n) (a : Fin 4) (j k : I) :
    (entry (rotation i (quaternionUnit a) (quaternionUnit a).adjugate) j k).adjugate =
      -entry (rotation i (quaternionUnit a) (quaternionUnit a).adjugate) k j := by
  refine rotation_skew Matrix.adjugate Matrix.adjugate_zero ?_ i
    (quaternionUnit a) (quaternionUnit a).adjugate rfl ?_ j k
  · intro z X
    rw [Matrix.adjugate_smul]
    simp
  · simp [Matrix.adjugate_adjugate']

end ClassicalFPP.SectionNine.ActiveBlock
