import ClassicalFPP.SectionSixSignatureMatrices
import AlgebraicFPP.SignatureFrame
import AlgebraicFPP.FrameAxis
import AlgebraicFPP.PlaneReflection

/-! Choosing a real axis in the larger zero summand. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrthogonalReflection
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

local notation "𝔤₀" => SignatureRealLieAlgebra E I F K
local notation "𝔤" => ℂ ⊗[ℝ] (𝔤₀)
local notation "N" => OrthogonalCompactIndex E I F K
local notation "u" => firstAxis E I F K

local notation "D₀" => realOrthogonalSignatureMatrix E I F K
local notation "T₀" => signatureRotationMatrix E I F K

/-- The sign σ specifies the strictly larger zero subsummand,
positive for the first row and negative for the second row. -/
def Larger {I K : Type} [Fintype I] [Fintype K] (σ : ℝ) (a : I → ℝ) (b : K → ℝ) : Prop :=
  (σ = 1 ∧ Fintype.card {j // b j = 0} < Fintype.card {i // a i = 0}) ∨
  (σ = -1 ∧ Fintype.card {i // a i = 0} < Fintype.card {j // b j = 0})

variable (σ : ℝ) (a : I → ℝ) (b : K → ℝ)

theorem Larger.congr {a' : I → ℝ} {b' : K → ℝ} (hl : Larger σ a b)
    (ha : ∀ i, a i = 0 ↔ a' i = 0) (hb : ∀ k, b k = 0 ↔ b' k = 0) :
    Larger σ a' b' := by
  unfold Larger at *
  have e : {i // a i = 0} ≃ {i // a' i = 0} := Equiv.subtypeEquiv (Equiv.refl I) ha
  have f : {k // b k = 0} ≃ {k // b' k = 0} := Equiv.subtypeEquiv (Equiv.refl K) hb
  rw [Fintype.card_congr e,Fintype.card_congr f] at hl
  exact hl

theorem Larger.form {J M : Type} [Fintype J] [DecidableEq J] [Fintype M] [DecidableEq M]
    (hl : Larger σ a b) (A : Frame (N) J M) (h : A.form = σ • (D₀)) :
    A.form = (D₀) ∨ A.form = -(D₀) := by
  rcases hl with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl (by rwa [one_smul] at h)
  exact Or.inr (by rwa [neg_smul,one_smul] at h)

variable [IsEmpty E] [IsEmpty F]

theorem zero_frame (hl : Larger σ a b) :
    ∃ (J M : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype M) (_ : DecidableEq M)
      (A : Frame (N) J M) (i : J) (p : I ⊕ K),
      A.form = σ • (D₀) ∧ A.grading = (T₀) a b ∧ Fintype.card M < Fintype.card J ∧
        A.reflection i = axisFlip ((u) p) := by
  let C := signatureCoordinates E I F K a b
  rcases hl with ⟨rfl,h⟩|⟨rfl,h⟩
  · obtain ⟨j⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt h)
    let i : ZeroRow E a := .inr (.inl j)
    refine ⟨ZeroRow E a,ZeroRow F b,_,_,_,_,C.frame,i,.inl j.val,?_,rfl,?_,C.reflection_eq i⟩
    · rw [one_smul]; rfl
    simp only [ZeroRow,CompactRowIndex,Fintype.card_sum,Fintype.card_eq_zero]
    omega
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt h)
  let i : ZeroRow F b := .inr (.inl j)
  refine ⟨ZeroRow F b,ZeroRow E a,_,_,_,_,C.swap.frame,i,.inr j.val,?_,rfl,?_,
    C.swap.reflection_eq i⟩
  · rw [neg_smul,one_smul]; rfl
  simp only [ZeroRow,CompactRowIndex,Fintype.card_sum,Fintype.card_eq_zero]
  omega

end ClassicalFPP.OrthogonalReflection
