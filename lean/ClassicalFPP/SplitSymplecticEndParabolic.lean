import ClassicalFPP.SplitSymplecticEndEvaluation
import Mathlib.Algebra.Lie.Classical

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "sp" => LieAlgebra.Symplectic.sp I ℂ

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The isotropic line defining the maximal parabolic in the compact Cartan coordinates. -/
def endLine (i : I) : I ⊕ I → ℂ := Sum.elim (Pi.single i 1) (Pi.single i 1)

/-- The complexified compact general linear block. -/
def compactBlock (a : Matrix I I ℂ) : M := fromBlocks a 0 0 (-a.transpose)

def upperRight (s : Matrix I I ℂ) : M := fromBlocks 0 ((2 : ℂ) • s) 0 0

/-- The parabolic component $Y+W_Y$ in the compact-picture differentiation formula. -/
def endParabolicPart (i : I) (s : Matrix I I ℂ) : M :=
  upperRight s + compactBlock (endCompactPart i s)

theorem compactBlock_mem_symplectic (a : Matrix I I ℂ) : compactBlock a ∈ sp := by
  change compactBlock a ∈ skewAdjointMatricesSubmodule (J I ℂ)
  rw [mem_skewAdjointMatricesSubmodule]
  change (compactBlock a).transpose * J I ℂ = J I ℂ * -(compactBlock a)
  simp [compactBlock, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]

theorem upperRight_mem_symplectic (s : Matrix I I ℂ) (hs : s.IsSymm) : upperRight s ∈ sp := by
  change upperRight s ∈ skewAdjointMatricesSubmodule (J I ℂ)
  rw [mem_skewAdjointMatricesSubmodule]
  change (upperRight s).transpose * J I ℂ = J I ℂ * -(upperRight s)
  simp [upperRight, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, hs.eq]

theorem endParabolicPart_mem_symplectic (i : I) (s : Matrix I I ℂ) (hs : s.IsSymm) :
    endParabolicPart i s ∈ sp :=
  (sp).add_mem (upperRight_mem_symplectic s hs) (compactBlock_mem_symplectic _)

/-- The actual parabolic matrix acts on its invariant line by $s_{ii}$. -/
theorem endParabolicPart_line (i : I) (s : Matrix I I ℂ) (hs : s.IsSymm) :
    endParabolicPart i s *ᵥ endLine i = s i i • endLine i := by
  funext j
  cases j <;>
    simp [endParabolicPart, upperRight, compactBlock, endLine, Matrix.mulVec,
      dotProduct, endCompactPart, Pi.single_apply, mul_ite, hs.apply] <;> split_ifs <;> ring

private theorem endLine_commutator_zero (i : I) (a b : M) (x y : ℂ)
    (ha : a *ᵥ endLine i = x • endLine i) (hb : b *ᵥ endLine i = y • endLine i) :
    ⁅a, b⁆ *ᵥ endLine i = 0 := by
  simp only [Ring.lie_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_smul, ha, hb, smul_smul]
  rw [mul_comm y x, sub_self]

/-- The symplectic stabilizer of the isotropic line defining the end parabolic. -/
def endLineStabilizer (i : I) : LieSubalgebra ℂ M where
  carrier := {a | a ∈ sp ∧ ∃ x : ℂ, a *ᵥ endLine i = x • endLine i}
  zero_mem' := ⟨(sp).zero_mem, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, x, hx⟩ ⟨hb, y, hy⟩
    exact ⟨(sp).add_mem ha hb, x + y, by rw [Matrix.add_mulVec, hx, hy, add_smul]⟩
  smul_mem' := by
    rintro c a ⟨ha, x, hx⟩
    exact ⟨(sp).smul_mem c ha, c * x, by rw [Matrix.smul_mulVec, hx, smul_smul]⟩
  lie_mem' := by
    rintro a b ⟨ha, x, hx⟩ ⟨hb, y, hy⟩
    exact ⟨(sp).lie_mem ha hb, 0, by simpa using endLine_commutator_zero i a b x y hx hy⟩

/-- The infinitesimal character of the active line. -/
def endLineCharacter (i : I) : endLineStabilizer i →ₗ⁅ℂ⁆ ℂ where
  toFun a := (a.val *ᵥ endLine i) (.inl i)
  map_add' a b := by simp [Matrix.add_mulVec]
  map_smul' c a := by simp [Matrix.smul_mulVec]
  map_lie' := by
    intro a b
    obtain ⟨x, hx⟩ := a.property.2
    obtain ⟨y, hy⟩ := b.property.2
    have h := congrFun (endLine_commutator_zero i a.val b.val x y hx hy) (.inl i)
    change (⁅a.val, b.val⁆ *ᵥ endLine i) (.inl i) =
      ⁅(a.val *ᵥ endLine i) (.inl i), (b.val *ᵥ endLine i) (.inl i)⁆
    simpa [Ring.lie_def, mul_comm] using h

theorem endLineCharacter_eq (i : I) (a : endLineStabilizer i) (x : ℂ)
    (h : a.val *ᵥ endLine i = x • endLine i) : endLineCharacter i a = x := by
  simpa [endLineCharacter, endLine] using congrFun h (.inl i)

theorem endParabolicPart_mem_stabilizer (i : I) (s : Matrix I I ℂ) (hs : s.IsSymm) :
    endParabolicPart i s ∈ endLineStabilizer i :=
  ⟨endParabolicPart_mem_symplectic i s hs, s i i, endParabolicPart_line i s hs⟩

theorem endParabolicPart_character (i : I) (s : Matrix I I ℂ) (hs : s.IsSymm) :
    endLineCharacter i ⟨endParabolicPart i s, endParabolicPart_mem_stabilizer i s hs⟩ = s i i :=
  endLineCharacter_eq i _ _ (endParabolicPart_line i s hs)

/-- The inclusion of the complementary symplectic coordinates. -/
def residualIndex (i : I) : {j : I // j ≠ i} ⊕ {j : I // j ≠ i} → I ⊕ I :=
  Sum.map Subtype.val Subtype.val

omit [Fintype I] in
/-- The derived-Levi component is precisely the upper-right block on the
complementary coordinates, as used in Lemma 4.8. -/
theorem endParabolicPart_residual (i : I) (s : Matrix I I ℂ) :
    (endParabolicPart i s).submatrix (residualIndex i) (residualIndex i) =
      upperRight (s.submatrix (fun j : {j : I // j ≠ i} => j.val) (fun j => j.val)) := by
  apply Matrix.ext
  intro a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [residualIndex, endParabolicPart, upperRight, compactBlock, endCompactPart,
      Matrix.submatrix_apply, a.property, b.property]

end ClassicalFPP.SplitSymplecticEnd
