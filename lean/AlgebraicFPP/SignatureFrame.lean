import AlgebraicFPP.RotationKernel

/-! Coordinate frames in the orthogonal Lie algebra of each signature. -/

noncomputable section
open Matrix
open scoped Matrix Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 840000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrthogonalReflection
open SectionSix

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

local notation "N" => OrthogonalCompactIndex E I F K
local notation "D" => realOrthogonalSignatureMatrix E I F K
local notation "T" => signatureRotationMatrix E I F K
local notation "c" => signatureCompactWeight E I F K

variable (a : I → ℝ) (b : K → ℝ)

/-- Real coordinates in the zero summand of one compact factor. -/
abbrev ZeroRow (E : Type) {I : Type} (a : I → ℝ) :=
  CompactRowIndex E {i : I // a i = 0}

def rowInclusion : ZeroRow E a ↪ CompactRowIndex E I where
  toFun := Sum.map id (Sum.map Subtype.val Subtype.val)
  inj' := by
    rintro (i|i|i) (j|j|j) h <;> simp_all [Subtype.ext_iff]

theorem rowInclusion_zero (i : ZeroRow E a) :
    compactRowWeight E I a (rowInclusion E I a i) = 0 := by
  rcases i with i|i|i
  · rfl
  · exact i.property
  exact neg_eq_zero.mpr i.property

theorem mem_rowInclusion (i : CompactRowIndex E I)
    (hi : compactRowWeight E I a i = 0) : ∃ j, i = rowInclusion E I a j := by
  rcases i with i|i|i
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
  exact ⟨.inr (.inr ⟨i,neg_eq_zero.mp hi⟩),rfl⟩

def leftInclusion : ZeroRow E a ↪ (N) where
  toFun i := .inl (rowInclusion E I a i)
  inj' _ _ h := (rowInclusion E I a).injective (Sum.inl.inj h)

def rightInclusion : ZeroRow F b ↪ (N) where
  toFun i := .inr (rowInclusion F K b i)
  inj' _ _ h := (rowInclusion F K b).injective (Sum.inr.inj h)

local notation "u₀" => leftInclusion E I F K a
local notation "v₀" => rightInclusion E I F K b

theorem rotation_zero_columns {J : Type} [Fintype J] [DecidableEq J]
    (u : J ↪ (N)) (hu : ∀ i, (c) a b (u i) = 0) :
    (T) a b * columns u = 0 := by
  rw [rotation_kernel]
  intro n j hn
  have ne : n ≠ u j := by intro he; exact hn (he.symm ▸ hu j)
  simp [columns,ne]

/-- Real orthogonal coordinates adapted to the compact grading. -/
def signatureCoordinates : Coordinates (N) (ZeroRow E a) (ZeroRow F b) where
  form := D
  grading := (T) a b
  u := (u₀)
  v := (v₀)
  form_symm := by simp [realOrthogonalSignatureMatrix,fromBlocks_transpose]
  grading_skew := rotation_skew E I F K a b
  disjoint := by intro i j; simp [leftInclusion,rightInclusion]
  positive := by
    ext n i
    rw [mul_columns]
    rcases n with n|n <;> simp [realOrthogonalSignatureMatrix,fromBlocks,columns,
      leftInclusion,Matrix.one_apply]
  negative := by
    ext n i
    rw [mul_columns]
    rcases n with n|n <;> simp [realOrthogonalSignatureMatrix,fromBlocks,columns,
      rightInclusion,Matrix.one_apply]
  left_zero := rotation_zero_columns E I F K a b (u₀) (rowInclusion_zero E I a)
  right_zero := rotation_zero_columns E I F K a b (v₀) (rowInclusion_zero F K b)
  support := by
    intro J _ _ M hm n j hu hv
    apply (rotation_kernel E I F K a b M).mp hm
    intro hn
    rcases n with n|n
    · obtain ⟨i,he⟩ := mem_rowInclusion E I a n hn
      exact hu i (congrArg Sum.inl he)
    obtain ⟨i,he⟩ := mem_rowInclusion F K b n hn
    exact hv i (congrArg Sum.inr he)

end ClassicalFPP.OrthogonalReflection
