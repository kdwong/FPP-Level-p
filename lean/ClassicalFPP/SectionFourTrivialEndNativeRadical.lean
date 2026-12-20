import ClassicalFPP.SplitSymplecticEndAdjointTrace
import ClassicalFPP.SectionFourLemma47ParabolicTangent
import ClassicalFPP.SectionFourTrivialEndSymplecticBlock

/-! The symplectic end radical in the original split basis. -/

noncomputable section

open Matrix LieAlgebra
open scoped Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I] (i : I)

local notation "Ax" => I ⊕ I
local notation "V" => Ax → ℂ
local notation "M" => Matrix Ax Ax ℂ
local notation "sp" => LieAlgebra.Symplectic.sp I ℂ
local notation "p" => (Sum.inl i : Ax)
local notation "q" => (Sum.inr i : Ax)

/-- The active split line in the original symplectic basis. -/
def nativeEndLine : V := Pi.single p 1

/-- The hyperplane orthogonal to the active split line. -/
abbrev nativeEndPerp : Submodule ℂ V := LinearMap.ker (LinearMap.proj q)

/-- The matrix entries of the positive radical when one positive grade
and its negative are merged with the zero grade. -/
def nativeEndRootSupport (a b : Ax) : Prop := (a = p ∧ b ≠ p) ∨ (b = q ∧ a ≠ q)

/-- The rank-two symplectic matrix attached to a vector and the active split line. -/
def nativeEndNilpotent : V →ₗ[ℂ] M where
  toFun u := (vecMulVec u (nativeEndLine i) + vecMulVec (nativeEndLine i) u) * Matrix.J I ℂ
  map_add' u v := by
    simp only [add_vecMulVec, vecMulVec_add, Matrix.add_mul]
    abel
  map_smul' c u := by
    simp only [smul_vecMulVec, vecMulVec_smul, ← smul_add, smul_mul_assoc, RingHom.id_apply]

private theorem nativeEndNilpotent_mem_symplectic (u : V) : nativeEndNilpotent i u ∈ sp := by
  change nativeEndNilpotent i u ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ)
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  let S := vecMulVec u (nativeEndLine i) + vecMulVec (nativeEndLine i) u
  change (S * Matrix.J I ℂ).transpose * Matrix.J I ℂ = Matrix.J I ℂ * -(S * Matrix.J I ℂ)
  have hS : S.transpose = S := by
    simp [S, Matrix.transpose_vecMulVec, add_comm]
  rw [Matrix.transpose_mul, hS, Matrix.J_transpose]
  noncomm_ring

/-- The nilpotent matrix belongs to the symplectic Lie algebra. -/
def nativeEndNilpotentLie : V →ₗ[ℂ] sp :=
  (nativeEndNilpotent i).codRestrict (sp).toSubmodule (nativeEndNilpotent_mem_symplectic i)

private theorem nativeEndNilpotent_blocks (u : V) :
    nativeEndNilpotent i u =
      Matrix.fromBlocks
        (fun a b ↦ if a = i then u (.inr b) else 0)
        (fun a b ↦ -(if b = i then u (.inl a) else 0) - (if a = i then u (.inl b) else 0))
        0 (fun a b ↦ -(if b = i then u (.inr a) else 0)) := by
  change (_ * Matrix.fromBlocks 0 (-1) 1 0 : M) = _
  have hsum : vecMulVec u (nativeEndLine i) + vecMulVec (nativeEndLine i) u =
      Matrix.fromBlocks
        (fun a b ↦ (if b = i then u (.inl a) else 0) + (if a = i then u (.inl b) else 0))
        (fun a b ↦ if a = i then u (.inr b) else 0)
        (fun a b ↦ if b = i then u (.inr a) else 0) 0 := by
    ext (a | a) (b | b) <;>
      by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp [nativeEndLine, Matrix.vecMulVec, Matrix.fromBlocks, Pi.single_apply, ha, hb]
  rw [hsum, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add,
    neg_zero]
  congr 1
  ext a b
  simp [sub_eq_add_neg, add_comm]

private theorem nativeEndNilpotent_entry_inl_inl (u : V) (a b : I) :
    nativeEndNilpotent i u (.inl a) (.inl b) = if a = i then u (.inr b) else 0 := by
  rw [nativeEndNilpotent_blocks]
  rfl

private theorem nativeEndNilpotent_entry_inl_inr (u : V) (a b : I) :
    nativeEndNilpotent i u (.inl a) (.inr b) =
      -(if b = i then u (.inl a) else 0) - (if a = i then u (.inl b) else 0) := by
  rw [nativeEndNilpotent_blocks]
  rfl

private theorem nativeEndNilpotent_entry_inr_inr (u : V) (a b : I) :
    nativeEndNilpotent i u (.inr a) (.inr b) = -(if b = i then u (.inr a) else 0) := by
  rw [nativeEndNilpotent_blocks]
  rfl

/-- On the symplectic hyperplane the rank-two matrix has exactly the
allowed types of entries of the native radical. -/
theorem nativeEndNilpotent_support (u : nativeEndPerp i) (a b : Ax)
    (h : nativeEndNilpotent i u.val a b ≠ 0) : nativeEndRootSupport i a b := by
  have hu : u.val q = 0 := u.property
  rw [nativeEndNilpotent_blocks] at h
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [Matrix.fromBlocks, Matrix.zero_apply] at h
  · by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp_all [nativeEndRootSupport]
  · by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp_all [nativeEndRootSupport]
  · exact (h rfl).elim
  · by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp_all [nativeEndRootSupport]

private theorem nativeEndNilpotent_injective : Function.Injective (nativeEndNilpotent i) := by
  intro u v huv
  funext a
  rcases a with a | a
  · have he := congrArg (fun Y : M ↦ Y (.inl a) q) huv
    rw [nativeEndNilpotent_entry_inl_inr, nativeEndNilpotent_entry_inl_inr] at he
    by_cases ha : a = i
    · subst a
      simp only [if_true] at he
      linear_combination (-1 / 2 : ℂ) * he
    · simpa [ha] using he
  · have he := congrArg (fun Y : M ↦ Y (.inr a) q) huv
    rw [nativeEndNilpotent_entry_inr_inr, nativeEndNilpotent_entry_inr_inr] at he
    simpa using he

/-- Every symplectic matrix with native end support has a unique vector
parameter in the orthogonal hyperplane of the active line. -/
theorem exists_nativeEndNilpotent_of_support (Y : sp)
    (hY : ∀ a b, Y.val a b ≠ 0 → nativeEndRootSupport i a b) :
    ∃ u : nativeEndPerp i, nativeEndNilpotentLie i u.val = Y := by
  let u : V := Sum.elim (fun a ↦ if a = i then -Y.val p q / 2 else -Y.val (.inl a) q)
    (fun a ↦ -Y.val (.inr a) q)
  have hu : u q = 0 := by
    change -Y.val q q = 0
    rw [neg_eq_zero]
    by_contra hn
    simpa [nativeEndRootSupport] using hY q q hn
  have hY₀ (a b : Ax) (h : ¬nativeEndRootSupport i a b) : Y.val a b = 0 := by
    by_contra hn
    exact h (hY a b hn)
  refine ⟨⟨u, hu⟩, ?_⟩
  have hD := Y.property
  rw [← Matrix.fromBlocks_toBlocks Y.val, ClassicalFPP.SectionFour.fromBlocks_mem_sp] at hD
  have h11 (a b : I) : Y.val (.inl a) (.inl b) = -Y.val (.inr b) (.inr a) := by
    have h := congrArg (fun A : Matrix I I ℂ ↦ A b a) hD.1
    change Y.val (.inr b) (.inr a) = -Y.val (.inl a) (.inl b) at h
    linear_combination h
  have h12 (a b : I) : Y.val (.inl a) (.inr b) = Y.val (.inl b) (.inr a) := by
    have h := congrArg (fun A : Matrix I I ℂ ↦ A a b) hD.2.1
    exact h.symm
  apply Subtype.ext
  change nativeEndNilpotent i u = Y.val
  ext (a | a) (b | b)
  · rw [nativeEndNilpotent_entry_inl_inl]
    by_cases h : a = i
    · subst a
      simpa [u] using (h11 i b).symm
    · rw [if_neg h, hY₀]
      simp [nativeEndRootSupport, h]
  · rw [nativeEndNilpotent_entry_inl_inr]
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst a; subst b
      simp only [if_true, u, Sum.elim_inl]
      ring
    · subst a
      simpa [u, hb] using (h12 i b).symm
    · subst b
      simp [u, ha]
    · rw [if_neg ha, if_neg hb, neg_zero, sub_zero, hY₀]
      simp [nativeEndRootSupport, ha, hb]
  · rw [nativeEndNilpotent_blocks]
    change (0 : ℂ) = Y.val (.inr a) (.inl b)
    rw [hY₀]
    simp [nativeEndRootSupport]
  · rw [nativeEndNilpotent_entry_inr_inr]
    by_cases hb : b = i
    · subst b
      simp [u]
    · rw [if_neg hb, neg_zero, hY₀]
      simp [nativeEndRootSupport, hb]

/-- The native end radical as a linear subspace of the symplectic Lie algebra. -/
def nativeEndRadical : Submodule ℂ sp := LinearMap.range
  ((nativeEndNilpotentLie i).comp (nativeEndPerp i).subtype)

theorem mem_nativeEndRadical (X : sp) : X ∈ nativeEndRadical i ↔
    ∀ a b, X.val a b ≠ 0 → nativeEndRootSupport i a b := by
  constructor
  · rintro ⟨u, rfl⟩ a b h
    exact nativeEndNilpotent_support i u a b h
  · intro hX
    obtain ⟨u, hu⟩ := exists_nativeEndNilpotent_of_support i X hX
    exact ⟨u, hu⟩

/-- The native end radical is parametrized by the original perpendicular hyperplane. -/
def nativeEndRadicalEquiv : nativeEndPerp i ≃ₗ[ℂ] nativeEndRadical i :=
  LinearEquiv.ofInjective ((nativeEndNilpotentLie i).comp (nativeEndPerp i).subtype)
    (fun _ _ h ↦ Subtype.ext (nativeEndNilpotent_injective i (congrArg Subtype.val h)))

theorem nativeEndRadicalEquiv_apply (u : nativeEndPerp i) :
    (nativeEndRadicalEquiv i u : sp) = nativeEndNilpotentLie i u.val := rfl

end ClassicalFPP.SplitSymplecticEnd
