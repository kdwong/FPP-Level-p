import ClassicalFPP.LorentzRankOne
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

open Matrix LieAlgebra

namespace ClassicalFPP.LorentzRankOne

variable {I : Type*} [Fintype I] [DecidableEq I]

attribute [local instance] LieRing.ofAssociativeRing

private theorem single_mul_entry {J : Type*} [Fintype J] [DecidableEq J]
    (r s a b : J) (A : Matrix J J ℝ) :
    (Matrix.single r s (1 : ℝ) * A) a b = if a = r then A s b else 0 := by
  by_cases h : a = r
  · subst a; simp
  · simp [Matrix.single_mul_apply_of_ne, h]

private theorem mul_single_entry {J : Type*} [Fintype J] [DecidableEq J]
    (r s a b : J) (A : Matrix J J ℝ) :
    (A * Matrix.single r s (1 : ℝ)) a b = if b = s then A a r else 0 := by
  by_cases h : b = s
  · subst b; simp
  · simp [Matrix.mul_single_apply_of_ne, h]

private theorem skew_entries {A : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ}
    (hA : A ∈ Orthogonal.so' I Unit ℝ) :
    (∀ a b, A (.inl a) (.inl b) = -A (.inl b) (.inl a)) ∧
      (∀ a, A (.inr ()) (.inl a) = A (.inl a) (.inr ())) ∧ A (.inr ()) (.inr ()) = 0 := by
  rw [Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule] at hA
  change Aᵀ * Orthogonal.indefiniteDiagonal I Unit ℝ =
    Orthogonal.indefiniteDiagonal I Unit ℝ * -A at hA
  have h (a b : I ⊕ Unit) := congrFun (congrFun hA a) b
  simp only [Orthogonal.indefiniteDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.transpose_apply, Matrix.neg_apply] at h
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_, ?_⟩
  · simpa using h (.inl b) (.inl a)
  · have ha := h (.inl a) (.inr ())
    simpa using ha
  · have ht := h (.inr ()) (.inr ())
    simp only [Sum.elim_inr, neg_mul, one_mul, mul_neg, neg_neg] at ht
    linarith

/-- The matrix with spatial part $e_i v^{\mathsf T}-v e_i^{\mathsf T}$ and boost part $v$. -/
def rootMatrix (i : I) : (I → ℝ) →ₗ[ℝ] Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ where
  toFun v := Matrix.fromBlocks
    (fun a b ↦ (Pi.single i 1 : I → ℝ) a * v b - v a * (Pi.single i 1 : I → ℝ) b)
    (fun a _ ↦ v a) (fun _ b ↦ v b) 0
  map_add' v w := by ext (a | a) (b | b) <;> simp [Matrix.fromBlocks] <;> ring
  map_smul' z v := by ext (a | a) (b | b) <;> simp [Matrix.fromBlocks] <;> ring

theorem rootMatrix_mem (i : I) (v : I → ℝ) : rootMatrix i v ∈ Orthogonal.so' I Unit ℝ := by
  rw [Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (rootMatrix i v)ᵀ * Orthogonal.indefiniteDiagonal I Unit ℝ =
    Orthogonal.indefiniteDiagonal I Unit ℝ * -(rootMatrix i v)
  ext (a | a) (b | b) <;>
    simp [rootMatrix, Matrix.fromBlocks, Orthogonal.indefiniteDiagonal,
      Matrix.mul_diagonal, Matrix.diagonal_mul] <;> ring

theorem boost_bracket_entry (i : I) (A : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ) (a b : I ⊕ Unit) :
      ⁅boost i, A⁆ a b =
        (if a = .inl i then A (.inr ()) b else 0) +
        (if a = .inr () then A (.inl i) b else 0) -
        ((if b = .inr () then A a (.inl i) else 0) +
        (if b = .inl i then A a (.inr ()) else 0)) := by
  simp only [Ring.lie_def, boost, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply,
    Matrix.sub_apply, single_mul_entry, mul_single_entry]

/-- The positive restricted-root equation is exactly the perpendicular-coordinate condition. -/
theorem boost_eigen_iff (i : I) {A : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ}
    (hA : A ∈ Orthogonal.so' I Unit ℝ) :
    ⁅boost i, A⁆ = A ↔ ∃ v : I → ℝ, v i = 0 ∧ A = rootMatrix i v := by
  have hskew := skew_entries hA
  have hdiag : A (.inl i) (.inl i) = 0 := by have h := hskew.1 i i; linarith
  have hentry := boost_bracket_entry i A
  constructor
  · intro h
    refine ⟨fun a ↦ A (.inl a) (.inr ()), ?_, ?_⟩
    · have ht := congrFun (congrFun h (.inl i)) (.inr ())
      rw [hentry] at ht
      simpa [hskew.2.2, hdiag] using ht.symm
    · ext (a | a) (b | b)
      · have hab := congrFun (congrFun h (.inl a)) (.inl b)
        rw [hentry] at hab
        simpa [rootMatrix, Matrix.fromBlocks, Pi.single_apply, hskew.2.1, eq_comm] using hab.symm
      · cases b; rfl
      · cases a; exact hskew.2.1 b
      · cases a; cases b; exact hskew.2.2
  · rintro ⟨v, hv, rfl⟩
    ext (a | a) (b | b) <;>
      simp [Ring.lie_def, boost, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply,
        Matrix.sub_apply, single_mul_entry, mul_single_entry, rootMatrix,
        Matrix.fromBlocks, Pi.single_apply, hv]

theorem boost_ad_cubic (i : I) {A : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ}
    (hA : A ∈ Orthogonal.so' I Unit ℝ) :
    ⁅boost i, ⁅boost i, ⁅boost i, A⁆⁆⁆ = ⁅boost i, A⁆ := by
  have hskew := skew_entries hA
  have hdiag : A (.inl i) (.inl i) = 0 := by have h := hskew.1 i i; linarith
  ext (a | ⟨⟩) (b | ⟨⟩) <;>
    simp [boost_bracket_entry, hskew.2.2, hdiag, hskew.2.1] <;> split_ifs <;> ring

def boostAdjoint (i : I) : Module.End ℝ (Orthogonal.so' I Unit ℝ) :=
  LieAlgebra.ad ℝ (Orthogonal.so' I Unit ℝ) ⟨boost i, boost_mem i⟩

theorem boostAdjoint_cubic (i : I) : boostAdjoint i ^ 3 = boostAdjoint i := by
  apply LinearMap.ext
  intro A
  apply Subtype.ext
  exact boost_ad_cubic i A.property

theorem boostAdjoint_eigenvalue (i : I) {a : ℝ} (ha : (boostAdjoint i).HasEigenvalue a) :
    a = 0 ∨ a = 1 ∨ a = -1 := by
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  have h := hx.pow_apply 3
  rw [boostAdjoint_cubic, Module.End.mem_eigenspace_iff.mp hx.1] at h
  have hs : a ^ 3 = a := smul_left_injective ℝ hx.2 h.symm
  have hp : a * (a - 1) * (a + 1) = 0 := by nlinarith [hs]
  rcases mul_eq_zero.mp hp with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))

theorem positive_eigenvalue (i : I) {a : ℝ} (ha : (boostAdjoint i).HasEigenvalue a)
    (hp : 0 < a) : a = 1 := by
  rcases boostAdjoint_eigenvalue i ha with h | h | h <;> linarith

/-- The restricted-root space of eigenvalue one for the distinguished boost. -/
def positiveSpace (i : I) : Submodule ℝ (Orthogonal.so' I Unit ℝ) :=
  (boostAdjoint i).eigenspace 1

def rootSpaceMap (i : I) : LinearMap.ker (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ]
    positiveSpace i where
  toFun v := ⟨⟨rootMatrix i v.val, rootMatrix_mem i v.val⟩, by
    rw [positiveSpace, Module.End.mem_eigenspace_iff, one_smul]
    apply Subtype.ext
    exact (boost_eigen_iff i (rootMatrix_mem i v.val)).mpr ⟨v.val, v.property, rfl⟩⟩
  map_add' v w := by apply Subtype.ext; apply Subtype.ext; exact map_add (rootMatrix i) v.val w.val
  map_smul' z v := by apply Subtype.ext; apply Subtype.ext; exact map_smul (rootMatrix i) z v.val

/-- The positive root space is the Euclidean hyperplane perpendicular to the split axis. -/
def rootSpaceEquiv (i : I) : LinearMap.ker (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
    positiveSpace i :=
  LinearEquiv.ofBijective (rootSpaceMap i) ⟨by
    intro v w h
    apply Subtype.ext
    funext j
    exact congrFun (congrFun (congrArg (fun A : positiveSpace i ↦ A.val.val) h) (.inl j)) (.inr ()), by
    intro A
    have h : ⁅boost i, A.val.val⁆ = A.val.val := by
      have h := Module.End.mem_eigenspace_iff.mp
        (show A.val ∈ (boostAdjoint i).eigenspace 1 from A.property)
      rw [one_smul] at h
      exact congrArg Subtype.val h
    obtain ⟨v, hv, heq⟩ := (boost_eigen_iff i A.val.property).mp h
    refine ⟨⟨v, hv⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact heq.symm⟩

theorem positiveSpace_finrank (i : I) : Module.finrank ℝ (positiveSpace i) = Fintype.card I - 1 := by
  rw [← (rootSpaceEquiv i).finrank_eq]
  have h := (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
  have hr : LinearMap.range (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ) = ⊤ :=
    LinearMap.range_eq_top.mpr fun z ↦ ⟨fun _ ↦ z, rfl⟩
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_pi] at h
  simpa using Nat.eq_sub_of_add_eq' h

private theorem positiveEigenvalues_finite (i : I) :
    {a : ℝ | (boostAdjoint i).HasEigenvalue a ∧ 0 < a}.Finite :=
  (Set.finite_singleton 1).subset fun a ha ↦ Set.mem_singleton_iff.mpr
    (positive_eigenvalue i ha.1 ha.2)

/-- Half the sum of positive adjoint eigenvalues, counted with their root multiplicities. -/
def positiveHalfSum (i : I) : ℝ :=
  (1 / 2 : ℝ) * ∑ a ∈ (positiveEigenvalues_finite i).toFinset,
    a * (Module.finrank ℝ ((boostAdjoint i).eigenspace a) : ℝ)

theorem positiveHalfSum_eq (i : I) :
    positiveHalfSum i = ((Fintype.card I - 1 : ℕ) : ℝ) / 2 := by
  classical
  let s := (positiveEigenvalues_finite i).toFinset
  have hmem (a : ℝ) : a ∈ s ↔ (boostAdjoint i).HasEigenvalue a ∧ 0 < a :=
    Set.Finite.mem_toFinset _
  have hsum : (∑ a ∈ s, a * (Module.finrank ℝ ((boostAdjoint i).eigenspace a) : ℝ)) =
      (Module.finrank ℝ (positiveSpace i) : ℝ) := by
    calc
      _ = 1 * (Module.finrank ℝ ((boostAdjoint i).eigenspace 1) : ℝ) := by
        apply Finset.sum_eq_single 1
        · intro a ha hne
          exact False.elim (hne (positive_eigenvalue i ((hmem a).mp ha).1 ((hmem a).mp ha).2))
        · intro h
          have hn : ¬ (boostAdjoint i).HasEigenvalue 1 := fun ha ↦
            h ((hmem 1).mpr ⟨ha, by norm_num⟩)
          have hz : (boostAdjoint i).eigenspace 1 = ⊥ := not_ne_iff.mp hn
          simp [hz]
      _ = _ := one_mul _
  change (1 / 2 : ℝ) * (∑ a ∈ s, a * (Module.finrank ℝ ((boostAdjoint i).eigenspace a) : ℝ)) = _
  rw [hsum, positiveSpace_finrank]
  ring

end ClassicalFPP.LorentzRankOne
