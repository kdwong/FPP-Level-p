import ClassicalFPP.RelativeLieChain
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

open Module Module.End
open scoped BigOperators

namespace ClassicalFPP.LieCochain

universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- A finite-dimensional space spanned by eigenspaces admits a basis
consisting of eigenvectors. -/
theorem exists_eigenbasis_of_iSup_eq_top (A : Module.End ℂ V)
    (hA : (⨆ a : ℂ, A.eigenspace a) = ⊤) :
    ∃ (I : Type u) (b : Basis I ℂ V) (d : I → ℂ), ∀ i, A (b i) = d i • b i := by
  classical
  let S : Set V := {v | ∃ a : ℂ, v ∈ A.eigenspace a}
  have hS : ⊤ ≤ Submodule.span ℂ S := by
    rw [← hA]
    exact iSup_le (fun a v hv ↦ Submodule.subset_span ⟨a, hv⟩)
  let I := ↥((linearIndepOn_empty ℂ (id : V → V)).extend (Set.empty_subset S))
  let b : Basis I ℂ V := Basis.ofSpan hS
  have hb (i : I) : ∃ a : ℂ, b i ∈ A.eigenspace a :=
    Basis.ofSpan_subset hS (Set.mem_range_self i)
  choose d hd using hb
  exact ⟨I, b, d, fun i ↦ mem_eigenspace_iff.mp (hd i)⟩

section Diagonal

variable {J : Type*} [Fintype J] [DecidableEq J]
  (A : Module.End ℂ V) (b : Basis J ℂ V) (d : J → ℂ)
  (hd : ∀ i, A (b i) = d i • b i)

include hd in
/-- An operator specified by its action on a basis has the corresponding
diagonal matrix in that basis. -/
theorem eq_toLin_diagonal_of_eigenbasis :
    A = (Matrix.diagonal d).toLin b b := by
  apply b.ext
  intro i
  exact (hd i).trans (hasEigenvector_toLin_diagonal d i b).apply_eq_smul.symm

include hd in
/-- If each basis weight has real part bounded below by a given number,
the same bound holds for every eigenvalue. -/
theorem eigenspace_eq_bot_of_lt_eigenbasis_bound {c : ℝ}
    (hc : ∀ i, c ≤ (d i).re) {z : ℂ} (hz : z.re < c) :
    A.eigenspace z = ⊥ := by
  by_contra h
  have hA : A.HasEigenvalue z := h
  rw [eq_toLin_diagonal_of_eigenbasis A b d hd] at hA
  obtain ⟨i, hi⟩ := (hasEigenvalue_toLin_diagonal_iff d b).mp hA
  exact (not_lt_of_ge (hi ▸ hc i)) hz

end Diagonal

section Exterior

variable {J : Type*} [Fintype J] [LinearOrder J]
  (A : Module.End ℂ V) (b : Basis J ℂ V) (d : J → ℂ)
  (hd : ∀ i, A (b i) = d i • b i)

include hd in
/-- The weight of an exterior basis vector is the sum of the weights of
the basis vectors occurring in its exterior product. -/
theorem exteriorAction_eigenbasis (n : ℕ) (S : Set.powersetCard J n) :
    exteriorAction A n (b.exteriorPower n S) =
      (∑ i ∈ S.val, d i) • b.exteriorPower n S := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorAction_apply]
  let f := Set.powersetCard.ofFinEmbEquiv.symm S
  change (∑ i : Fin n, exteriorPower.ιMulti ℂ n (Function.update (fun j ↦ b (f j)) i
    (A (b (f i))))) = _
  simp_rw [hd, AlternatingMap.map_update_smul, Function.update_eq_self]
  rw [← Finset.sum_smul]
  have hS : Finset.univ.map f.toEmbedding = S.val := by
    have h := congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply S)
    simpa only [f, Set.powersetCard.ofFinEmbEquiv_apply, Set.powersetCard.val_ofFinEmb] using h
  rw [← hS, Finset.sum_map]
  rfl

include hd in
/-- Every infinitesimal exterior weight is bounded below by the sum of
the negative parts of all the original basis weights. -/
theorem exteriorAction_eigenspace_lower_bound (n : ℕ) :
    (⨆ z : ℂ, (exteriorAction A n).eigenspace z) = ⊤ ∧
      ∀ z : ℂ, z.re < (∑ i : J, min 0 (d i).re) →
        (exteriorAction A n).eigenspace z = ⊥ := by
  classical
  let B := b.exteriorPower n
  let wt : Set.powersetCard J n → ℂ := fun S ↦ ∑ i ∈ S.val, d i
  have hA (S : Set.powersetCard J n) : exteriorAction A n (B S) = wt S • B S :=
    exteriorAction_eigenbasis A b d hd n S
  constructor
  · rw [eq_toLin_diagonal_of_eigenbasis (exteriorAction A n) B wt hA]
    exact Matrix.iSup_eigenspace_toLin_diagonal_eq_top wt B
  · intro z hz
    apply eigenspace_eq_bot_of_lt_eigenbasis_bound (exteriorAction A n) B wt hA _ hz
    intro S
    let m : J → ℝ := fun i ↦ min 0 (d i).re
    have hsd := Finset.sum_sdiff (f := m) (Finset.subset_univ S.val)
    have hneg : ∑ i ∈ Finset.univ \ S.val, m i ≤ 0 :=
      Finset.sum_nonpos (fun i _ ↦ min_le_left _ _)
    have hmono : ∑ i ∈ S.val, m i ≤ ∑ i ∈ S.val, (d i).re :=
      Finset.sum_le_sum (fun i _ ↦ min_le_right _ _)
    change (∑ i, m i) ≤ (∑ i ∈ S.val, d i).re
    rw [Complex.re_sum, ← hsd]
    linarith

end Exterior

end ClassicalFPP.LieCochain
