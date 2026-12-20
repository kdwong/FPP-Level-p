import ClassicalFPP.ExteriorGradingSpectrum
import Mathlib.LinearAlgebra.Trace

noncomputable section

open Module Module.End
open scoped BigOperators

namespace ClassicalFPP.LieCochain

universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- The sum of any family of eigenspaces admits a basis with eigenvalues
in that family. -/
theorem exists_eigenbasis_of_spectral_part (A : Module.End ℂ V)
    (S : Set ℂ) (M : Submodule ℂ V) (hM : M = ⨆ z ∈ S, A.eigenspace z) :
    ∃ (I : Type u) (b : Basis I ℂ M) (d : I → ℂ),
      ∀ i, d i ∈ S ∧ A (b i : V) = d i • (b i : V) := by
  classical
  let T : Set M := {v | ∃ z ∈ S, (v : V) ∈ A.eigenspace z}
  have hT : ⊤ ≤ Submodule.span ℂ T := by
    apply (Submodule.map_le_map_iff_of_injective M.subtype_injective _ _).mp
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
    refine hM.le.trans (iSup₂_le ?_)
    refine fun z hz v hv ↦ Submodule.subset_span ?_
    have hvM : v ∈ M := hM.symm ▸ Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz hv)
    exact ⟨⟨v, hvM⟩, ⟨z, hz, hv⟩, rfl⟩
  let I := ↥((linearIndepOn_empty ℂ (id : M → M)).extend (Set.empty_subset T))
  let b : Basis I ℂ M := Basis.ofSpan hT
  have hb (i : I) : ∃ z ∈ S, (b i : V) ∈ A.eigenspace z :=
    Basis.ofSpan_subset hT (Set.mem_range_self i)
  choose d hd using hb
  exact ⟨I, b, d, fun i ↦ ⟨(hd i).1, mem_eigenspace_iff.mp (hd i).2⟩⟩

/-- The trace of an endomorphism is the sum of the corresponding
eigenvalues in an eigenbasis. -/
theorem trace_eq_sum_of_eigenbasis {I : Type*} [Fintype I] [DecidableEq I]
    (A : Module.End ℂ V) (b : Basis I ℂ V) (d : I → ℂ)
    (hd : ∀ i, A (b i) = d i • b i) :
    LinearMap.trace ℂ V A = ∑ i, d i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, eq_toLin_diagonal_of_eigenbasis A b d hd]
  simp

end ClassicalFPP.LieCochain

