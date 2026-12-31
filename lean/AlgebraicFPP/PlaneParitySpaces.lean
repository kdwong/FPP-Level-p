import AlgebraicFPP.PlaneParityIntegral

/-! The two sums of signed tensor spaces in Lemma 7.5. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven.Orientation

variable {ι β V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
  (b : Basis ((ι → ℤˣ) × β) ℂ V)

/-- The two eigenspaces consist precisely of the sums with the specified
product of the plane orientations. The basis makes these sums direct. -/
theorem parityOp_eigenspace (ε : ℤˣ) :
    (parityOp b).eigenspace (signValue ε) =
      ⨆ s : {s : ι → ℤˣ // parity s = ε}, sector b s.val := by
  let U := ⨆ s : {s : ι → ℤˣ // parity s = ε}, sector b s.val
  apply le_antisymm
  · let F : End ℂ V := 1 + signValue ε • parityOp b
    have hall : Submodule.span ℂ (Set.range b) ≤ U.comap F := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨s,j⟩,rfl⟩
      change b (s,j) + signValue ε • parityOp b (b (s,j)) ∈ U
      rw [parityOp_basis, smul_smul]
      by_cases he : parity s = ε
      · have hb : b (s,j) ∈ U := by
          apply (le_iSup (fun t : {s : ι → ℤˣ // parity s = ε} ↦ sector b t.val)
            ⟨s,he⟩ : sector b s ≤ U)
          exact Submodule.subset_span ⟨j,rfl⟩
        exact U.add_mem hb (U.smul_mem _ hb)
      · have hn : signValue ε * signValue (parity s) = -1 := by
          rcases Int.units_eq_one_or ε with h|h <;>
            rcases Int.units_eq_one_or (parity s) with h'|h' <;> simp [h,h'] at he ⊢
        rw [hn,neg_one_smul,add_neg_cancel]
        exact U.zero_mem
    rw [b.span_eq] at hall
    intro v hv
    have h : v + signValue ε • parityOp b v ∈ U := hall (show v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
    rw [End.mem_eigenspace_iff.mp hv,smul_smul,signValue_square,one_smul,← two_smul ℂ] at h
    simpa [smul_smul] using U.smul_mem ((2:ℂ)⁻¹) h
  refine iSup_le fun s v hv ↦ End.mem_eigenspace_iff.mpr ?_
  rw [parityOp_sector b (s := s.val) hv,s.property]

#print axioms parityOp_eigenspace
end ClassicalFPP.SectionSeven.Orientation
