import ClassicalFPP.SectionFourPlaneFiberSpectrum
import Mathlib.LinearAlgebra.TensorPower.Symmetric

/-! Symmetric tensor eigenlines by the spanning-eigenvector argument of Section 4. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP

variable {V I : Type*} [AddCommGroup V] [Module ℂ V] [Fintype I]

/-- Symmetric tensors of basis vectors span the symmetric power. -/
theorem span_symmetricPower_basis_tensors (b : Module.Basis I ℂ V) (k : ℕ) :
    Submodule.span ℂ (Set.range (fun f : Fin k → I ↦
      SymmetricPower.tprod ℂ (b ∘ f))) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (fun f : Fin k → I ↦
    SymmetricPower.tprod ℂ (b ∘ f)))
  apply top_unique
  rw [← SymmetricPower.span_tprod_eq_top ℂ (Fin k) V]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  have hx : x = fun i ↦ ∑ j, b.repr (x i) j • b j :=
    funext fun i ↦ (b.sum_repr (x i)).symm
  rw [hx, (SymmetricPower.tprod ℂ).map_sum]
  apply S.sum_mem
  intro f _
  rw [(SymmetricPower.tprod ℂ).map_smul_univ]
  apply S.smul_mem
  exact Submodule.subset_span (Set.mem_range_self f)

/-- If exactly one basis tensor has a specified eigenvalue, its image
spans the entire corresponding eigenspace in the symmetric power.
The eigenline argument is the general result already proved in Section 4. -/
theorem symmetricPower_eigenspace_eq_span (b : Module.Basis I ℂ V) (k : ℕ)
    (a : I → ℂ) (i₀ : I) (T : Module.End ℂ (Sym[ℂ]^k V))
    (hT : ∀ f : Fin k → I, T (SymmetricPower.tprod ℂ (b ∘ f)) =
      (∏ i, a (f i)) • SymmetricPower.tprod ℂ (b ∘ f))
    (hunique : ∀ f : Fin k → I, (∏ i, a (f i)) = a i₀ ^ k → f = fun _ ↦ i₀) :
    T.eigenspace (a i₀ ^ k) =
      ℂ ∙ (SymmetricPower.tprod ℂ (fun _ : Fin k ↦ b i₀)) := by
  let v := fun f : Fin k → I ↦ SymmetricPower.tprod ℂ (b ∘ f)
  let ν := fun f : Fin k → I ↦ ∏ i, a (f i)
  have hν : ν (fun _ : Fin k ↦ i₀) = a i₀ ^ k := by
    simp only [ν, Finset.prod_const, Finset.card_fin]
  apply le_antisymm
  · intro w hw
    have he := Module.End.mem_eigenspace_iff.mp hw
    rw [← hν] at he
    exact SectionFour.RealPlane.spanning_eigenline_of_unique_index T v ν hT
      (span_symmetricPower_basis_tensors b k) (fun _ ↦ i₀)
      (fun f hf ↦ hunique f (hf.trans hν)) w he
  · apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    apply Module.End.mem_eigenspace_iff.mpr
    simpa only [Function.comp_def, Finset.prod_const, Finset.card_fin] using
      hT (fun _ ↦ i₀)

end ClassicalFPP
