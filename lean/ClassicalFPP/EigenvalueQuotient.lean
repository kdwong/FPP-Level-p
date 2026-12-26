import ClassicalFPP.TensorEigenvalueBound

/-! Upper eigenvalue bounds pass to equivariant quotients. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP

/-- A surjective intertwiner carries a spanning collection of eigenspaces
with bounded real parts onto such a collection in the quotient. -/
theorem bounded_eigenspaces_eq_top_of_surjective
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (a : ℝ)
    (hA : (⨆ c : ℂ, ⨆ (_ : c.re ≤ a), A.eigenspace c) = ⊤)
    (f : V →ₗ[ℂ] W) (hf : Function.Surjective f)
    (hcomm : ∀ v, f (A v) = B (f v)) :
    (⨆ c : ℂ, ⨆ (_ : c.re ≤ a), B.eigenspace c) = ⊤ := by
  let S := ⨆ c : ℂ, ⨆ (_ : c.re ≤ a), B.eigenspace c
  have hle : (⨆ c : ℂ, ⨆ (_ : c.re ≤ a), A.eigenspace c) ≤ S.comap f := by
    refine iSup_le fun c ↦ iSup_le fun hc v hv ↦ ?_
    apply Submodule.mem_iSup_of_mem c
    apply Submodule.mem_iSup_of_mem hc
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← hcomm, Module.End.mem_eigenspace_iff.mp hv, map_smul]
  apply top_unique
  intro w _
  obtain ⟨v, rfl⟩ := hf w
  exact hle (hA ▸ Submodule.mem_top)

/-- Every eigenvalue in an equivariant quotient satisfies the upper
bound supplied by a spanning collection of source eigenvectors. -/
theorem eigenvalue_realPart_le_of_surjective
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (a : ℝ)
    (hA : (⨆ c : ℂ, ⨆ (_ : c.re ≤ a), A.eigenspace c) = ⊤)
    (f : V →ₗ[ℂ] W) (hf : Function.Surjective f)
    (hcomm : ∀ v, f (A v) = B (f v))
    (c : ℂ) (w : W) (hw : w ≠ 0) (hcw : B w = c • w) : c.re ≤ a := by
  by_contra hc
  have hd : Disjoint (B.eigenspace c)
      (⨆ d : ℂ, ⨆ (_ : d.re ≤ a), B.eigenspace d) :=
    B.eigenspaces_iSupIndep.disjoint_biSup hc
  rw [bounded_eigenspaces_eq_top_of_surjective A B a hA f hf hcomm] at hd
  exact hw (Submodule.disjoint_def.mp hd w
    (Module.End.mem_eigenspace_iff.mpr hcw) Submodule.mem_top)

end ClassicalFPP
