import ClassicalFPP.FiniteIsotypicSchur
import Mathlib.Algebra.Algebra.Tower

/-! The scalar central character of a finite-dimensional simple complex module. -/

noncomputable section

namespace ClassicalFPP

/-- A scalar action of the enveloping centre determines an algebra character. -/
theorem exists_centralCharacter_of_scalarAction
    {A V : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [Module A V] [IsScalarTower ℂ A V] [SMulCommClass A ℂ V] [Nontrivial V]
    (hs : ∀ z : Subalgebra.center ℂ A, ∃ c : ℂ, ∀ v : V, (z : A) • v = c • v) :
    ∃ ψ : Subalgebra.center ℂ A →ₐ[ℂ] ℂ,
      ∀ (z : Subalgebra.center ℂ A) (v : V), (z : A) • v = ψ z • v := by
  let f : Subalgebra.center ℂ A →ₐ[ℂ] Module.End ℂ V :=
    (Algebra.lsmul ℂ ℂ V).comp (Subalgebra.center ℂ A).val
  let s := Algebra.ofId ℂ (Module.End ℂ V)
  let e := AlgEquiv.ofInjectiveField s
  have hf (z : Subalgebra.center ℂ A) : f z ∈ s.range := by
    obtain ⟨c, hc⟩ := hs z
    refine ⟨c, ?_⟩
    ext x
    exact (hc x).symm
  let f' := f.codRestrict s.range hf
  refine ⟨e.symm.toAlgHom.comp f', ?_⟩
  intro z x
  have he := congrArg (fun T : s.range ↦ T.val x) (e.apply_symm_apply (f' z))
  change e.symm (f' z) • x = (z : A) • x at he
  exact he.symm


/-- The finite-dimensional Schur lemma gives a scalar algebra character
of the centre on every simple complex module. -/
theorem exists_finiteSimple_centralCharacter
    {A V : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [Module A V] [IsScalarTower ℂ A V] [SMulCommClass A ℂ V]
    [Module.Finite ℂ V] [IsSimpleModule A V] :
    ∃ ψ : Subalgebra.center ℂ A →ₐ[ℂ] ℂ,
      ∀ (z : Subalgebra.center ℂ A) (x : V), (z : A) • x = ψ z • x := by
  letI : Nontrivial V := IsSimpleModule.nontrivial A V
  have hs (z : Subalgebra.center ℂ A) : ∃ c : ℂ, ∀ x : V, (z : A) • x = c • x := by
    let f : Module.End A V := {
      toFun := fun x ↦ (z : A) • x
      map_add' := fun x y ↦ smul_add (z : A) x y
      map_smul' := by
        intro a x
        change (z : A) • (a • x) = a • ((z : A) • x)
        rw [← mul_smul, ← mul_smul]
        exact congrArg (fun b : A ↦ b • x) (Subalgebra.mem_center_iff.mp z.property a).symm }
    exact endomorphism_scalar_of_finite_stable_subspace (⊤ : Submodule ℂ V) top_ne_bot
      (fun _ _ _ ↦ Submodule.mem_top) f
  exact exists_centralCharacter_of_scalarAction hs

end ClassicalFPP
