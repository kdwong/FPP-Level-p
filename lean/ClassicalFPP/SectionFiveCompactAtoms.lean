import SharedGK.Modules.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Basic

/-! Irreducibility of a subrepresentation and atomicity in the subrepresentation lattice. -/

noncomputable section

namespace ClassicalFPP.SectionFive

theorem subrepresentation_irreducible_iff_isAtom
    {k K V : Type*} [Field k] [Group K] [AddCommGroup V] [Module k V]
    (ρ : Representation k K V) (S : Subrepresentation ρ) :
    Representation.IsIrreducible S.toRepresentation ↔ IsAtom S := by
  letI : Module (MonoidAlgebra k K) ρ.asModule := ρ.instModuleMonoidAlgebraAsModule
  let e : S.toRepresentation.asModule ≃ₗ[MonoidAlgebra k K] S.asSubmodule :=
    { toEquiv := Equiv.refl _
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro r v
        apply Subtype.ext
        change (S.toRepresentation.asAlgebraHom r v).val = ρ.asAlgebraHom r v.val
        apply MonoidAlgebra.induction_on r
        · intro g
          simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
          rfl
        · intro a b ha hb
          simp only [map_add]
          change (S.toRepresentation.asAlgebraHom a v).val +
            (S.toRepresentation.asAlgebraHom b v).val =
              ρ.asAlgebraHom a v.val + ρ.asAlgebraHom b v.val
          exact congrArg₂ (fun x y : V ↦ x + y) ha hb
        · intro c a ha
          simp only [map_smul]
          change c • (S.toRepresentation.asAlgebraHom a v).val = c • ρ.asAlgebraHom a v.val
          exact congrArg (fun x : V ↦ c • x) ha }
  have hA : IsAtom S.asSubmodule ↔ IsAtom S :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).isAtom_iff S
  exact (Representation.irreducible_iff_isSimpleModule_asModule S.toRepresentation).trans
    (e.isSimpleModule_iff.trans (isSimpleModule_iff_isAtom.trans hA))

end ClassicalFPP.SectionFive
