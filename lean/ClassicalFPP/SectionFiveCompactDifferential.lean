import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential
import TauCeti.Algebra.Lie.Submodule.Atom
import ClassicalFPP.SectionFiveCompactAtoms

/-! The actual group and differentiated submodule lattices of a connected Lie group. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {E H K V L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [LieRing L] [LieAlgebra ℂ L]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : LieGroup I (minSmoothness ℝ 3) K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

def finiteDifferentialSubrepresentationEquiv
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L) :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    letI : LieRingModule L V := LieRingModule.compLieHom V d
    letI : LieModule ℂ L V := LieModule.compLieHom V d
    LieSubmodule ℂ L V ≃o Subrepresentation ρ := by
  intro d
  letI : LieRingModule L V := LieRingModule.compLieHom V d
  letI : LieModule ℂ L V := LieModule.compLieHom V d
  letI : Module.Finite ℂ V := hV
  refine
    { toFun := fun N ↦ ⟨N.toSubmodule, ?_⟩
      invFun := fun S ↦ { S.toSubmodule with lie_mem := ?_ }
      left_inv := fun N ↦ LieSubmodule.toSubmodule_injective rfl
      right_inv := fun S ↦ Subrepresentation.toSubmodule_injective rfl
      map_rel_iff' := Iff.rfl }
  · apply submodule_invariant_of_finiteRepresentationDifferential hV ρ hρ N.toSubmodule
    intro X v hv
    have hm := N.lie_mem (x := e ((1 : ℂ) ⊗ₜ[ℝ] X)) hv
    change d (e ((1 : ℂ) ⊗ₜ[ℝ] X)) v ∈ N.toSubmodule at hm
    change finiteRepresentationDifferential hV ρ hρ X v ∈ N.toSubmodule
    simpa only [d, LieHom.comp_apply, LieEquiv.coe_toLieHom, e.symm_apply_apply,
      complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul, one_smul] using hm
  · intro X v hv
    let hS : Module.Finite ℂ S.toSubmodule := inferInstance
    have hs := isSmoothFiniteRepresentation_of_injective_intertwining hV hS ρ
      S.toRepresentation hρ S.toSubmodule.subtype Subtype.val_injective (fun _ _ ↦ rfl)
    have hx := complexifiedFiniteRepresentationDifferential_natural_of_intertwining
      hV hS ρ S.toRepresentation hρ hs S.toSubmodule.subtype (fun _ _ ↦ rfl)
      (e.symm X) ⟨v, hv⟩
    change complexifiedFiniteRepresentationDifferential hV ρ hρ (e.symm X) v ∈ S.toSubmodule
    change (complexifiedFiniteRepresentationDifferential hS S.toRepresentation hs
      (e.symm X) ⟨v, hv⟩ : V) =
        complexifiedFiniteRepresentationDifferential hV ρ hρ (e.symm X) v at hx
    exact hx ▸ (complexifiedFiniteRepresentationDifferential hS S.toRepresentation hs
      (e.symm X) ⟨v, hv⟩).property

theorem finiteDifferential_isIrreducible_iff
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L) :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    letI : LieRingModule L V := LieRingModule.compLieHom V d
    letI : LieModule ℂ L V := LieModule.compLieHom V d
    LieModule.IsIrreducible ℂ L V ↔ Representation.IsIrreducible ρ :=
  (finiteDifferentialSubrepresentationEquiv hV ρ hρ e).isSimpleOrder_iff

theorem exists_group_subrepresentation_of_differentiated_irreducible
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L) :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom
    letI : LieRingModule L V := LieRingModule.compLieHom V d
    letI : LieModule ℂ L V := LieModule.compLieHom V d
    ∀ N : LieSubmodule ℂ L V, LieModule.IsIrreducible ℂ L N →
      ∃ S : Subrepresentation ρ, Representation.IsIrreducible S.toRepresentation ∧
        S.toSubmodule = N.toSubmodule := by
  intro d
  letI : LieRingModule L V := LieRingModule.compLieHom V d
  letI : LieModule ℂ L V := LieModule.compLieHom V d
  intro N hN
  let F := finiteDifferentialSubrepresentationEquiv hV ρ hρ e
  have hA : IsAtom (F N) := (F.isAtom_iff N).mpr ((TauCeti.isIrreducible_iff_isAtom N).mp hN)
  exact ⟨F N, (subrepresentation_irreducible_iff_isAtom ρ (F N)).mpr hA, rfl⟩

end ClassicalFPP.SectionFive
