import ClassicalFPP.RationalLieSimple

/-! Simplicity of a rational subrepresentation with an irreducible Lie carrier. -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule TauCeti.Comodule
open LieAlgebra LieModule
open scoped TensorProduct
attribute [local instance] LieRing.ofAssociativeRing

namespace ClassicalFPP.RationalComodule

/-- If the underlying subspace of a rational subrepresentation is irreducible
under the ambient differentiated action, then the subrepresentation is simple. -/
theorem simple_subcomodule_of_irreducible_carrier
    {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V] :
    letI : LieRingModule (AlgebraicGroupLieAlgebra ℂ B) V :=
      LieRingModule.compLieHom V (lieAction V)
    letI : LieModule ℂ (AlgebraicGroupLieAlgebra ℂ B) V :=
      LieModule.compLieHom V (lieAction V)
    ∀ (N : LieSubmodule ℂ (AlgebraicGroupLieAlgebra ℂ B) V)
      (S : TauCeti.Subcomodule ℂ B V),
      S.toSubmodule = N.toSubmodule →
      LieModule.IsIrreducible ℂ (AlgebraicGroupLieAlgebra ℂ B) N →
      letI := S.instComodule
      Nontrivial S ∧ ∀ T : TauCeti.Subcomodule ℂ B S, T = ⊥ ∨ T = ⊤ := by
  letI : LieRingModule (AlgebraicGroupLieAlgebra ℂ B) V :=
    LieRingModule.compLieHom V (lieAction V)
  letI : LieModule ℂ (AlgebraicGroupLieAlgebra ℂ B) V :=
    LieModule.compLieHom V (lieAction V)
  intro N S hcarrier hNI
  letI := S.instComodule
  letI : LieRingModule (AlgebraicGroupLieAlgebra ℂ B) S :=
    LieRingModule.compLieHom S (lieAction S)
  letI : LieModule ℂ (AlgebraicGroupLieAlgebra ℂ B) S :=
    LieModule.compLieHom S (lieAction S)
  let e : S ≃ₗ[ℂ] N :=
    { toFun := fun x => ⟨x.val, by
          change x.val ∈ N.toSubmodule
          rw [← hcarrier]
          exact x.property⟩
      invFun := fun x => ⟨x.val, by
          change x.val ∈ S.toSubmodule
          rw [hcarrier]
          exact x.property⟩
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro a x; apply Subtype.ext; rfl }
  let eLie : S ≃ₗ⁅ℂ,AlgebraicGroupLieAlgebra ℂ B⁆ N :=
    { e with
      map_lie' := by
        intro D x
        apply Subtype.ext
        have h := differential_natural D S.subtype x
        exact h.symm }
  have hSI : LieModule.IsIrreducible ℂ (AlgebraicGroupLieAlgebra ℂ B) S :=
    (LieSubmodule.orderIsoMapComap eLie).isSimpleOrder_iff.mpr hNI
  exact simple_of_lieIrreducible hSI

end ClassicalFPP.RationalComodule
