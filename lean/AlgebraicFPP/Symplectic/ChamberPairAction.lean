import ClassicalFPP.TensorLieAdjoint
import Mathlib.Algebra.Lie.Prod

/-! Product actions and their compact adjoints, in arbitrary dimensions. -/
noncomputable section
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 370000

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L R : Type} [LieRing L] [LieAlgebra ℂ L] [LieRing R] [LieAlgebra ℂ R]
  {V W : Type}

section Action
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (a : L →ₗ⁅ℂ⁆ Module.End ℂ V) (b : R →ₗ⁅ℂ⁆ Module.End ℂ W)

def pairAction : (L × R) →ₗ⁅ℂ⁆ Module.End ℂ (V ⊗[ℂ] W) := by
  letI : LieRingModule (L × R) V := LieRingModule.compLieHom V (a.comp (LieHom.fst ℂ L R))
  letI : LieModule ℂ (L × R) V := LieModule.compLieHom V (a.comp (LieHom.fst ℂ L R))
  letI : LieRingModule (L × R) W := LieRingModule.compLieHom W (b.comp (LieHom.snd ℂ L R))
  letI : LieModule ℂ (L × R) W := LieModule.compLieHom W (b.comp (LieHom.snd ℂ L R))
  exact LieModule.toEnd ℂ (L × R) (V ⊗[ℂ] W)

theorem pairAction_linear :
    (pairAction a b).toLinearMap =
      ((LinearMap.rTensorHom W).comp a.toLinearMap).coprod
        ((LinearMap.lTensorHom V).comp b.toLinearMap) := by
  apply LinearMap.ext
  intro X
  apply LinearMap.ext
  intro v
  rfl

end Action

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem pairAction_adjoint (a : L →ₗ⁅ℂ⁆ Module.End ℂ V) (b : R →ₗ⁅ℂ⁆ Module.End ℂ W)
    (J : L → L) (K : R → R)
    (ha : ∀ X u v, ⟪a X u, v⟫_ℂ = ⟪u, a (J X) v⟫_ℂ)
    (hb : ∀ Y u v, ⟪b Y u, v⟫_ℂ = ⟪u, b (K Y) v⟫_ℂ)
    (X : L × R) (u v : V ⊗[ℂ] W) :
    ⟪pairAction a b X u, v⟫_ℂ = ⟪u, pairAction a b (J X.1,K X.2) v⟫_ℂ := by
  letI : LieRingModule (L × R) V := LieRingModule.compLieHom V (a.comp (LieHom.fst ℂ L R))
  letI : LieModule ℂ (L × R) V := LieModule.compLieHom V (a.comp (LieHom.fst ℂ L R))
  letI : LieRingModule (L × R) W := LieRingModule.compLieHom W (b.comp (LieHom.snd ℂ L R))
  letI : LieModule ℂ (L × R) W := LieModule.compLieHom W (b.comp (LieHom.snd ℂ L R))
  exact tensor_lie_adjoint (M := V) (E := W) (fun Z : L × R ↦ (J Z.1,K Z.2))
    (fun Z ↦ ha Z.1) (fun Z ↦ hb Z.2) X u v

end ClassicalFPP.SectionFive.Chamber
