import ClassicalFPP.HighestAdjointImage
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! A detected tensor coefficient is nonzero on the prescribed highest-weight constituent. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false

namespace ClassicalFPP

variable {g P U Z : Type*} [LieRing g] [LieAlgebra ℂ g]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [LieRingModule g U] [LieModule ℂ g U]
  [AddCommGroup Z] [Module ℂ Z]

/-- An equivariant projection detecting the given tensor constructs a highest
vector of the same weight and a nonzero evaluation on its generated constituent.
The other tensor factor and the inducing quotient are retained throughout. -/
theorem tensorEvaluation_nonzero_on_adjoint_highest_constituent
    (J : g → g)
    (ha : ∀ X : g, ∀ u v : U, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅J X, v⁆⟫_ℂ)
    (h p : LieSubalgebra ℂ g) (χ : Module.Dual ℂ h)
    (t : U) (ht : IsHighestWeightVector h p χ t)
    (q : U →ₗ[ℂ] U) (hq : ∀ X : g, ∀ u : U, q ⁅X, u⁆ = ⁅X, q u⁆)
    (hqr : q.range = (LieSubmodule.lieSpan ℂ g {t}).toSubmodule) (hqt : q t = t)
    (φ : P ⊗[ℂ] U →ₗ[ℂ] Z) (l : Z →ₗ[ℂ] ℂ) (a : P ⊗[ℂ] U)
    (hl : ∀ w, l (φ w) = ⟪a, w⟫_ℂ)
    (hqa : TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) q a ≠ 0) :
    IsHighestWeightVector h p χ (q.adjoint t) ∧
      φ.comp (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P)
        (LieSubmodule.lieSpan ℂ g {q.adjoint t}).toSubmodule.subtype) ≠ 0 := by
  refine ⟨highestWeightVector_adjoint_of_fixed J ha q hq h p χ t ht hqt, ?_⟩
  let N := LieSubmodule.lieSpan ℂ g {q.adjoint t}
  have hm (u : U) : q.adjoint (q u) ∈ N := by
    apply adjoint_mem_lieSpan_of_mem J ha q hq t (q u)
    change q u ∈ (LieSubmodule.lieSpan ℂ g {t}).toSubmodule
    rw [← hqr]
    exact ⟨u, rfl⟩
  let r : U →ₗ[ℂ] N := (q.adjoint.comp q).codRestrict N.toSubmodule hm
  let Q : P ⊗[ℂ] U →ₗ[ℂ] P ⊗[ℂ] U := TensorProduct.map LinearMap.id q
  have hdet : φ (Q.adjoint (Q a)) ≠ 0 :=
    linearMap_detects_adjoint_image_of_functional φ Q a l 1 one_ne_zero
      (fun w ↦ (hl w).trans (one_mul _).symm) hqa
  have he : (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) N.toSubmodule.subtype).comp
      (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) r) = Q.adjoint.comp Q := by
    simp only [Q, TensorProduct.adjoint_map, LinearMap.adjoint_id]
    apply TensorProduct.ext'
    intro x u
    rfl
  intro hz
  apply hdet
  change φ ((Q.adjoint.comp Q) a) = 0
  rw [← he]
  change (φ.comp (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) N.toSubmodule.subtype))
    (TensorProduct.map (LinearMap.id : P →ₗ[ℂ] P) r a) = 0
  rw [hz]
  rfl

end ClassicalFPP
