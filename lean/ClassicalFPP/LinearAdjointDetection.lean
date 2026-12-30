import SharedGK.Modules.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Lie.Basic

/-! Detection on the image of the adjoint of an equivariant projection. -/

noncomputable section
open scoped InnerProductSpace
set_option autoImplicit false

namespace ClassicalFPP

variable {E F Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]

/-- A prescribed linear coefficient of an evaluation detects the adjoint
image of every projection which is nonzero on that coefficient. -/
theorem linearMap_detects_adjoint_image_of_functional
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (φ : E →ₗ[ℂ] Y) (q : E →ₗ[ℂ] F) (a : E) (l : Y →ₗ[ℂ] ℂ)
    (c : ℂ) (hc : c ≠ 0)
    (hφ : ∀ w : E, l (φ w) = c * ⟪a, w⟫_ℂ) (hqa : q a ≠ 0) :
    φ (q.adjoint (q a)) ≠ 0 := by
  intro hz
  have h := hφ (q.adjoint (q a))
  rw [hz, map_zero, LinearMap.adjoint_inner_right] at h
  exact (mul_ne_zero hc (inner_self_ne_zero.mpr hqa)) h.symm

/-- A nonzero projection of the prescribed adjoint coefficient gives an
explicit nonzero value on the adjoint image of that projection. -/
theorem linearMap_detects_adjoint_image
    (φ : E →ₗ[ℂ] Z) (q : E →ₗ[ℂ] F) (a : E) (y : Z)
    (c : ℂ) (hc : c ≠ 0) (hφ : φ.adjoint y = c • a) (hqa : q a ≠ 0) :
    φ (q.adjoint (q a)) ≠ 0 := by
  apply linearMap_detects_adjoint_image_of_functional φ q a (innerₛₗ ℂ y)
    (star c) (star_ne_zero.mpr hc) ?_ hqa
  intro w
  change ⟪y, φ w⟫_ℂ = star c * ⟪a, w⟫_ℂ
  rw [← LinearMap.adjoint_inner_left, hφ, inner_smul_left]
  rfl

/-- Equivariance passes to adjoints when the two Lie actions have the
same prescribed adjoint on the Lie algebra. -/
theorem linearMap_adjoint_lie
    {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieRingModule g E] [LieModule ℂ g E]
    [LieRingModule g F] [LieModule ℂ g F]
    (J : g → g)
    (hE : ∀ X : g, ∀ u v : E, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅J X, v⁆⟫_ℂ)
    (hF : ∀ X : g, ∀ u v : F, ⟪⁅X, u⁆, v⟫_ℂ = ⟪u, ⁅J X, v⁆⟫_ℂ)
    (q : E →ₗ[ℂ] F) (hq : ∀ X : g, ∀ u : E, q ⁅X, u⁆ = ⁅X, q u⁆)
    (X : g) (v : F) : q.adjoint ⁅X, v⁆ = ⁅X, q.adjoint v⁆ := by
  apply ext_inner_right ℂ
  intro u
  rw [LinearMap.adjoint_inner_left, hF, ← hq,
    ← LinearMap.adjoint_inner_left, ← hE]

end ClassicalFPP
