import AlgebraicFPP.Symplectic.LieRewriteSubpair

/-! The Lie subalgebras, their projections and the radical representation
of a parabolic under a change of coordinates. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionTen


namespace UnitaryMatrixCoordinates

variable {g h : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (j : h ≃ₗ⁅ℂ⁆ g)

def restrictEquiv (S : LieSubalgebra ℂ g) : S.comap j.toLieHom ≃ₗ⁅ℂ⁆ S :=
  j.ofSubalgebras _ _ (by
    ext x
    change (∃ y : h, j y ∈ S ∧ j y = x) ↔ x ∈ S
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    intro hx
    exact ⟨j.symm x,by rw [j.apply_symm_apply]; exact hx,j.apply_symm_apply _⟩)

variable {S T : LieSubalgebra ℂ g}

def changeProjection (π : S →ₗ⁅ℂ⁆ T) :
    S.comap j.toLieHom →ₗ⁅ℂ⁆ T.comap j.toLieHom :=
  (restrictEquiv j T).symm.toLieHom.comp (π.comp (restrictEquiv j S).toLieHom)

theorem changeProjection_apply (π : S →ₗ⁅ℂ⁆ T) (x : S.comap j.toLieHom) :
    restrictEquiv j T (changeProjection j π x) = π (restrictEquiv j S x) :=
  (restrictEquiv j T).apply_symm_apply _

def changeRadical (r : S →ₗ⁅ℂ⁆ Module.End ℂ T) :
    S.comap j.toLieHom →ₗ⁅ℂ⁆ Module.End ℂ (T.comap j.toLieHom) :=
  (restrictEquiv j T).symm.toLinearEquiv.lieConj.toLieHom.comp
    (r.comp (restrictEquiv j S).toLieHom)

theorem changeRadical_bracket (r : S →ₗ⁅ℂ⁆ Module.End ℂ T)
    (hr : ∀ x y, (r x y : g) = ⁅(x : g),(y : g)⁆)
    (x : S.comap j.toLieHom) (y : T.comap j.toLieHom) :
    (changeRadical j r x y : h) = ⁅(x : h),(y : h)⁆ := by
  apply (show Function.Injective j from j.injective)
  rw [LieEquiv.map_lie]
  exact (congrArg Subtype.val ((restrictEquiv j T).apply_symm_apply
    (r (restrictEquiv j S x) (restrictEquiv j T y)))).trans
      (hr (restrictEquiv j S x) (restrictEquiv j T y))

theorem changeRadical_trace (r : S →ₗ⁅ℂ⁆ Module.End ℂ T)
    (x : S.comap j.toLieHom) :
    LinearMap.trace ℂ _ (changeRadical j r x) =
      LinearMap.trace ℂ _ (r (restrictEquiv j S x)) :=
  LinearMap.trace_conj' _ (restrictEquiv j T).symm.toLinearEquiv

end UnitaryMatrixCoordinates
end ClassicalFPP
