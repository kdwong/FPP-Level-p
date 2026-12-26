import ClassicalFPP.CorestrictionTensor
import ClassicalFPP.ProductRationalTensorDifferential

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  (P : CartanPair A g)
  (φ : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B))
  (e : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B) ≃ₗ⁅ℂ⁆
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (he : ∀ T, (tangentFunctional (ℂ ⊗[ℝ] B) T).comp φ.toCoalgHom.toLinearMap =
    tangentFunctional (ℂ ⊗[ℝ] A) (e T))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Inflation of the original Cartan pair through its tangent Lie equivalence.
The real Lie algebra and its Cartan involution are retained. -/
def inflatedCartanPair : CartanPair B g where
  theta := P.theta
  isCartan := P.isCartan
  inclusion := P.inclusion.comp e.toLieHom
  injective_inclusion := P.injective_inclusion.comp e.injective
  range_eq_fixed := by
    ext Y
    constructor
    · rintro ⟨T, rfl⟩
      rw [← P.range_eq_fixed]
      exact ⟨e T, rfl⟩
    · intro hY
      rw [← P.range_eq_fixed] at hY
      obtain ⟨T, rfl⟩ := hY
      refine ⟨e.symm T, ?_⟩
      change P.inclusion (e (e.symm T)) = P.inclusion T
      rw [e.apply_symm_apply]
  adjoint := corestrictRationalComodule φ.toCoalgHom P.adjoint
  adjoint_bracket := by
    let _ := P.adjoint
    let _ := tensor ℂ (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g) (ℂ ⊗[ℝ] g)
    obtain ⟨F, hF⟩ := P.adjoint_bracket
    let _ := corestrictRationalComodule φ.toCoalgHom P.adjoint
    let _ := tensor ℂ (ℂ ⊗[ℝ] B) (ℂ ⊗[ℝ] g) (ℂ ⊗[ℝ] g)
    exact ⟨corestrictTensorHom φ P.adjoint P.adjoint P.adjoint F, hF⟩
  adjoint_differential := by
    let _ := P.adjoint
    let _ := corestrictRationalComodule φ.toCoalgHom P.adjoint
    intro T Y
    have h := corestrict_coactComponent φ.toCoalgHom P.adjoint
      (tangentFunctional (ℂ ⊗[ℝ] B) T) Y
    rw [he T] at h
    exact h.trans (P.adjoint_differential (e T) Y)

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On the unchanged compact Lie algebra, the differentiated inflated
rational action is the original differentiated action. -/
theorem inflatedCartanPair_compact_action (c : RationalRepresentation A U)
    (Y : P.k) (v : U) :
    compactRationalLieAction (inflatedCartanPair P φ e he)
      (corestrictRationalComodule φ.toCoalgHom c) Y v =
      compactRationalLieAction P c Y v := by
  let Q := inflatedCartanPair P φ e he
  have ht : e ((compactTangentEquiv Q).symm Y) = (compactTangentEquiv P).symm Y := by
    apply P.injective_inclusion
    have h₁ := congrArg Subtype.val ((compactTangentEquiv Q).apply_symm_apply Y)
    have h₂ := congrArg Subtype.val ((compactTangentEquiv P).apply_symm_apply Y)
    change P.inclusion (e ((compactTangentEquiv Q).symm Y)) = Y.val at h₁
    change P.inclusion ((compactTangentEquiv P).symm Y) = Y.val at h₂
    exact h₁.trans h₂.symm
  let _ := c
  let _ := corestrictRationalComodule φ.toCoalgHom c
  have h := corestrict_coactComponent φ.toCoalgHom c
    (tangentFunctional (ℂ ⊗[ℝ] B) ((compactTangentEquiv Q).symm Y)) v
  rw [he, ht] at h
  exact h

end ClassicalFPP
