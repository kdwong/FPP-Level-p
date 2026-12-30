import AlgebraicFPP.Symplectic.RelativeBlockRadical

/-! The determinant normalization of the relative radical. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour SectionTen RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

variable {A₀ B₀ g₀ l : Type} [CommRing A₀] [HopfAlgebra ℂ A₀]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing g₀] [LieAlgebra ℂ g₀]
  [LieRing l] [LieAlgebra ℂ l] {P₀ : GKCoordinates A₀ g₀} [P₀.Presentation]
  {L : GKCoordinates B₀ l} [L.Presentation] {a : A₀ ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)}
  {j : g ≃ₗ⁅ℂ⁆ g₀} {u : Identifies P₀ P a j} {N : RelativeNormalizedInductionData P₀ L}
  {Q : C.BlockInductionCoordinates d B D}

namespace RelativeCoordinates
variable (r : Q.RelativeCoordinates N u)

theorem radical_point (k : B →ₐ[ℂ] ℂ) (y : Q.radical) :
    r.radical (atPoint k Q.radicalCoaction y) =
      atPoint (k.comp r.subgroup.toBialgHom.toAlgHom) N.radical.coaction (r.radical y) := by
  let t := k.comp r.subgroup.toBialgHom.toAlgHom
  have h₁ := atPoint_natural k (c := Q.radicalCoaction) (d := Q.ambientPair.adjoint)
    Q.radical.incl.toLinearMap Q.radical_adjoint y
  have h₂ := atPoint_natural t (c := N.radical.coaction) (d := N.ambientPair.adjoint)
    N.radicalEmbedding N.radical_adjoint (r.radical y)
  apply N.radical_injective
  rw [r.radical_eq,← h₂,r.radical_eq]
  exact (congrArg j h₁.symm).trans (r.ambient.adjoint k (Q.radical.incl y))

theorem determinant :
    Q.determinantCharacter = r.subgroup (N.determinant.value : B₀) := by
  unfold RelativeNormalizedInductionData.determinant
  rw [pairDeterminantCharacter_one_value]
  apply (inferInstance : Q.ambientPair.Presentation).separates
  intro k
  let t := k.comp r.subgroup.toBialgHom.toAlgHom
  have hc : r.radical.conj (atPoint k Q.radicalCoaction) =
      atPoint t N.radical.coaction := by
    apply LinearMap.ext
    intro v
    change r.radical (atPoint k Q.radicalCoaction (r.radical.symm v)) = _
    rw [r.radical_point,LinearEquiv.apply_symm_apply]
  have hq : (atPoint k Q.radicalCoaction).det = k Q.determinantCharacter :=
    det_atPoint k Q.radicalCoaction
  have hn : (atPoint t N.radical.coaction).det = t (pairDeterminantCoefficient N.radical) :=
    det_atPoint t N.radical.coaction
  exact hq.symm.trans ((LinearMap.det_conj _ r.radical).symm.trans
    ((congrArg (fun e : Module.End ℂ N.radical.V ↦ e.det) hc).trans hn))

end RelativeCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
