import AlgebraicFPP.CoverFirstCharacter
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Separation by equivariant projections to one factor of a product covering. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.LeviCover
open RationalComodule SectionFour

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}
  (M : LeviCover Γ γ₁ γ₂ Z J W)

attribute [local instance 100] LieRing.ofAssociativeRing
local notation "j₁" => M.map.lie.toLieHom.comp (LieHom.inl ℂ g₁ g₂)

/-- Evaluation on the second tensor factor separates vectors and
intertwines the action of the first Lie algebra. -/
theorem first_factor_separates (v : Z.V) (hv : v ≠ 0) :
    ∃ f : Z.V →ₗ[ℂ] J.V, f v ≠ 0 ∧
      ∀ x w, f ((Z.action.comp (j₁)) x w) = J.action x (f w) := by
  letI := productRationalTensor J.coaction W.coaction
  letI := (M.map.pull Z).coaction
  let t : (J.V ⊗[ℂ] W.V) ≃ₗ[ℂ] Z.V := LinearEquiv.ofBijective M.tensor.toLinearMap M.bijective
  let b := Module.Free.chooseBasis ℂ W.V
  let e := TensorProduct.equivFinsuppOfBasisRight (M := J.V) b
  have hn : ∃ i, e (t.symm v) i ≠ 0 := by
    by_contra! h
    apply hv
    apply t.symm.injective
    apply e.injective
    rw [map_zero,map_zero]
    exact Finsupp.ext h
  obtain ⟨i,hi⟩ := hn
  let p := (TensorProduct.rid ℂ J.V).toLinearMap.comp ((b.coord i).lTensor J.V)
  let f := p.comp t.symm.toLinearMap
  have hp (u : J.V) (z : W.V) : f (t (u ⊗ₜ[ℂ] z)) = b.coord i z • u := by
    simp [f,p]
  refine ⟨f,?_,?_⟩
  · rw [show e (t.symm v) i = f v from
      TensorProduct.equivFinsuppOfBasisRight_apply b _ i] at hi
    exact hi
  intro x w
  obtain ⟨w,rfl⟩ := t.surjective w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add,map_add]
  | tmul u z =>
    have h : t (J.action x u ⊗ₜ[ℂ] z) = (Z.action.comp (j₁)) x (t (u ⊗ₜ[ℂ] z)) := by
      have h := M.action x 0 u z
      rw [map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero] at h
      exact h
    rw [← h,hp,hp,map_smul]

end ClassicalFPP.SectionSeven.LeviCover
