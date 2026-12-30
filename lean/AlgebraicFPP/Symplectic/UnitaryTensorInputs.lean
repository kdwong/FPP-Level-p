import AlgebraicFPP.UnitaryLeviCharacter
import AlgebraicFPP.UnitaryAngularLine
import AlgebraicFPP.Symplectic.TensorSubquotient

/-! A scalar compact line descends by a nonzero projection. Central characters
restrict along any nonzero embedding of the first tensor factor. -/

noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.HarishChandra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)


variable {V W Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]
  (T : V ⊗[ℂ] W ≃ₗ[ℂ] Z)
  (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V) (π : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ Z)
  (ht : ∀ x v w, T (ρ x v ⊗ₜ[ℂ] w) = π x (T (v ⊗ₜ[ℂ] w)))

include ht in
theorem block_of_tensor (hw : Nontrivial W) {u : ℝ} (h : Q.HasBlockCharacter u π) :
    Q.HasBlockCharacter u ρ := by
  letI := hw
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  let t := (TensorProduct.mk ℂ V W).flip w
  have hi : Function.Injective t := by
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hw
    let r := (TensorProduct.rid ℂ V).toLinearMap.comp (l.lTensor V)
    have hr : Function.LeftInverse r t := by
      intro v
      change TensorProduct.rid ℂ V (l.lTensor V (v ⊗ₜ[ℂ] w)) = v
      rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,hl,one_smul]
    exact hr.injective
  exact Q.block_character_of_injection (T.toLinearMap.comp t) (T.injective.comp hi)
    (fun x v ↦ ht x v w) h

include ht in
theorem angular_of_tensor {u : ℝ} (h : Q.HasAngularLine u π) :
    Q.HasAngularLine u ρ := by
  refine Q.angular_line_of_projections ?_ h
  intro z hz
  let b := Module.Free.chooseBasis ℂ W
  obtain ⟨i,hi⟩ : ∃ i, LinearMap.tensorComponent (b.coord i) (T.symm z) ≠ 0 := by
    by_contra hh
    apply hz
    apply T.symm.injective
    rw [map_zero]
    refine tensor_eq_of_separating_functionals b.coord
      (fun _ _ he ↦ b.repr.injective (Finsupp.ext he)) ?_
    intro i
    rw [map_zero]
    exact Classical.byContradiction fun h' ↦ hh ⟨i,h'⟩
  refine ⟨(LinearMap.tensorComponent (b.coord i)).comp T.symm.toLinearMap,hi,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := T.surjective y
  have he (r : V ⊗[ℂ] W) : π x (T r) = T ((ρ x).rTensor W r) := by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => rw [LinearMap.rTensor_tmul,ht]
    | add v w hv hw => simp only [map_add,hv,hw]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,he,T.symm_apply_apply]
  exact tensor_coordinate_action _ _ _

end UnitaryMatrixCoordinates.BlockInductionCoordinates
end ClassicalFPP
