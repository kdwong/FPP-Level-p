import ClassicalFPP.SectionEightPolarizedCoordinates

/-! The real compact Cartan subalgebra in paired coordinates. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {n : ℕ}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))
local notation "color" => side (n := n)

namespace PolarizedCoordinates
variable (E : PolarizedCoordinates P n)

def axis (i : J) : E.torus := by
  have hm : E.phi.symm (R i i) ∈ P.k := by
    apply E.compact_preimage
    rw [orthogonalPairingRootVector_eq_diagonal]
    exact diagonal_fixed _
  refine ⟨⟨_,hm⟩,?_⟩
  change (E.phi (E.phi.symm (R i i))).val.IsDiag
  rw [E.phi.apply_symm_apply,orthogonalPairingRootVector_eq_diagonal]
  exact isDiag_diagonal _

theorem axis_val (i : J) : (E.axis i).val.val = E.phi.symm (R i i) := rfl

theorem axis_image (i : J) : E.compact (E.axis i).val = R i i :=
  E.phi.apply_symm_apply _

/-- A normalizing matrix is diagonal. Each coordinate axis separates
its own row from every other row, including the opposite one. -/
theorem diagonal_of_axis (X : L)
    (hX : ∀ i : J, (⁅(R i i).val,X.val⁆).IsDiag) : X.val.IsDiag := by
  intro i j hij
  have hz : ⁅(R i i).val,X.val⁆ i j = 0 := hX i hij
  rw [orthogonalPairingRootVector_eq_diagonal,Ring.lie_def,Matrix.sub_apply,
    diagonal_mul,mul_diagonal] at hz
  have hn : i ≠ opposite i := by cases i <;> simp [opposite]
  by_cases h : j = opposite i
  · simp only [if_pos rfl,ite_true,if_neg hn,if_neg hij.symm,if_pos h,sub_zero,
      zero_sub,one_mul,mul_neg,mul_one,sub_neg_eq_add] at hz
    exact (mul_eq_zero.mp (show (2:ℂ) * X.val i j = 0 by
      rw [two_mul]; exact hz)).resolve_left (by norm_num)
  simpa only [if_pos rfl,ite_true,if_neg hn,if_neg hij.symm,if_neg h,sub_zero,one_mul,mul_zero] using hz

theorem cartan : E.torus.IsCartanSubalgebra := by
  letI := E.abelian
  refine ⟨inferInstance,le_antisymm ?_ E.torus.le_normalizer⟩
  intro X hX
  apply diagonal_of_axis (E.compact X)
  intro i
  have he := (E.torus.mem_normalizer_iff' X).mp hX (E.axis i).val (E.axis i).property
  change (E.compact ⁅(E.axis i).val,X⁆).val.IsDiag at he
  rw [E.compact.map_lie,E.axis_image] at he
  exact he

theorem conjugate_mem (X : E.torus) :
    ∃ Y : E.torus, Y.val.val = σ X.val.val := by
  have hd : (E.phi (σ X.val.val)).val.IsDiag := by
    apply diagonal_of_axis
    intro i
    have h₀ : ⁅(E.axis i).val.val,X.val.val⁆ = 0 := by
      letI := E.abelian
      have h : ⁅E.axis i,X⁆ = 0 := LieModule.IsTrivial.trivial _ _
      exact congrArg (fun Y : E.torus ↦ Y.val.val) h
    have he := (σ).map_lie (E.axis i).val.val X.val.val
    have hn (a b : 𝔤) : ⁅-a,b⁆ = -⁅a,b⁆ := neg_lie a b
    rw [h₀,map_zero,axis_val,E.imaginary,hn] at he
    have he' := neg_eq_zero.mp he.symm
    have hm := E.phi.map_lie (E.phi.symm (R i i)) (σ X.val.val)
    rw [he',map_zero,E.phi.apply_symm_apply] at hm
    have hz : ⁅(R i i).val,(E.phi (σ X.val.val)).val⁆ = 0 := congrArg Subtype.val hm.symm
    rw [hz]
    exact isDiag_zero
  have hm : σ X.val.val ∈ P.k := by
    have hf : matrixTheta (color) (E.phi (σ X.val.val)).val = (E.phi (σ X.val.val)).val := by
      rw [← IsDiag.diagonal_diag hd]
      exact diagonal_fixed _
    simpa only [E.phi.symm_apply_apply] using E.compact_preimage _ hf
  exact ⟨⟨⟨_,hm⟩,hd⟩,rfl⟩

end PolarizedCoordinates

end ClassicalFPP.SectionEight
