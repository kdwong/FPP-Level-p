import ClassicalFPP.UnitaryMatrixCoordinates
import ClassicalFPP.SectionSevenPairCover
import SharedGK.Modules.Basic

/-! The real trace translation on a unitary factor is skew under the real structure. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation]
  {p q : ℕ} {F : UnitarySignatureContext P p q} {γ : PairConjugation Q}

namespace UnitaryMatrixCoordinates
variable (C : UnitaryMatrixCoordinates F) (L : PairCover F.conjugation γ) (u : ℝ)

def shiftTrace : h →ₗ⁅ℂ⁆ ℂ where
  toLinearMap := (-(u : ℂ)) • (Matrix.traceLinearMap (Fin (p+q)) ℂ ℂ).comp
    (C.lie.toLinearMap.comp L.lie.toLinearMap)
  map_lie' := by
    intro x y
    change -(u : ℂ) * (C.lie (L.lie ⁅x,y⁆)).trace = ⁅_,_⁆
    rw [L.lie.map_lie,C.lie.map_lie,Ring.lie_def,Matrix.trace_sub,Matrix.trace_mul_comm,
      sub_self,mul_zero,Ring.lie_def,mul_comm,sub_self]

theorem shiftTrace_apply (y : h) :
    C.shiftTrace L u y = -(u : ℂ) * (C.lie (L.lie y)).trace := rfl

theorem shiftTrace_skew (y : h) :
    C.shiftTrace L u (γ.lie y) = -conj (C.shiftTrace L u y) := by
  have hS : unitarySignatureMatrix p q * unitarySignatureMatrix p q = 1 := by
    unfold unitarySignatureMatrix unitaryBlockDiagonal
    rw [Matrix.submatrix_mul_equiv,Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,mul_one,neg_mul_neg,
      Matrix.fromBlocks_one,Matrix.submatrix_one_equiv]
  rw [shiftTrace_apply,shiftTrace_apply,L.lie_conjugation,C.lieConjugation,
    Matrix.trace_neg,Matrix.trace_mul_cycle,hS,Matrix.one_mul,Matrix.trace_conjTranspose,
    map_mul,map_neg,Complex.conj_ofReal]
  change -(u : ℂ) * -conj _ = _
  ring

end UnitaryMatrixCoordinates

end ClassicalFPP
