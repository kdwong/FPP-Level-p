import ClassicalFPP.CartanHermitianCore
import ClassicalFPP.CartanEigenspaces
import ClassicalFPP.InfinitesimalCharacter

/-! The compact adjoint, defined by the Cartan involution and real
conjugation, conjugates the values of all roots on a stable Cartan. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 410000
set_option quotPrecheck false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (P : CartanPair A g)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "θ" => complexificationLieEquiv P.theta


namespace CartanPair

/-- The adjoint on the Lie algebra with respect to the positive Cartan form. -/
def compactAdjoint (T : 𝔤) : 𝔤 := -θ (σ T)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem compactAdjoint_smul (z : ℂ) (T : 𝔤) :
    P.compactAdjoint (z • T) = conj z • P.compactAdjoint T := by
  rw [compactAdjoint,complexificationConjugation_smul,map_smul,compactAdjoint,smul_neg]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem compactAdjoint_bracket (T X : 𝔤) :
    P.compactAdjoint ⁅T,X⁆ = -⁅P.compactAdjoint T,P.compactAdjoint X⁆ := by
  simp only [compactAdjoint,LieHom.map_lie,LieEquiv.map_lie,neg_lie,lie_neg,neg_neg]

theorem compactAdjoint_involutive (X : 𝔤) : P.compactAdjoint (P.compactAdjoint X) = X := by
  have hc (Y : 𝔤) : σ (θ Y) = θ (σ Y) := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul c x => simp only [complexificationLieEquiv_tmul,complexificationConjugation_tmul]
  rw [compactAdjoint,compactAdjoint,map_neg,hc,complexificationConjugation_involutive,
    map_neg,SectionSix.parabolic_complexTheta_involutive (P := P),neg_neg]

theorem compactAdjoint_ad (T X Y : 𝔤) :
    P.cartanHermitianForm ⁅T,X⁆ Y = P.cartanHermitianForm X ⁅P.compactAdjoint T,Y⁆ := by
  rw [P.cartanHermitianForm_eq,P.cartanHermitianForm_eq,compactAdjoint,LieHom.map_lie,
    LieEquiv.map_lie,map_neg,SectionSix.parabolic_complexTheta_involutive (P := P),
    neg_lie,map_neg,neg_neg]
  exact (neg_eq_iff_eq_neg.mpr (LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 (σ T) (σ X) (θ Y)))

variable (C : PositiveCartan (ℂ ⊗[ℝ] g))

/-- The Cartan subalgebra is stable under the compact adjoint. -/
def StableCartan : Prop := ∀ T : C.h, P.compactAdjoint T.val ∈ C.h

variable (hC : P.StableCartan C)

def adjointCartan (hC : P.StableCartan C) (T : C.h) : C.h := ⟨_,hC T⟩

theorem adjointCartan_root (α : C.h.root) (T : C.h) :
    C.rootSystem.root α (P.adjointCartan C hC T) = conj (C.rootSystem.root α T) := by
  obtain ⟨v,hv,hv0⟩ := α.1.exists_ne_zero
  have h : P.cartanHermitianForm ⁅T,v⁆ v =
      P.cartanHermitianForm v ⁅P.adjointCartan C hC T,v⁆ :=
    P.compactAdjoint_ad T.val v v
  rw [IsKilling.lie_eq_smul_of_mem_rootSpace hv,
    IsKilling.lie_eq_smul_of_mem_rootSpace hv,map_smulₛₗ,map_smul,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
  have hn : P.cartanHermitianForm v v ≠ 0 := by
    intro he
    have hp := P.cartanHermitianForm_positive v hv0
    rw [he, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  exact mul_right_cancel₀ hn h.symm

end CartanPair
end ClassicalFPP
