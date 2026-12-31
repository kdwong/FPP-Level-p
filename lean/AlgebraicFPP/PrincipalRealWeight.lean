import SharedGK.Modules.Basic
import AlgebraicFPP.CartanAdjointRoots

/-! A real weight is real on a self-adjoint element of its Cartan subalgebra. -/
set_option Elab.async false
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

variable (C : PositiveCartan (ℂ ⊗[ℝ] g))

theorem root_at_self_adjoint (T : C.h) (hT : P.compactAdjoint T.val = T.val)
    (α : C.h.root) : C.rootSystem.root α T = conj (C.rootSystem.root α T) := by
  obtain ⟨v,hv,hv0⟩ := α.1.exists_ne_zero
  have h : P.cartanHermitianForm ⁅T,v⁆ v = P.cartanHermitianForm v ⁅T,v⁆ :=
    (P.compactAdjoint_ad T.val v v).trans
      (congrArg (fun z : 𝔤 ↦ P.cartanHermitianForm v ⁅z,v⁆) hT)
  rw [IsKilling.lie_eq_smul_of_mem_rootSpace hv,map_smulₛₗ,map_smul,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
  have hn : P.cartanHermitianForm v v ≠ 0 := by
    intro he
    have hp := P.cartanHermitianForm_positive v hv0
    rw [he, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  exact mul_right_cancel₀ hn h.symm


theorem weight_at_self_adjoint (ξ : Dual ℂ C.h) (hξ : ξ ∈ C.rootSystem.rootSpan ℝ)
    (T : C.h) (hT : P.compactAdjoint T.val = T.val) :
    ((ξ T).re : ℂ) = ξ T := by
  have he : ξ T = conj (ξ T) := by
    change ξ ∈ Submodule.span ℝ (Set.range C.rootSystem.root) at hξ
    induction hξ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,rfl⟩ := hy
      exact P.root_at_self_adjoint C T hT a
    | zero => simp
    | add x y _ _ hu hv =>
      rw [LinearMap.add_apply,map_add,← hu,← hv]
    | smul r x _ hx =>
      rw [LinearMap.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,← hx]
  exact Complex.conj_eq_iff_re.mp he.symm

#print axioms weight_at_self_adjoint
end CartanPair
end ClassicalFPP
