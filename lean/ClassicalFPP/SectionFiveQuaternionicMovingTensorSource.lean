import ClassicalFPP.SectionFiveQuaternionicMovingTensorEvaluation

/-! The moving evaluation in the literal original U tensor p space. -/

noncomputable section
open LieAlgebra ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive
variable (s m : ℕ)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "E₁" => (Fin (s + m) ⊕ Fin (s + m) → ℂ)
local notation "E₂" => (Fin s ⊕ Fin s → ℂ)
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)

/-- The specified tensor interchange, the original factor identification,
and the original noncompact equivalence identify the two sources. -/
def quaternionicMovingTensorSourceEquiv
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (e : U ≃ₗ[ℂ] V) : E₁ ⊗[ℂ] (V ⊗[ℂ] E₂) ≃ₗ[ℂ] U ⊗[ℂ] (P).p :=
  (((TensorProduct.assoc ℂ E₁ V E₂).symm.trans
    (TensorProduct.congr (TensorProduct.comm ℂ E₁ V) (LinearEquiv.refl ℂ E₂))).trans
    (TensorProduct.assoc ℂ V E₁ E₂)).trans
    (TensorProduct.congr e.symm (originalQuaternionicNoncompactTensorEquiv (s + m) s))

theorem quaternionicMovingTensorSourceEquiv_tmul
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (e : U ≃ₗ[ℂ] V) (a : E₁) (v : V) (b : E₂) :
    quaternionicMovingTensorSourceEquiv s m e (a ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] b)) =
      e.symm v ⊗ₜ[ℂ] originalQuaternionicNoncompactTensorEquiv (s + m) s (a ⊗ₜ[ℂ] b) := by
  simp only [quaternionicMovingTensorSourceEquiv, LinearEquiv.trans_apply,
    TensorProduct.assoc_symm_tmul, TensorProduct.congr_tmul,
    TensorProduct.comm_tmul, TensorProduct.assoc_tmul, LinearEquiv.refl_apply]

/-- The actual moving trace on the original noncompact factor, paired with
the actual inducing map on U. -/
def quaternionicOriginalMovingEvaluation
    {U Z : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
    (I : Finset (Fin s)) (f : U →ₗ[ℂ] Z) : U ⊗[ℂ] (P).p →ₗ[ℂ] Z :=
  (TensorProduct.rid ℂ Z).toLinearMap.comp
    (TensorProduct.map f ((quaternionicMovingBlockTrace m I).comp (P).p.subtype))

theorem quaternionicOriginalMovingEvaluation_tmul
    {U Z : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
    (I : Finset (Fin s)) (f : U →ₗ[ℂ] Z) (u : U) (X : (P).p) :
    quaternionicOriginalMovingEvaluation s m I f (u ⊗ₜ[ℂ] X) =
      quaternionicMovingBlockTrace m I X.val • f u := rfl

/-- The block computation is precisely the original moving evaluation
after the specified original source equivalence. -/
theorem quaternionicOriginalMovingEvaluation_comp_source
    {U V Z : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] (e : U ≃ₗ[ℂ] V)
    (I : Finset (Fin s)) (f : U →ₗ[ℂ] Z) :
    (quaternionicOriginalMovingEvaluation s m I f).comp
      (quaternionicMovingTensorSourceEquiv s m e).toLinearMap =
      quaternionicMovingTensorEvaluation s m I (f.comp e.symm.toLinearMap) := by
  apply TensorProduct.ext'
  intro a w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | tmul v b => rfl

end ClassicalFPP.SectionFive
