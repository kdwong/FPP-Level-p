import ClassicalFPP.SectionFiveExchangeCasimirTrace

/-! The action on the noncompact tensor and the partial trace of its coefficient. -/

noncomputable section
open LieAlgebra LieModule Matrix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "p₂" => exchangeNoncompact (Fin 2)

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
  (B : exchangeMatrix (Fin 2) →ₗ⁅ℂ⁆ Module.End ℂ V)
  (j : T →ₗ[ℂ] V)

def exchangeEvaluationTensor : (p₂ ⊗[ℂ] T) →ₗ[ℂ] V :=
  (TensorProduct.lift B.toLinearMap).comp (TensorProduct.map (p₂).incl.toLinearMap j)

theorem exchangeEvaluationTensor_kernel {W : Type} [AddCommGroup W] [Module ℂ W]
    (A : V →ₗ[ℂ] W)
    (hK : ∀ Y v, A v = 0 → A (B Y v) = 0) (hj : ∀ u, A (j u) = 0)
    (w : p₂ ⊗[ℂ] T) : A (exchangeEvaluationTensor B j w) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz, add_zero]
  | tmul Y u => exact hK Y.val (j u) (hj u)

theorem exchangeEvaluationTensor_compact
    (hJ : ∀ X : exchangeLie, ∀ u, B X.val (j u) = j ⁅X,u⁆)
    (X : exchangeLie) (w : p₂ ⊗[ℂ] T) :
    B X.val (exchangeEvaluationTensor B j w) = exchangeEvaluationTensor B j ⁅X,w⁆ := by
  let L := exchangeEvaluationTensor B j
  change B X.val (L w) = L ⁅X,w⁆
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, lie_zero]
  | add y z hy hz => simp only [map_add, lie_add, hy, hz]
  | tmul Y u =>
    have hTensor : ⁅X, Y ⊗ₜ[ℂ] u⁆ =
        ⁅X, Y⁆ ⊗ₜ[ℂ] u + Y ⊗ₜ[ℂ] ⁅X, u⁆ :=
      TensorProduct.LieModule.lie_tmul_right X Y u
    have hComm := congrArg (fun B' : Module.End ℂ V ↦ B' (j u))
      (B.map_lie X.val Y.val)
    change B ⁅X.val, Y.val⁆ (j u) =
      B X.val (B Y.val (j u)) - B Y.val (B X.val (j u)) at hComm
    have hL := (congrArg L hTensor).trans (L.map_add _ _)
    refine Eq.trans ?_ hL.symm
    exact (sub_add_cancel (B X.val (B Y.val (j u))) (B Y.val (B X.val (j u)))).symm.trans
      (congrArg₂ (fun v w : V ↦ v + w) hComm.symm (congrArg (B Y.val) (hJ X u)))

theorem trace_transport {V W Z : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [LieRingModule exchangeLie V] [LieModule ℂ exchangeLie V]
    [AddCommGroup Z] [Module ℂ Z] (F₀ : V →ₗ[ℂ] W) (E : W →ₗ[ℂ] Z)
    (c : ℂ) (w : p₂ ⊗[ℂ] V) (y : W)
    (hy : y = c • exchangeTraceCoefficient F₀ w) :
    E y = c • exchangeTraceCoefficient (E.comp F₀) w := by
  have hTrace : E.comp (exchangeTraceCoefficient F₀) =
      exchangeTraceCoefficient (E.comp F₀) := by
    apply TensorProduct.ext'
    intro Y v
    exact (congrArg E (exchangeTraceCoefficient_tmul F₀ Y v)).trans
      ((E.map_smul (exchangeFirstPlaneTrace Y.val) (F₀ v)).trans
        (exchangeTraceCoefficient_tmul (E.comp F₀) Y v).symm)
  exact (congrArg E hy).trans ((E.map_smul c _).trans
    (congrArg (fun z ↦ c • z) (LinearMap.congr_fun hTrace w)))

end ClassicalFPP.SectionFive.Chamber
