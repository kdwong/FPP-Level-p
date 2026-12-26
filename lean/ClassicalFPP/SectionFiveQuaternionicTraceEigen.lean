import ClassicalFPP.SectionFiveExchangeCasimirTrace

/-! Eigenvectors and the partial trace for the exchange wall. -/

open LieAlgebra LieModule
open scoped TensorProduct
namespace ClassicalFPP.SectionFive

/-- If the image of the coefficient map is contained in one eigenspace,
every scalar multiple of its partial trace belongs to the same eigenspace. -/
theorem exchangeTraceCoefficient_eigen
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [LieRingModule exchangeLie V] [LieModule ℂ exchangeLie V]
    (F : V →ₗ[ℂ] W) (A : Module.End ℂ W) (r : ℂ)
    (h : ∀ v, A (F v) = r • F v)
    (w : (exchangeNoncompact (Fin 2)) ⊗[ℂ] V) {z : W} {b : ℂ}
    (hz : z = b • exchangeTraceCoefficient F w) :
    A z = r • z := by
  have ht : A (exchangeTraceCoefficient F w) = r • exchangeTraceCoefficient F w := by
    clear hz
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv, smul_add]
    | tmul Y v => rw [exchangeTraceCoefficient_tmul, map_smul, h, smul_comm]
  rw [hz, map_smul, ht, smul_comm]

end ClassicalFPP.SectionFive
