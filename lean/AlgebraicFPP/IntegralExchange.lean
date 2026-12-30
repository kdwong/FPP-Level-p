import AlgebraicFPP.OrientedIntegralRule
import ClassicalFPP.SectionSixPositiveChains
import ClassicalFPP.SectionSixFactorTransfer
import ClassicalFPP.SectionSixOddFullRoots

/-! Interchange of the rows. The relevant ordering is the
ordering of the dimensions of the zero strings, and can change
when the lowest compact type changes. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 350000
set_option maxRecDepth 2650

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} {H : Type} [AddCommGroup H] [Module ℂ H]

def swapRows (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H)) :
    Basis (Fin b ⊕ Fin a) ℂ (Dual ℂ H) :=
  e.reindex (Equiv.sumComm _ _)

def swapIndex (a b ε δ : ℕ) : FullIndex a b ε δ ≃ FullIndex b a δ ε :=
  (Equiv.sumComm (Fin a) (Fin b)).sumCongr (Equiv.prodComm (Fin ε) (Fin δ))

def swapFull (f : Basis (FullIndex a b ε δ) ℂ (Dual ℂ H)) :
    Basis (FullIndex b a δ ε) ℂ (Dual ℂ H) :=
  f.reindex (swapIndex a b ε δ)

theorem swapRows_weight (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H))
    (x : Fin a → ℝ) (y : Fin b → ℝ) :
    realCoordinateWeightMap (swapRows e) (Sum.elim y x) =
      realCoordinateWeightMap e (Sum.elim x y) := by
  apply (swapRows e).repr.injective
  apply Finsupp.ext
  intro i
  rw [realCoordinateWeightMap_coefficients,swapRows,Basis.repr_reindex_apply,
    realCoordinateWeightMap_coefficients]
  cases i <;> rfl

theorem swapFull_roots (f : Basis (FullIndex a b ε δ) ℂ (Dual ℂ H)) :
    compactRowCoordinateRoots (Fin ((δ + ε) % 2)) (swapFull f) =
      compactRowCoordinateRoots (Fin ((ε + δ) % 2)) f := by
  rw [Nat.add_comm δ ε]
  have h : ⇑(swapFull f) = f ∘ (swapIndex a b ε δ).symm := by
    funext i
    exact Basis.reindex_apply _ _ _
  rw [h]
  exact compactRowCoordinateRoots_reindex _ _

theorem swapFull_zero (f : Basis (FullIndex a b ε δ) ℂ (Dual ℂ H))
    (x : Dual ℂ H) (h : ∃ i, f.repr x i = 0) :
    ∃ i, (swapFull f).repr x i = 0 := by
  obtain ⟨i,hi⟩ := h
  exact ⟨swapIndex a b ε δ i,by rw [swapFull,Basis.repr_reindex_apply,
    Equiv.symm_apply_apply,hi]⟩

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}

theorem swap_signedRows (w : Fin a → ℤ) (w' : Fin b → ℤ) :
    signedRows (swapRows e) w' w = signedRows e w w' :=
  swapRows_weight e _ _

theorem swap_integralRows (α : Weight a) (β : Weight b) :
    integralRows (swapRows e) β α = integralRows e α β :=
  swap_signedRows _ _

theorem RealRows.swap (h : RealRows e) : RealRows (swapRows e) := by
  intro B _ _ Q _ C w' w
  rw [swap_signedRows]
  exact h C w w'

theorem OrthogonalVectorRule.swap (h : OrthogonalVectorRule e ε δ) :
    OrthogonalVectorRule (swapRows e) δ ε := by
  intro β α μ hβ hα hw w' w hy hx
  rw [swap_integralRows] at hw
  rw [swap_signedRows]
  exact h α β μ hα hβ hw w w' hx hy

end ClassicalFPP.SectionSix
