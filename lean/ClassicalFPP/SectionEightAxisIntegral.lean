import ClassicalFPP.SectionEightAxisEvaluation
import ClassicalFPP.SectionEightAxisOrthogonality
import AlgebraicFPP.AdjointIntegral

/-! Orthogonality of the adjoint coefficients of real split axes. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule

open CategoryTheory ABPTV Langlands.HarishChandra WithConv
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "I" => Fin (r+1)
local notation "A₀" i:arg => C.splitAxis hd i
variable [R : P.pairCoordinates.Presentation]
variable (γ : PairConjugation P.pairCoordinates)
  (hr : ∀ i, γ.lie (C.splitAxis hd i) = C.splitAxis hd i)
  (Λ : Module.Dual ℂ (ℂ ⊗[ℝ] A))
  (hl : CompactHecke.IsLeftIntegral (toConv Λ))

include hl in
theorem axisIntegral_invariant (Z : 𝔤) (T : P.k) (X Y : 𝔤) :
    adjointIntegral C.axisForm Z P.pairCoordinates γ Λ ⁅T.val,X⁆ Y =
      -adjointIntegral C.axisForm Z P.pairCoordinates γ Λ X ⁅T.val,Y⁆ := by
  have hm : T.val ∈ P.inclusion.range := by
    rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact T.property
  obtain ⟨D,hD⟩ := hm
  change P.inclusion D = T.val at hD
  rw [← hD]
  exact adjointIntegral_invariant C.axisForm Z γ Λ hl C.axisForm_invariant D X Y

include hr hl in
/-- For any fixed test vector, the Gram matrix of the regular functions
obtained from its orbit on the split axes is scalar. -/
theorem axisIntegral_diagonal (Z : 𝔤) (o i j : I) :
    let f := fun k ↦ adjointEvaluation C.axisForm Z P.pairCoordinates (A₀ k)
    Λ (γ.coordinate.equiv (f i) * f j) =
      if i = j then Λ (γ.coordinate.equiv (f o) * f o) else 0 := by
  dsimp only
  have h := C.axes_diagonal hd (adjointIntegral C.axisForm Z P.pairCoordinates γ Λ)
    (C.axisIntegral_invariant γ Λ hl Z) o i j
  rw [adjointIntegral_real _ _ _ _ _ _ (hr i),
    adjointIntegral_real _ _ _ _ _ _ (hr o)] at h
  exact h

end ClassicalFPP.SectionEight.StarCoordinates
