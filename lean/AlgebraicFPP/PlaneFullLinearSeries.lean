import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFullLinearBlocks
import AlgebraicFPP.PlaneSublistInclusion

/-! The comparison series for the full real linear groups of even degree. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
namespace OrthogonalPlanes
open ParityTensor SignedOrder PlaneRotation PlaneTensor
variable {r n : ℕ} (b : Fin n ↪ Fin r)
local notation "w" => splitDiagonalWeights (R := ℝ)

def subGrade (d : Grade r) : Grade n :=
  ⟨d.val ∘ b,by
    have e (i : Fin n ⊕ Fin n) : w (d.val ∘ b) i = w d.val (Sum.map b b i) := by
      cases i <;> rfl
    intro i j h
    have he := d.property ((e i).symm.trans (h.trans (e j)))
    exact Function.Injective.sumMap b.injective b.injective he⟩

local notation "e₀" => Function.Embedding.refl (Fin n)

/-- A standard tempered series for the product of the groups
GL(2 |I|,ℝ) over the fibres I of y, induced from the individual
GL(2,ℝ) discrete series. The grading d fixes the order of the factors.
The auxiliary diagonal z distinguishes the coordinate planes. -/
inductive FullRealLinear (k : Fin n → ℕ) (y z : Fin n → ℝ) (d : Grade n) : Prop where
  | of_tensor {H B m : Type} [CommRing H] [HopfAlgebra ℝ H] [CommRing B] [HopfAlgebra ℂ B]
      [LieRing m] [LieAlgebra ℂ m]
      {N₁ : GKCoordinates (ℂ ⊗[ℝ] H) (SRV.elementCentralizer (PairedLines.planeDiagonal (y ∘ (e₀))))}
      [N₁.Presentation] {N₂ : GKCoordinates B m} [N₂.Presentation]
      {N : NormalizedData N₁ N₂}
      {i : m →ₗ⁅ℂ⁆ SRV.elementCentralizer (PairedLines.planeDiagonal (y ∘ (e₀)))}
      {φ : WithConv (B →ₐ[ℂ] ℂ) →* ℤˣ}
      {ψ : WithConv ((ℂ ⊗[ℝ] H) →ₐ[ℂ] ℂ) →* ℤˣ}
      (Z : Representations.{0} N₂)
      (A₀ : LinearColumns (y := y) (e₀) N i z φ ψ)
      (T : Graded N (relativeGrade (y := y) (e₀) d) i)
      (ind : LinearInduction k y N Z φ ψ)
      (R : ProductCoordinates ind.pr ind.c) (hR : StandardProduct R ind.χ)
      (hl : ∀ t, R.lieMap t = (i t).val)
      (hc : ∀ q, R.pointMap q = array A₀.d (pointPullback N.parabolicData.compact.coordinate q)) :
      FullRealLinear k y z d

def FullLinearSeries : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ k : Fin n → ℕ, (∀ i, 2 ≤ k i) →
    ∀ y : Fin n → ℝ, (∀ i, 0 < y i) →
    ∀ z : Fin n → ℝ, Function.Injective z → ∀ d : Grade n, FullRealLinear k y z d

#print axioms FullRealLinear.of_tensor
#print axioms subGrade
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
