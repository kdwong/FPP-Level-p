import AlgebraicFPP.ExteriorProjection
import AlgebraicFPP.PlaneComponent

/-! The projection of a weight to a unitary block of the orthogonal Levi. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP
open SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ A₂ B g₀ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {C : BottomLayerCartan D Q}
  {φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {σ : CompactType A₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
local notation "pr₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂)
  (B := Bprod) (productCoordinateInr A₁ A₂)

variable {a b p q : ℕ}
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
  (l : Fin p ↪o Fin a) (r : Fin q ↪o Fin b)

/-- The compact tangent of the first Levi factor uses exactly
the indicated planes. -/
structure PlaneFactors (C : BottomLayerCartan D Q) (L : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (l : Fin p ↪o Fin a) (r : Fin q ↪o Fin b) : Prop where
  first_top : ∀ i, i ∉ Set.range l → pr₁ (L (C.tangent (planeAxes e (.inl i)))) = 0
  first_bottom : ∀ j, j ∉ Set.range r → pr₁ (L (C.tangent (planeAxes e (.inr j)))) = 0
  second_top : ∀ i, pr₂ (L (C.tangent (planeAxes e (.inl (l i))))) = 0
  second_bottom : ∀ j, pr₂ (L (C.tangent (planeAxes e (.inr (r j))))) = 0

/-- Differential of a common determinant character on the two
rows of the unitary factor. -/
def planeDeterminant (k : ℝ) : Dual ℂ D.h :=
  (∑ i, (k : ℂ) • e (.inl (l i))) + ∑ j, (k : ℂ) • e (.inr (r j))

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
@[simp] theorem planeDeterminant_zero : planeDeterminant e l r 0 = 0 := by
  simp [planeDeterminant]

variable {e l r}

theorem PlaneFactors.projection {L : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀}
    (F : PlaneFactors (A₁ := A₁) (A₂ := A₂) C L e l r)
    (η : Dual ℂ D.h) (w : UnitaryWeight p q) (k : ℝ)
    (hl : ∀ i, e.repr η (.inl (l i)) = ((w.top i + k : ℝ) : ℂ))
    (hr : ∀ j, e.repr η (.inr (r j)) = ((w.bottom j + k : ℝ) : ℂ)) :
    FirstProjection (A₁ := A₁) (A₂ := A₂) C L η
      (orthogonalUnitaryWeight e l r w + planeDeterminant e l r k) := by
  intro H
  refine ⟨planeComponent e l r H, ?_, ?_, ?_⟩
  · let f := ((pr₁).comp L).toLinearMap.comp C.tangent
    change f (planeComponent e l r H) = f H
    exact planeComponent_first e l r f F.first_top F.first_bottom H
  · let f := ((pr₂).comp L).toLinearMap.comp C.tangent
    change f (planeComponent e l r H) = 0
    exact planeComponent_second e l r f F.second_top F.second_bottom H
  rw [planeComponent_apply]
  simp only [hl,hr,Complex.ofReal_add,add_smul,Finset.sum_add_distrib,
    orthogonalUnitaryWeight,planeDeterminant]
  rw [add_add_add_comm]

end ClassicalFPP
