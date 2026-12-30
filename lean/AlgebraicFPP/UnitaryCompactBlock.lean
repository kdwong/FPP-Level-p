import AlgebraicFPP.UnitaryAxes

/-! Identification of the first compact factor throughout a
unitary block. The weight of the twisting character is fixed
throughout the block. -/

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
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q}
  {φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {σ : CompactType A₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
variable {a b p q : ℕ} {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {l : Fin p ↪o Fin a} {r : Fin q ↪o Fin b}
  {K : UnitaryCompactCoordinates A p q}

local notation "T₁" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "eval" => tangentFunctional (ℂ ⊗[ℝ] A)

namespace ExteriorCartan

variable {g₁ : Type} [LieRing g₁] [LieAlgebra ℂ g₁]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation] {F : UnitarySignatureContext P₁ p q}
  {κ ξ : Dual ℂ D.h} {S : ExteriorCartan C φ σ ξ}

/-- A single identification of all first-factor compact highest
weights, independent of the signs of the Hermitian form. -/
def UnitaryWeights (S : ExteriorCartan C φ σ ξ) (F : UnitarySignatureContext P₁ p q)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)) (l : Fin p ↪o Fin a) (r : Fin q ↪o Fin b)
    (κ : Dual ℂ D.h) : Prop :=
  ∀ w hw, S.FirstHighest (F.compactType w hw) (orthogonalUnitaryWeight e l r w + κ)

theorem of_twisted_types (U : UnitaryAxes C K e l r)
    (h : ∀ w hw, U.TwistedType S (F.compactType w hw) w κ) :
    S.UnitaryWeights F e l r κ :=
  fun w hw ↦ U.firstHighest S (h w hw)

theorem of_matrix_types (M : UnitaryMatrixCoordinates F) (hM : M.HasStandardCompactTypes)
    (U : UnitaryAxes C M.compact e l r)
    (hU : ∀ Y, U.project Y = pr₁ (S.lift Y)) :
    S.UnitaryWeights F e l r 0 :=
  of_twisted_types U fun w hw ↦ UnitaryAxes.ordinary S U hU (hM.1 w hw)

end ExteriorCartan
end ClassicalFPP
