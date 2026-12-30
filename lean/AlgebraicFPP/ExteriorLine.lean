import AlgebraicFPP.LeviHighest
import AlgebraicFPP.ExteriorCartan

/-! On a product presentation, the highest line of the other
factor exists automatically. Its weight is obtained by subtracting
the first highest weight from the initial Levi highest weight. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

namespace ExteriorCartan

/-- Existence of the exterior highest line for a splitting of
the differential of the morphism of compact algebraic groups. -/
theorem from_lift (C : BottomLayerCartan D Q) (σ : CompactType A₂)
    (L : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀)
    (hL : ∀ Y : 𝔨, coordinateTangentMap (A := B) (B := Bprod) φ (L Y) = Y) :
    ∃ ξ, ∃ S : ExteriorCartan C φ σ ξ, ∀ Y, S.lift Y = L Y := by
  let V := Fin σ.dim → ℂ
  let _ := σ.action
  let : Nontrivial V := σ.simple.1
  let ρ := (lieAction (B := ℂ ⊗[ℝ] A₂) V).comp ((pr₂).comp L)
  obtain ⟨ξ,v,hv,hd,hu⟩ := C.exists_highest_of_differential ρ
  exact ⟨ξ,⟨L,hL,v,hv,hd,hu⟩,fun _ ↦ rfl⟩

/-- The exterior weight is determined by the factorization of
one initial compact type. -/
theorem initial_weight [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
    {ξ ν η : Dual ℂ D.h} (S : ExteriorCartan C φ σ ξ)
    {τ : CompactType A₁} (h : S.FirstHighest τ ν)
    (hi : Function.Injective φ) (T : LeviCompactType B)
    (hT : C.IsLeviHighestWeight T η)
    (h₀ : IsRationalProductCompactType τ σ (liftedType φ.toCoalgHom hi T)) :
    ξ = η - ν := by
  have he := C.leviHighestWeight_unique T hT (S.tensor_highest h hi T h₀)
  rw [he,add_sub_cancel_left]

end ExteriorCartan
end ClassicalFPP
