import AlgebraicFPP.PlaneFactors
import AlgebraicFPP.LeviExterior

/-! Placement of the two Levi factors, expressed in the ambient Lie algebra. -/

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

variable {a b p q : ℕ} {g₁ g₂ : Type}
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {l : Fin p ↪o Fin a} {r : Fin q ↪o Fin b}

/-- Position of the coordinate planes in an isomorphism of the
complexified Levi algebra with a product. -/
def LiePlaneFactors (C : BottomLayerCartan D Q) (E : (g₁ × g₂) ≃ₗ⁅ℂ⁆ Q.l)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (l : Fin p ↪o Fin a) (r : Fin q ↪o Fin b) : Prop :=
  let axis := fun i ↦ E.symm (LieSubalgebra.inclusion Q.cartan_le_levi
    (C.includeCompact (planeAxes e i)))
  (∀ i, i ∉ Set.range l → (axis (.inl i)).1 = 0) ∧
  (∀ j, j ∉ Set.range r → (axis (.inr j)).1 = 0) ∧
  (∀ i, (axis (.inl (l i))).2 = 0) ∧ (∀ j, (axis (.inr (r j))).2 = 0)

theorem LiePlaneFactors.compact {E : (g₁ × g₂) ≃ₗ⁅ℂ⁆ Q.l}
    (F : LiePlaneFactors C E e l r)
    (i₁ : Function.Injective P₁.inclusion) (i₂ : Function.Injective P₂.inclusion)
    (L : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀)
    (hL : ∀ Y, E (P₁.inclusion (pr₁ (L Y)), P₂.inclusion (pr₂ (L Y))) =
      Q.leviPair.inclusion Y) :
    PlaneFactors (A₁ := A₁) (A₂ := A₂) C L e l r := by
  have he (i) :
      (P₁.inclusion (pr₁ (L (C.tangent (planeAxes e i)))),
        P₂.inclusion (pr₂ (L (C.tangent (planeAxes e i))))) =
      E.symm (LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact (planeAxes e i))) := by
    apply E.injective
    exact (hL (C.tangent (planeAxes e i))).trans
      ((Subtype.ext ((C.tangent_eq _).trans (C.include_eq _).symm)).trans
        (E.apply_symm_apply _).symm)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := F
  constructor
  · intro i hi
    exact i₁ ((congrArg Prod.fst (he (.inl i))).trans ((h₁ i hi).trans (map_zero _).symm))
  · intro j hj
    exact i₁ ((congrArg Prod.fst (he (.inr j))).trans ((h₂ j hj).trans (map_zero _).symm))
  · intro i
    exact i₂ ((congrArg Prod.snd (he (.inl (l i)))).trans ((h₃ i).trans (map_zero _).symm))
  intro j
  exact i₂ ((congrArg Prod.snd (he (.inr (r j)))).trans ((h₄ j).trans (map_zero _).symm))

end ClassicalFPP
