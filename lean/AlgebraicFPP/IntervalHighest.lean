import AlgebraicFPP.IntervalTranslation
import AlgebraicFPP.PlaneFactors

/-! Lowest weight of the Levi on a positive interval. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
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


open SectionFour (unitaryTopSite unitaryBottomSite)
open SectionSix

variable {a b p q ε δ : ℕ} {α : Weight a} {β : Weight b}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {l : Fin p ↪o Fin a} {r : Fin q ↪o Fin b}
  {x : Fin a → ℝ} {y : Fin b → ℝ}
  {w : UnitaryWeight p q} {u : ℝ}

theorem PlaneFactors.lowest {L : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀}
    (F : PlaneFactors (A₁ := A₁) (A₂ := A₂) C L e l r)
    (R₁ : IntervalRow x l) (R₂ : IntervalRow y r)
    (ht : ∀ i, (site α ε (l i) : ℝ) = unitaryTopSite w i + u)
    (hb : ∀ j, (site β δ (r j) : ℝ) = unitaryBottomSite w j + u)
    (t : ℝ) (χ η : Dual ℂ D.h)
    (h₁ : ∀ i, e.repr χ (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, e.repr χ (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    (hχ : χ = η + C.noncompactShift)
    (hd₁ : ∀ i, e.repr C.noncompactShift (.inl (l i)) = (δ : ℂ) + 2 * planesBelow y + q)
    (hd₂ : ∀ j, e.repr C.noncompactShift (.inr (r j)) = (ε : ℂ) + 2 * planesBelow x + p) :
    FirstProjection (A₁ := A₁) (A₂ := A₂) C L η
      (orthogonalUnitaryWeight e l r w +
        planeDeterminant e l r (intervalTranslation x y ε δ p q u t)) := by
  have hm : η = χ - C.noncompactShift := (eq_sub_iff_add_eq.mpr hχ.symm)
  refine F.projection η w (intervalTranslation x y ε δ p q u t) ?_ ?_
  · intro i
    rw [hm,map_sub,Finsupp.sub_apply,h₁,hd₁,← R₁.top_translation y δ t ht i]
    simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_ofNat]
  intro j
  rw [hm,map_sub,Finsupp.sub_apply,h₂,hd₂,← R₂.bottom_translation x ε t hb j]
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_ofNat]

end ClassicalFPP
