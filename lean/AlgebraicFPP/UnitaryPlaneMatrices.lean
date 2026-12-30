import AlgebraicFPP.CoverPlanes
import AlgebraicFPP.UnitaryCompactDifferential
import AlgebraicFPP.UnitaryCompactBlock

/-! The compact differential on a unitary factor of a covering Levi.
The determinant character is allowed to be half-integral. -/

noncomputable section
open LieAlgebra Module Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open ClassicalFPP.SectionSeven TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 460000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀}
  {Q : ProperThetaStableParabolic P₀ B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) {η ν : Dual ℂ D.h}

local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)

attribute [local instance 100] LieRing.ofAssociativeRing
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)

variable {Γ₀ : PairConjugation Q.leviPair} {Z₀ : Representations.{0} Q.leviPair}
  {a b p q : ℕ} {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {l : Fin p ↪o Fin a} {r : Fin q ↪o Fin b}

local notation "a₁" => (fun i : Fin p ↦ (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q)))
local notation "a₂" => (fun j : Fin q ↦ (finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q)))

/-- Restriction of the ambient compact Cartan and its positive
nilpotent subalgebra to the two rows of the unitary matrix block. -/
structure UnitaryPlaneMatrices (C : BottomLayerCartan D Q) (f : Q.l → UnitaryMatrixLie p q)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (l : Fin p ↪o Fin a) (r : Fin q ↪o Fin b) : Prop where
  top : ∀ H i j, f (Q.leviPair.inclusion (C.tangent H)) ((a₁) i) ((a₁) j) =
    if i = j then e (.inl (l i)) H else 0
  bottom : ∀ H i j, f (Q.leviPair.inclusion (C.tangent H)) ((a₂) i) ((a₂) j) =
    if i = j then e (.inr (r i)) H else 0
  upper : ∀ Y : 𝔨, Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P₀.k.incl →
    (∀ i j, ¬ i < j → f (Q.leviPair.inclusion Y) ((a₁) i) ((a₁) j) = 0) ∧
    (∀ i j, ¬ i < j → f (Q.leviPair.inclusion Y) ((a₂) i) ((a₂) j) = 0)

theorem planeDeterminant_subtract (w : UnitaryWeight p q) (u : ℝ) (H : D.h) :
    (orthogonalUnitaryWeight e l r w + planeDeterminant e l r (-u)) H =
      (∑ i, ((w.top i : ℂ) - u) * e (.inl (l i)) H) +
      ∑ j, ((w.bottom j : ℂ) - u) * e (.inr (r j)) H := by
  simp only [orthogonalUnitaryWeight,planeDeterminant,LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_neg,
    sub_mul,Finset.sum_sub_distrib,neg_mul,Finset.sum_neg_distrib]
  abel

end ClassicalFPP
